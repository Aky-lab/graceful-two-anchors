import Std

namespace Anchors
abbrev Edge := Nat × Nat
def len (e : Edge) := e.1 - e.2 + (e.2 - e.1)
def ends (e : Edge) := [e.1, e.2]

theorem incidence (es : List Edge) :
    (es.flatMap ends).sum % 2 = (es.map len).sum % 2 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons,
      ends, List.sum_nil, len] at *
    omega

theorem sumPerm {a b : List Nat} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ht => exact ih.trans ht

/-- After one incidence per vertex is removed, only the two extreme
ranks have odd multiplicity. Represent all other incidences by pairs. -/
theorem obstruction (M : Nat) (es : List Edge) (pairs : List Nat)
    (spectrum : (es.map len).Perm (List.range (M+1) |>.drop 1))
    (degrees : (es.flatMap ends).Perm
      (List.range (M+1) ++ [0,M] ++ pairs ++ pairs)) : M % 2 = 0 := by
  have h := incidence es
  rw [sumPerm degrees, sumPerm spectrum] at h
  have hr : List.range (M+1) = 0 :: (List.range (M+1)).drop 1 := by
    have hh : (List.range (M+1)).head? = some 0 := by
      rw [List.head?_eq_getElem?]
      simp
    cases he : List.range (M+1) with
    | nil => simp [he] at hh
    | cons x xs =>
      simp [he] at hh
      simp [hh]
  simp only [List.sum_append, List.sum_cons, List.sum_nil] at h
  have hs := congrArg List.sum hr
  simp only [List.sum_cons] at hs
  omega

/-- Sorted ordinary coordinates give strict growth of parent sums. -/
theorem ordered (i j p q : Nat) (h : i < j) (hp : p ≤ q) :
    4*i+2+p < 4*j+2+q ∧ 2*i+1+p < 2*j+1+q := by omega

theorem privateDepth (m i j k : Nat) (hi : i+3 ≤ m) :
    2*i+1 < 4*m-7 ∧ 2*i+1 ≠ 4*j+2 ∧
    2*i+1 ≠ (4*j+2)+(4*k+2) ∧ 2*(2*i+1) = 4*i+2 := by omega

theorem boundary (M c p : Nat) (h : 2*(c+p) < M) :
    len (M-p,M-(c+p)) = c ∧ len (p,c+p) = c ∧
    len (c,M-p) = M-(c+p) ∧ len (M-c,p) = M-(c+p) := by
  unfold len
  omega

theorem midpoint (M y : Nat) (h : 2*y < M) :
    len (2*y,y) = y ∧ len (M-2*y,M-y) = y ∧
    len (0,M-y) = M-y ∧ len (M,y) = M-y := by
  unfold len
  omega

theorem staircase (P M j r : Nat) (h : 2*(P+j+r) < M) :
    len (r,P+j+r) = P+j ∧ len (r,M-P-j) = M-P-j-r ∧
    len (M-r,M-(P+j+r)) = P+j ∧ len (M-r,P+j) = M-P-j-r := by
  unfold len
  omega

theorem reserve (m L W x g a : Nat) (hl : L ≤ 8*m) (hw : W < 4*m)
    (hx : 18*m ≤ x) (hg : g < L) (ha : a ≤ L-1-g+2*((g+1)/2)) :
    a ≤ L ∧ 2*m + a + 2*W ≤ x := by omega

theorem switch (M P w : Nat) (hm : M%2=1) (hw : w%2=1) (h : 2*P+w < M) :
    let a := (M+w)/2
    let b := (M-w)/2
    P ≤ b ∧ b < a ∧ a ≤ M-P ∧ a+b=M ∧
    len (w,a)=b ∧ len (M,b)=a ∧ len (M-w,b)=b ∧ len (0,a)=a := by
  unfold len
  omega

theorem host (m T : Nat) (hm : 4 ≤ m)
    (h : T ≤ (2*m-5)+(2*m-7)) : 2*T+2-m ≤ 7*m-22 := by omega

def ranks (M : Nat) (xs : List Nat) := xs.flatMap fun i => [i,M-i]

/-- Every residual reflected pair is realized bijectively and all quotas
are met. The list records the smaller member of each pair. -/
theorem finish (M : Nat) (xs : List Nat) (h : ∀ i ∈ xs, 2*i < M)
    (a b : Nat) (q : a+b = xs.length) :
    ∃ es : List Edge, es.map Prod.snd = ranks M xs ∧
      (es.map len).Perm (ranks M xs) ∧
      es.map Prod.fst = List.replicate (2*a) 0 ++ List.replicate (2*b) M := by
  induction xs generalizing a b with
  | nil =>
    simp at q
    exact ⟨[], by simp [ranks,q.1,q.2]⟩
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht : ∀ j ∈ xs, 2*j < M := fun j hj => h j (by simp [hj])
    simp only [List.length_cons] at q
    cases a with
    | succ a =>
      obtain ⟨es,r,l,p⟩ := ih ht a b (by omega)
      refine ⟨(0,i)::(0,M-i)::es, ?_, ?_, ?_⟩
      · simp [r,ranks]
      · have ll : len (0,i) = i ∧ len (0,M-i) = M-i := by simp [len]
        simpa [ranks,ll.1,ll.2] using l.cons (M-i) |>.cons i
      · simp [p,Nat.mul_succ,List.replicate_succ]
    | zero =>
      cases b with
      | zero => omega
      | succ b =>
        obtain ⟨es,r,l,p⟩ := ih ht 0 b (by omega)
        refine ⟨(M,i)::(M,M-i)::es, ?_, ?_, ?_⟩
        · simp [r,ranks]
        · have ll : len (M,i) = M-i ∧ len (M,M-i) = i := by unfold len; omega
          simp only [List.map_cons,ll.1,ll.2]
          exact (List.Perm.swap i (M-i) _).trans ((l.cons (M-i)).cons i)
        · simp [p,Nat.mul_succ,List.replicate_succ]

theorem residual (a b M : Nat) (size : (a+b)%2 = (M+1)%2)
    (ok : M%2 = 0 ∨ ¬ (a%2 = 1 ∧ b%2 = 1)) :
    (M%2 = 1 ∧ a%2 = 0 ∧ b%2 = 0) ∨ (M%2 = 0 ∧ a%2 + b%2 = 1) := by
  omega

theorem separation (i j k : Nat) :
    (4*i+2)+(4*j+2) ≠ 4*k+2 ∧ (2*i+1)+(2*j+1) ≠ 2*k+1 := by omega

def put (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y :: put x ys

def exampleCheck (core : List Nat) (edges leaves : List Edge) (M : Nat) : Bool :=
  (core ++ leaves.map Prod.snd).foldr put [] == List.range (M+1) &&
  ((edges ++ leaves).map len).foldr put [] == (List.range (M+1)).drop 1

theorem pathExample : exampleCheck [0,9,1,6] [(0,9),(9,1),(1,6)]
    [(0,2),(0,7),(9,8),(9,3),(9,5),(1,4)] 9 = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem doubleStar : exampleCheck [0,38] [(0,38)]
    (((List.range 37).map fun i => (38,i+1)) ++
     ((List.range 37).map fun i => (0,i+39))) 75 = true := by decide

end Anchors

#print axioms Anchors.obstruction
#print axioms Anchors.finish
#print axioms Anchors.pathExample
#print axioms Anchors.doubleStar

/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified executable sparse rational polynomials

Monomials are words in linearly ordered variables, and polynomials are association lists of
monomials and rational coefficients. Normalization sorts the words and merges equal monomials,
discarding zero coefficients. Evaluation takes values in any commutative rational algebra.

The executable operations retain their list representation so that the kernel can check closed
arithmetic certificates.

This is a modified Apache-2.0 port of
`VOA/Maintained/Foundations/Core/SparseRational.lean` in `jcguu95/Lean_VOA` at commit
`72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1`. See Popov and Rastelli,
*Vertex Operator Algebras in Lean*, v1.1, Definition 11.36, printed pp. 535–536.
-/

@[expose] public section

namespace TauCeti.SparseRational

/-- A list of rational coefficients paired with possibly unsorted variable words. -/
abbrev RawPoly (ι : Type*) := List (ℚ × List ι)
/-- A variable word, in sorted order when used as a normalized monomial. -/
abbrev Monomial (ι : Type*) := List ι
/-- The sparse list representation, normalized by sorting and merging monomials. -/
abbrev Poly (ι : Type*) := List (Monomial ι × ℚ)

/-- Fully structural insertion into a sorted monomial. -/
def insertVar [LinearOrder ι] (i : ι) : List ι → List ι
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: insertVar i js

/-- Structural insertion sort with equations that reduce in an ordinary-import certificate. -/
def sortWord [LinearOrder ι] : List ι → Monomial ι
  | [] => []
  | i :: is => insertVar i (sortWord is)

/-- Ordered insertion preserves the word up to permutation. -/
theorem insertVar_perm [LinearOrder ι] (i : ι) : ∀ w : List ι,
    (insertVar i w).Perm (i :: w)
  | [] => by simp [insertVar]
  | j :: js => by
      by_cases hij : i ≤ j
      · simp [insertVar, hij]
      · simpa [insertVar, hij] using
          ((insertVar_perm i js).cons j).trans (List.Perm.swap i j js)

/-- The sorted word is a permutation of the input. -/
theorem sortWord_perm [LinearOrder ι] : ∀ w : List ι, (sortWord w).Perm w
  | [] => by simp [sortWord]
  | i :: is => (insertVar_perm i (sortWord is)).trans ((sortWord_perm is).cons i)

/-- Structural lexicographic comparison used by the certificate evaluator. -/
def compareWord [LinearOrder ι] : List ι → List ι → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | i :: is, j :: js =>
      if i < j then .lt else if j < i then .gt else compareWord is js

/-- The lexicographic comparison returns equality exactly for equal words. -/
theorem compareWord_eq_iff [LinearOrder ι] : ∀ w v : List ι,
    compareWord w v = .eq ↔ w = v
  | [], [] => by simp [compareWord]
  | [], _ :: _ => by simp [compareWord]
  | _ :: _, [] => by simp [compareWord]
  | i :: is, j :: js => by
      by_cases hij : i < j
      · constructor
        · intro h
          simp [compareWord, hij] at h
        · intro h
          cases h
          exact (lt_irrefl i hij).elim
      · by_cases hji : j < i
        · constructor
          · intro h
            simp [compareWord, hij, hji] at h
          · intro h
            cases h
            exact (lt_irrefl i hji).elim
        · have heq : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
          subst j
          simp [compareWord, compareWord_eq_iff is js]

/-- Insert a coefficient at an already sorted word, merging equal words and dropping zero. -/
def insertSorted [LinearOrder ι] (w : Monomial ι) (q : ℚ) : Poly ι → Poly ι
  | [] => if q = 0 then [] else [(w, q)]
  | (v, c) :: P =>
      if q = 0 then (v, c) :: P
      else match compareWord w v with
        | .lt => (w, q) :: (v, c) :: P
        | .gt => (v, c) :: insertSorted w q P
        | .eq => if q + c = 0 then P else (v, q + c) :: P

/-- Sort one word and add its coefficient to the sparse list. -/
def insertQ [LinearOrder ι] (q : ℚ) (w : List ι) (P : Poly ι) : Poly ι :=
  insertSorted (sortWord w) q P

/-- Sort the raw monomials, merge their coefficients and discard zero terms. -/
def normalizeQ [LinearOrder ι] : RawPoly ι → Poly ι
  | [] => []
  | (q, w) :: P => insertQ q w (normalizeQ P)

/-- Read a sparse list as a raw list of coefficient-word pairs. -/
def toRaw (P : Poly ι) : RawPoly ι :=
  P.map fun t => (t.2, t.1)

/-- Merge two sparse lists, dropping a merged term whose coefficient vanishes. -/
def addQ [LinearOrder ι] : Poly ι → Poly ι → Poly ι
  | [], Q => Q
  | P, [] => P
  | (w, c) :: P, (v, d) :: Q =>
      match compareWord w v with
      | .lt => (w, c) :: addQ P ((v, d) :: Q)
      | .gt => (v, d) :: addQ ((w, c) :: P) Q
      | .eq =>
          if c + d = 0 then addQ P Q else (w, c + d) :: addQ P Q
termination_by P Q => P.length + Q.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- The empty list is a left identity for sparse addition. -/
@[simp] theorem addQ_nil_left [LinearOrder ι] (P : Poly ι) : addQ [] P = P := by
  simp [addQ]

/-- The empty list is a right identity for sparse addition. -/
@[simp] theorem addQ_nil_right [LinearOrder ι] (P : Poly ι) : addQ P [] = P := by
  cases P <;> simp [addQ]

/-- Scale all the coefficients, with the empty list representing scaling by zero. -/
def scaleQ [LinearOrder ι] (q : ℚ) (P : Poly ι) : Poly ι :=
  if q = 0 then [] else P.map fun t => (t.1, q * t.2)

/-- Add a finite list of sparse polynomials. -/
def sumQ [LinearOrder ι] : List (Poly ι) → Poly ι
  | [] => []
  | P :: Ps => addQ P (sumQ Ps)

/-- Scaling by a nonzero rational commutes with the structural merge.  This is an
executable equality, not merely equality after evaluation, and lets large certificates
be checked branchwise before their final collection. -/
theorem scaleQ_addQ [LinearOrder ι] (q : ℚ) (hq : q ≠ 0) : ∀ P Q : Poly ι,
    scaleQ q (addQ P Q) = addQ (scaleQ q P) (scaleQ q Q)
  | [], Q => by simp [scaleQ, hq]
  | P, [] => by simp [scaleQ, hq]
  | (w, c) :: P, (v, d) :: Q => by
      rw [addQ]
      generalize hcmp : compareWord w v = cmp
      cases cmp with
      | lt =>
          simp only [scaleQ, ite_eq_right hq, List.map_cons]
          simp only [addQ, hcmp]
          congr 1
          simpa [scaleQ, hq] using scaleQ_addQ q hq P ((v, d) :: Q)
      | gt =>
          simp only [scaleQ, ite_eq_right hq, List.map_cons]
          simp only [addQ, hcmp]
          congr 1
          simpa [scaleQ, hq] using scaleQ_addQ q hq ((w, c) :: P) Q
      | eq =>
          by_cases hcd : c + d = 0
          · have hqcd : q * c + q * d = 0 := by
              rw [← mul_add, hcd, mul_zero]
            rw [ite_eq_left hcd]
            simp only [scaleQ, ite_eq_right hq, List.map_cons]
            simp only [addQ, hcmp, ite_eq_left hqcd]
            simpa [scaleQ, hq] using scaleQ_addQ q hq P Q
          · have hqcd : q * c + q * d ≠ 0 := by
              rw [← mul_add]
              exact mul_ne_zero hq hcd
            rw [ite_eq_right hcd]
            simp only [scaleQ, ite_eq_right hq, List.map_cons]
            simp only [addQ, hcmp, ite_eq_right hqcd]
            rw [show List.map (fun t => (t.1, q * t.2)) (addQ P Q) =
                addQ (List.map (fun t => (t.1, q * t.2)) P)
                  (List.map (fun t => (t.1, q * t.2)) Q) by
              simpa [scaleQ, hq] using scaleQ_addQ q hq P Q]
            congr 2
            ring
termination_by P Q => P.length + Q.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Nonzero scaling commutes with the executable sparse sum. -/
theorem scaleQ_sumQ [LinearOrder ι] (q : ℚ) (hq : q ≠ 0) : ∀ Ps : List (Poly ι),
    scaleQ q (sumQ Ps) = sumQ (Ps.map (scaleQ q))
  | [] => by simp [sumQ, scaleQ, hq]
  | P :: Ps => by
      rw [sumQ, scaleQ_addQ q hq, scaleQ_sumQ q hq Ps]
      rfl

/-- Substitute a sparse polynomial for each monomial-coefficient term and sum the results. -/
def bindQ [LinearOrder ι] [LinearOrder κ]
    (P : Poly ι) (f : Monomial ι → ℚ → Poly κ) : Poly κ :=
  sumQ (P.map fun t => f t.1 t.2)

/-- Evaluate a monomial by multiplying the values of the letters of its word. -/
noncomputable def evalWord {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : ι → A) (w : List ι) : A :=
  (w.map x).prod

/-- Evaluate a sparse list by summing its coefficient-weighted monomial values. -/
noncomputable def evalSparse {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : ι → A) (P : Poly ι) : A :=
  (P.map fun t => algebraMap ℚ A t.2 * evalWord x t.1).sum

/-- Evaluate a raw list of coefficient-word pairs. -/
noncomputable def evalRaw {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : ι → A) (P : RawPoly ι) : A :=
  (P.map fun t => algebraMap ℚ A t.1 * evalWord x t.2).sum

/-- Permuting the variables in a monomial does not change its value. -/
theorem evalWord_perm {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : ι → A) {w v : List ι} (h : w.Perm v) :
    evalWord x w = evalWord x v := by
  simpa [evalWord] using (h.map x).prod_eq

/-- Sorting a word does not change its value. -/
theorem evalWord_sortWord [LinearOrder ι]
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A) (w : List ι) :
    evalWord x (sortWord w) = evalWord x w :=
  evalWord_perm x (sortWord_perm w)

/-- Inserting a term adds its evaluated contribution. -/
theorem evalSparse_insertSorted [LinearOrder ι]
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A)
    (w : Monomial ι) (q : ℚ) : ∀ P : Poly ι,
    evalSparse x (insertSorted w q P) =
      algebraMap ℚ A q * evalWord x w + evalSparse x P
  | [] => by
      by_cases hq : q = 0 <;> simp [insertSorted, hq, evalSparse]
  | (v, c) :: P => by
      by_cases hq : q = 0
      · simp [insertSorted, hq, evalSparse]
      · generalize hcmp : compareWord w v = cmp
        cases cmp with
        | lt => simp [insertSorted, hq, hcmp, evalSparse]
        | gt =>
            rw [insertSorted, ite_eq_right hq, hcmp]
            change algebraMap ℚ A c * evalWord x v +
                evalSparse x (insertSorted w q P) =
              algebraMap ℚ A q * evalWord x w +
                (algebraMap ℚ A c * evalWord x v + evalSparse x P)
            rw [evalSparse_insertSorted]
            ring
        | eq =>
            have hwvEq : w = v := (compareWord_eq_iff w v).mp hcmp
            subst v
            by_cases hqc : q + c = 0
            · rw [insertSorted, ite_eq_right hq, hcmp, ite_eq_left hqc]
              change evalSparse x P =
                algebraMap ℚ A q * evalWord x w +
                  (algebraMap ℚ A c * evalWord x w + evalSparse x P)
              rw [← add_assoc, ← add_mul, ← map_add, hqc, map_zero,
                zero_mul, zero_add]
            · rw [insertSorted, ite_eq_right hq, hcmp, ite_eq_right hqc]
              change algebraMap ℚ A (q + c) * evalWord x w + evalSparse x P =
                algebraMap ℚ A q * evalWord x w +
                  (algebraMap ℚ A c * evalWord x w + evalSparse x P)
              rw [map_add]
              ring

/-- Sorting and inserting a raw term adds its evaluated contribution. -/
theorem evalSparse_insertQ [LinearOrder ι]
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A)
    (q : ℚ) (w : List ι) (P : Poly ι) :
    evalSparse x (insertQ q w P) =
      algebraMap ℚ A q * evalWord x w + evalSparse x P := by
  rw [insertQ, evalSparse_insertSorted, evalWord_sortWord]

/-- Normalization preserves evaluation. -/
theorem evalSparse_normalizeQ [LinearOrder ι]
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A) :
    ∀ P : RawPoly ι, evalSparse x (normalizeQ P) = evalRaw x P
  | [] => by simp [normalizeQ, evalSparse, evalRaw]
  | (q, w) :: P => by
      rw [normalizeQ, evalSparse_insertQ, evalSparse_normalizeQ x P]
      simp [evalRaw]

/-- Reordering each pair into the raw convention preserves evaluation. -/
theorem evalRaw_toRaw [LinearOrder ι]
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A) (P : Poly ι) :
    evalRaw x (toRaw P) = evalSparse x P := by
  unfold evalRaw evalSparse toRaw
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rcases t with ⟨w, q⟩
  rfl

/-- The raw evaluation of concatenated lists is the sum of their values. -/
theorem evalRaw_append
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A) (P Q : RawPoly ι) :
    evalRaw x (P ++ Q) = evalRaw x P + evalRaw x Q := by
  simp [evalRaw, List.map_append, List.sum_append]

/-- Multiplying every raw coefficient scales the value by the same rational. -/
theorem evalRaw_scale
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A) (q : ℚ) :
    ∀ P : RawPoly ι,
      evalRaw x (P.map fun t => (q * t.1, t.2)) =
        algebraMap ℚ A q * evalRaw x P
  | [] => by simp [evalRaw]
  | (c, w) :: P => by
      change algebraMap ℚ A (q * c) * evalWord x w +
          evalRaw x (P.map fun t => (q * t.1, t.2)) =
        algebraMap ℚ A q *
          (algebraMap ℚ A c * evalWord x w + evalRaw x P)
      rw [evalRaw_scale x q P]
      rw [map_mul]
      ring

private theorem evalSparse_cons {A : Type*} [CommRing A] [Algebra ℚ A]
    (x : ι → A) (w : Monomial ι) (q : ℚ) (P : Poly ι) :
    evalSparse x ((w, q) :: P) = algebraMap ℚ A q * evalWord x w + evalSparse x P := rfl

/-- Sparse addition adds the two values. -/
theorem evalSparse_addQ [LinearOrder ι]
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A) :
    ∀ P Q : Poly ι,
      evalSparse x (addQ P Q) = evalSparse x P + evalSparse x Q
  | [], Q => by simp [evalSparse]
  | (w, c) :: P, [] => by simp [evalSparse]
  | (w, c) :: P, (v, d) :: Q => by
      rw [addQ]
      generalize hcmp : compareWord w v = cmp
      cases cmp with
      | lt =>
          rw [evalSparse_cons, evalSparse_addQ x P ((v, d) :: Q)]
          simp only [evalSparse_cons]
          ring
      | gt =>
          rw [evalSparse_cons, evalSparse_addQ x ((w, c) :: P) Q]
          simp only [evalSparse_cons]
          ring
      | eq =>
          have hwv : w = v := (compareWord_eq_iff w v).mp hcmp
          subst v
          by_cases hcd : c + d = 0
          · rw [ite_eq_left hcd, evalSparse_addQ x P Q]
            simp only [evalSparse_cons]
            have hmap : algebraMap ℚ A c + algebraMap ℚ A d = 0 := by
              rw [← map_add, hcd, map_zero]
            calc
              _ = (algebraMap ℚ A c + algebraMap ℚ A d) * evalWord x w +
                  (evalSparse x P + evalSparse x Q) := by rw [hmap, zero_mul, zero_add]
              _ = _ := by ring
          · rw [ite_eq_right hcd, evalSparse_cons, evalSparse_addQ x P Q, map_add]
            simp only [evalSparse_cons]
            ring
termination_by P Q => P.length + Q.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Sparse scaling multiplies the value by the image of the scale factor. -/
theorem evalSparse_scaleQ [LinearOrder ι]
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A) (q : ℚ) (P : Poly ι) :
    evalSparse x (scaleQ q P) = algebraMap ℚ A q * evalSparse x P := by
  by_cases hq : q = 0
  · simp [scaleQ, hq, evalSparse]
  · rw [scaleQ, ite_eq_right hq]
    induction P with
    | nil => simp [evalSparse]
    | cons t P ih =>
        rcases t with ⟨w, c⟩
        change algebraMap ℚ A (q * c) * evalWord x w +
            evalSparse x (P.map fun t => (t.1, q * t.2)) =
          algebraMap ℚ A q *
            (algebraMap ℚ A c * evalWord x w + evalSparse x P)
        rw [ih, map_mul]
        ring

/-- The sparse sum evaluates to the sum of the evaluations. -/
theorem evalSparse_sumQ [LinearOrder ι]
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : ι → A) :
    ∀ Ps : List (Poly ι),
      evalSparse x (sumQ Ps) = (Ps.map (evalSparse x)).sum
  | [] => by simp [sumQ, evalSparse]
  | P :: Ps => by
      rw [sumQ, evalSparse_addQ, evalSparse_sumQ x Ps]
      rfl

/-- The substitution evaluates to the sum of the substituted term values. -/
theorem evalSparse_bindQ [LinearOrder ι] [LinearOrder κ]
    {A : Type*} [CommRing A] [Algebra ℚ A] (x : κ → A)
    (P : Poly ι) (f : Monomial ι → ℚ → Poly κ) :
    evalSparse x (bindQ P f) =
      (P.map fun t => evalSparse x (f t.1 t.2)).sum := by
  rw [bindQ, evalSparse_sumQ]
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rcases t with ⟨w, q⟩
  rfl

example : normalizeQ (ι := ℕ) [(1, [1, 0]), (-1, [0, 1])] = [] := by
  norm_num [normalizeQ, insertQ, sortWord, insertVar, insertSorted, compareWord]

end TauCeti.SparseRational

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Ordered bilinear forms for finite sequences of vectors

Given a finite linearly ordered sequence `v : ι → N` of vectors in an `R`-module `N` equipped
with a bilinear form `ω`, the *ordered form* on `ι → R` is the bilinear form associated to the
upper-triangular matrix whose `(i, l)` entry is `ω (v i) (v l)` for `i < l`, `1` on the diagonal
`i = l`, and `0` for `i > l`.

When `ω` is alternating, the skew-symmetrization
`ω.orderedForm v x y - ω.orderedForm v y x` equals `ω (V x) (V y)`, where
`V = Fintype.linearCombination R v` sends `x` to `∑ i, x i • v i`. In particular,
`ω.orderedForm v` restricts to a symmetric bilinear form on `ker V`, is reversed with `ω`
negated under order reversal, and is invariant on `ker V` under cyclic rotations (`finRotate`).
For any bilinear form, reindexing preserves the ordered form when it preserves the relative
order of pairs with nonzero pairing. If `ω` is alternating and `v` factors monotonically through a
sequence `u : κ → N`,
`ω.orderedForm (u ∘ j) x y` equals the diagonal pairing `∑ i, x i * y i` plus the
upper-triangular pairing over `a < c` in `κ` of the block sums of `x` and `y` against
`ω (u a) (u c)`.

## Main definitions

* `LinearMap.BilinForm.orderedFormMatrix`: the matrix of the ordered form.
* `LinearMap.BilinForm.orderedForm`: the ordered bilinear form on `ι → R`.

## Main results

* `LinearMap.BilinForm.orderedForm_sub_swap`:
  `ω.orderedForm v x y - ω.orderedForm v y x = ω (V x) (V y)`.
* `LinearMap.BilinForm.isSymm_orderedForm_restrict_ker`: `ω.orderedForm v` is symmetric on
  `ker V`.
* `LinearMap.BilinForm.orderedForm_comp_equiv`, `LinearMap.BilinForm.orderedForm_comp_orderIso`,
  `LinearMap.BilinForm.orderedForm_comp_rev`, and
  `LinearMap.BilinForm.orderedForm_comp_finRotate_pow_of_mem_ker`: behaviour under reindexing,
  order isomorphisms, reversal, and cyclic rotations.
* `LinearMap.BilinForm.orderedForm_comp_monotone`: diagonal plus upper-triangular block-sum
  formula for monotone factorizations with alternating `ω`.

## References

* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties via toric geometry*, Selecta Math.
  (N.S.) 30 (2024), article 19, Proposition 3.8.
-/

public section

open Matrix

namespace LinearMap.BilinForm

section Basic

variable {R N ι : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]
  [Fintype ι] [LinearOrder ι]

/-- The matrix representing the ordered form attached to a sequence `v : ι → N` and bilinear form
`ω`: `ω (v i) (v l)` for `i < l`, `1` for `i = l`, and `0` for `i > l`. -/
def orderedFormMatrix (ω : LinearMap.BilinForm R N) (v : ι → N) : Matrix ι ι R :=
  Matrix.of fun i l ↦ if i < l then ω (v i) (v l) else if i = l then 1 else 0

omit [Fintype ι] in
theorem orderedFormMatrix_apply (ω : LinearMap.BilinForm R N) (v : ι → N) (i l : ι) :
    ω.orderedFormMatrix v i l = if i < l then ω (v i) (v l) else if i = l then 1 else 0 :=
  (rfl)

omit [Fintype ι] in
@[simp]
theorem orderedFormMatrix_apply_of_lt (ω : LinearMap.BilinForm R N) (v : ι → N) {i l : ι}
    (h : i < l) : ω.orderedFormMatrix v i l = ω (v i) (v l) := by
  simp [orderedFormMatrix_apply, h]

omit [Fintype ι] in
@[simp]
theorem orderedFormMatrix_apply_self (ω : LinearMap.BilinForm R N) (v : ι → N) (i : ι) :
    ω.orderedFormMatrix v i i = 1 := by
  simp [orderedFormMatrix_apply]

omit [Fintype ι] in
@[simp]
theorem orderedFormMatrix_apply_of_gt (ω : LinearMap.BilinForm R N) (v : ι → N) {i l : ι}
    (h : l < i) : ω.orderedFormMatrix v i l = 0 := by
  simp [orderedFormMatrix_apply, not_lt_of_gt h, ne_of_gt h]

/-- The ordered bilinear form on `ι → R` attached to `v : ι → N` and `ω`. -/
def orderedForm (ω : LinearMap.BilinForm R N) (v : ι → N) : LinearMap.BilinForm R (ι → R) :=
  (ω.orderedFormMatrix v).toBilin'

theorem orderedForm_def (ω : LinearMap.BilinForm R N) (v : ι → N) :
    ω.orderedForm v = (ω.orderedFormMatrix v).toBilin' :=
  (rfl)

/-- The matrix of the ordered form in the standard coordinate basis. -/
@[simp]
theorem toMatrix'_orderedForm (ω : LinearMap.BilinForm R N) (v : ι → N) :
    (ω.orderedForm v).toMatrix' = ω.orderedFormMatrix v :=
  BilinForm.toMatrix'_toBilin' _

/-- Explicit sum formula for the ordered bilinear form: the diagonal dot product plus the upper
triangular `ω`-weighted sum. -/
theorem orderedForm_apply (ω : LinearMap.BilinForm R N) (v : ι → N) (x y : ι → R) :
    ω.orderedForm v x y = (∑ i, x i * y i) +
      ∑ i, ∑ l ∈ Finset.univ.filter (i < ·), x i * y l * ω (v i) (v l) := by
  rw [orderedForm_def, Matrix.toBilin'_apply']
  have hsum : (x ⬝ᵥ ω.orderedFormMatrix v *ᵥ y) =
      ∑ i, ∑ l, x i * ω.orderedFormMatrix v i l * y l := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·), add_comm]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l hl hli
      have hlt : l < i := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hl).2) hli
      rw [orderedFormMatrix_apply_of_gt ω v hlt]
      ring
    · simp
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [orderedFormMatrix_apply_of_lt ω v (Finset.mem_filter.mp hl).2]
    ring

theorem orderedForm_single (ω : LinearMap.BilinForm R N) (v : ι → N) (i l : ι) :
    ω.orderedForm v (Pi.single i 1) (Pi.single l 1) =
      if i < l then ω (v i) (v l) else if i = l then 1 else 0 := by
  rw [orderedForm_def, Matrix.toBilin'_apply']
  simp [orderedFormMatrix_apply]

@[simp]
theorem orderedForm_single_of_lt (ω : LinearMap.BilinForm R N) (v : ι → N) {i l : ι}
    (h : i < l) :
    ω.orderedForm v (Pi.single i 1) (Pi.single l 1) = ω (v i) (v l) := by
  simp [orderedForm_single, h]

@[simp]
theorem orderedForm_single_self (ω : LinearMap.BilinForm R N) (v : ι → N) (i : ι) :
    ω.orderedForm v (Pi.single i 1) (Pi.single i 1) = 1 := by
  simp [orderedForm_single]

@[simp]
theorem orderedForm_single_of_gt (ω : LinearMap.BilinForm R N) (v : ι → N) {i l : ι}
    (h : l < i) :
    ω.orderedForm v (Pi.single i 1) (Pi.single l 1) = 0 := by
  simp [orderedForm_single, not_lt_of_gt h, ne_of_gt h]

end Basic

section SkewSymmetrization

variable {R N ι : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  [Fintype ι] [LinearOrder ι]

/-- Adding the ordered forms of `ω` and `-ω` cancels the upper-triangular terms and gives
twice the standard diagonal pairing. -/
theorem orderedForm_add_neg (ω : LinearMap.BilinForm R N) (v : ι → N) (x y : ι → R) :
    ω.orderedForm v x y + (-ω).orderedForm v x y = 2 * ∑ i, x i * y i := by
  simp only [orderedForm_apply, LinearMap.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-! ### Skew-symmetrization and symmetry on `ker V` -/

omit [Fintype ι] in
/-- Subtracting the transpose from the ordered-form matrix gives the Gram matrix of alternating
`ω` on `v`. -/
theorem orderedFormMatrix_sub_transpose {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt)
    (v : ι → N) :
    ω.orderedFormMatrix v - (ω.orderedFormMatrix v)ᵀ = BilinForm.toMatrixAux v ω := by
  ext i l
  simp only [Matrix.sub_apply, Matrix.transpose_apply, orderedFormMatrix_apply, toMatrixAux_apply]
  rcases lt_trichotomy i l with h | rfl | h
  · simp [h, not_lt_of_gt h, ne_of_gt h]
  · simp [hω.self_eq_zero]
  · simp [h, not_lt_of_gt h, ne_of_gt h, hω.neg_eq]

/-- For alternating `ω`, the difference `ω.orderedForm v x y - ω.orderedForm v y x` equals
`ω` evaluated on the linear combinations `V x` and `V y`. -/
theorem orderedForm_sub_swap {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (v : ι → N)
    (x y : ι → R) :
    ω.orderedForm v x y - ω.orderedForm v y x =
      ω (Fintype.linearCombination R v x) (Fintype.linearCombination R v y) := by
  rw [orderedForm_def, Matrix.toBilin'_apply', Matrix.toBilin'_apply']
  have hmat (i l : ι) :
      ω.orderedFormMatrix v i l - ω.orderedFormMatrix v l i = ω (v i) (v l) := by
    simpa only [Matrix.sub_apply, Matrix.transpose_apply, toMatrixAux_apply] using
      congrArg (fun M : Matrix ι ι R ↦ M i l) (orderedFormMatrix_sub_transpose hω v)
  have hdot (a b : ι → R) :
      a ⬝ᵥ ω.orderedFormMatrix v *ᵥ b = ∑ i, ∑ l, a i * ω.orderedFormMatrix v i l * b l := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hdot x y, hdot y x, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i l ↦ y i * ω.orderedFormMatrix v i l * x l), ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, Fintype.linearCombination_apply, map_sum,
    LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hmat i l]
  ring

theorem orderedForm_sub_flip {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (v : ι → N) :
    ω.orderedForm v - (ω.orderedForm v).flip =
      ω.comp (Fintype.linearCombination R v) (Fintype.linearCombination R v) :=
  LinearMap.BilinForm.ext fun x y ↦ orderedForm_sub_swap hω v x y

/-- If `x` lies in `ker V`, then `ω.orderedForm v x y = ω.orderedForm v y x` for every `y`. -/
theorem orderedForm_comm_of_mem_ker_left {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (v : ι → N)
    {x : ι → R} (hx : x ∈ LinearMap.ker (Fintype.linearCombination R v)) (y : ι → R) :
    ω.orderedForm v x y = ω.orderedForm v y x := by
  rw [← sub_eq_zero, orderedForm_sub_swap hω v x y, LinearMap.mem_ker.mp hx, map_zero,
    LinearMap.zero_apply]

/-- Restricted to `ker V`, the ordered form is symmetric. -/
theorem isSymm_orderedForm_restrict_ker {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt)
    (v : ι → N) :
    ((ω.orderedForm v).restrict (LinearMap.ker (Fintype.linearCombination R v))).IsSymm :=
  ⟨fun x y ↦ orderedForm_comm_of_mem_ker_left hω v x.property y.val⟩

end SkewSymmetrization

/-! ### Reindexing and order reversal -/

section Reindex

variable {R N : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]

/-- Reindexing `v` along an equivalence `e` preserves `orderedForm` whenever `e` preserves the
relative order of pairs with nonzero `ω`-pairing. -/
theorem orderedForm_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] (ω : LinearMap.BilinForm R N) (v : ι → N) (e : κ ≃ ι)
    (he : ∀ i l, ω (v (e i)) (v (e l)) ≠ 0 → (i < l ↔ e i < e l)) (x y : ι → R) :
    ω.orderedForm (v ∘ e) (x ∘ e) (y ∘ e) = ω.orderedForm v x y := by
  rw [orderedForm_apply, orderedForm_apply]
  congr 1
  · exact Equiv.sum_comp e (fun i ↦ x i * y i)
  · simp_rw [Function.comp_apply, Finset.sum_filter]
    refine Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun l ↦ ?_
    by_cases h : ω (v (e i)) (v (e l)) = 0
    · simp [h]
    · simp only [he i l h]

/-- Reindexing along an order isomorphism preserves `orderedForm`. -/
theorem orderedForm_comp_orderIso {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] (ω : LinearMap.BilinForm R N) (v : ι → N) (e : κ ≃o ι)
    (x y : ι → R) :
    ω.orderedForm (v ∘ e) (x ∘ e) (y ∘ e) = ω.orderedForm v x y :=
  ω.orderedForm_comp_equiv v e.toEquiv (fun _ _ _ ↦ e.lt_iff_lt.symm) x y

/-- An order-reversing equivalence transposes the ordered pairing and flips the original
bilinear form. -/
theorem orderedForm_comp_orderIso_dual {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] (ω : LinearMap.BilinForm R N) (v : ι → N) (e : κ ≃o ιᵒᵈ)
    (x y : ι → R) :
    let f := e.toEquiv.trans OrderDual.ofDual
    ω.orderedForm (v ∘ f) (x ∘ f) (y ∘ f) = ω.flip.orderedForm v y x := by
  intro f
  rw [orderedForm_apply, orderedForm_apply]
  congr 1
  · exact (Equiv.sum_comp f (fun i ↦ x i * y i)).trans
      (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  · simp_rw [Finset.sum_filter, Function.comp_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i l ↦ if i < l then y i * x l * ω.flip (v i) (v l) else 0)]
    refine Fintype.sum_equiv f _ _ fun i ↦ Fintype.sum_equiv f _ _ fun l ↦ ?_
    have hlt : i < l ↔ f l < f i := e.lt_iff_lt.symm
    simp only [← hlt, mul_comm (x (f i)), LinearMap.BilinForm.flip_apply]

end Reindex

/-! ### Finite order reversal and cyclic rotations -/

section Rotation

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- Reversing the order on `Fin m` negates alternating `ω` and swaps `x` and `y` in
`orderedForm`. -/
theorem orderedForm_comp_rev {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) {m : ℕ}
    (v : Fin m → N) (x y : Fin m → R) :
    ω.orderedForm (v ∘ Fin.rev) (x ∘ Fin.rev) (y ∘ Fin.rev) = (-ω).orderedForm v y x := by
  have hflip : ω.flip = -ω := by
    ext a b
    simpa using (hω.neg_eq a b).symm
  have hrev : ⇑(Fin.revOrderIso.symm.toEquiv.trans OrderDual.ofDual : Fin m ≃ Fin m) =
      Fin.rev := by
    funext i
    simp
  simpa only [hrev, hflip] using ω.orderedForm_comp_orderIso_dual v Fin.revOrderIso.symm x y

private theorem sum_upper_finRotate_succ {n : ℕ} (ω : LinearMap.BilinForm R N)
    (v : Fin (n + 1) → N) (x y : Fin (n + 1) → R)
    (hker_x : ∑ i : Fin n, x i.succ • v i.succ = -(x 0 • v 0)) :
    (∑ i : Fin (n + 1), ∑ l ∈ Finset.univ.filter (i < ·),
      x (finRotate (n + 1) i) * y (finRotate (n + 1) l) *
        ω (v (finRotate (n + 1) i)) (v (finRotate (n + 1) l))) =
    (∑ i : Fin n, ∑ l ∈ Finset.univ.filter (i < ·),
      x i.succ * y l.succ * ω (v i.succ) (v l.succ)) +
      ω (-(x 0 • v 0)) (y 0 • v 0) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ∑ l ∈ Finset.univ.filter (Fin.last n < ·),
      x (finRotate (n + 1) (Fin.last n)) * y (finRotate (n + 1) l) *
        ω (v (finRotate (n + 1) (Fin.last n))) (v (finRotate (n + 1) l)) = 0 := by
    simp [not_lt.mpr (Fin.le_last _)]
  have hterm (i : Fin n) :
      (∑ l ∈ Finset.univ.filter (i.castSucc < ·),
        x (finRotate (n + 1) i.castSucc) * y (finRotate (n + 1) l) *
          ω (v (finRotate (n + 1) i.castSucc)) (v (finRotate (n + 1) l))) =
      (∑ l ∈ Finset.univ.filter (i < ·), x i.succ * y l.succ * ω (v i.succ) (v l.succ)) +
        x i.succ * y 0 * ω (v i.succ) (v 0) := by
    have hfilt : Finset.univ.filter (i.castSucc < ·) =
        insert (Fin.last n) (Finset.image Fin.castSucc (Finset.univ.filter (i < ·))) := by
      ext l
      cases l using Fin.lastCases with
      | last => simp [Fin.castSucc_lt_last]
      | cast l => simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]
    have hrot (a : Fin n) : finRotate (n + 1) a.castSucc = a.succ := by ext; simp
    rw [hfilt, Finset.sum_insert (by simp [Fin.castSucc_ne_last]),
      Finset.sum_image (fun a _ b _ hab ↦ Fin.castSucc_injective n hab), add_comm]
    simp only [hrot, finRotate_last]
  simp_rw [hlast, add_zero, hterm, Finset.sum_add_distrib]
  congr 1
  rw [← hker_x, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private theorem sum_upper_succ {n : ℕ} (ω : LinearMap.BilinForm R N)
    (v : Fin (n + 1) → N) (x y : Fin (n + 1) → R)
    (hker_y : ∑ l : Fin n, y l.succ • v l.succ = -(y 0 • v 0)) :
    (∑ i : Fin (n + 1), ∑ l ∈ Finset.univ.filter (i < ·), x i * y l * ω (v i) (v l)) =
    ω (x 0 • v 0) (-(y 0 • v 0)) +
      ∑ i : Fin n, ∑ l ∈ Finset.univ.filter (i < ·),
        x i.succ * y l.succ * ω (v i.succ) (v l.succ) := by
  rw [Fin.sum_univ_succ]
  congr 1
  · have hfilt : Finset.univ.filter ((0 : Fin (n + 1)) < ·) =
        Finset.image Fin.succ Finset.univ := by
      ext l; cases l using Fin.cases <;> simp
    rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ Fin.succ_injective n hab), ← hker_y, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt : Finset.univ.filter (i.succ < ·) =
        Finset.image Fin.succ (Finset.univ.filter (i < ·)) := by
      ext l; cases l using Fin.cases <;> simp [Fin.succ_lt_succ_iff]
    rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ Fin.succ_injective n hab)]

private theorem sum_succ_eq_neg_of_mem_ker {n : ℕ} {v : Fin (n + 1) → N}
    {x : Fin (n + 1) → R} (hx : x ∈ LinearMap.ker (Fintype.linearCombination R v)) :
    ∑ i : Fin n, x i.succ • v i.succ = -(x 0 • v 0) := by
  have h := LinearMap.mem_ker.mp hx
  rw [Fintype.linearCombination_apply, Fin.sum_univ_succ] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Cyclic rotation by one step (`finRotate m`) preserves `orderedForm` on `ker V`, without
even requiring `ω` to be alternating. -/
theorem orderedForm_comp_finRotate_of_mem_ker {m : ℕ} (ω : LinearMap.BilinForm R N)
    (v : Fin m → N) {x y : Fin m → R}
    (hx : x ∈ LinearMap.ker (Fintype.linearCombination R v))
    (hy : y ∈ LinearMap.ker (Fintype.linearCombination R v)) :
    ω.orderedForm (v ∘ finRotate m) (x ∘ finRotate m) (y ∘ finRotate m) =
      ω.orderedForm v x y := by
  cases m with
  | zero => simp
  | succ n =>
    rw [orderedForm_apply, orderedForm_apply]
    congr 1
    · exact Equiv.sum_comp (finRotate (n + 1)) (fun i ↦ x i * y i)
    · have hker_x := sum_succ_eq_neg_of_mem_ker hx
      have hker_y := sum_succ_eq_neg_of_mem_ker hy
      simp_rw [Function.comp_apply]
      rw [sum_upper_finRotate_succ ω v x y hker_x, sum_upper_succ ω v x y hker_y]
      simp [map_neg, add_comm]

/-- Iterated cyclic rotations preserve `orderedForm` on `ker V`. -/
theorem orderedForm_comp_finRotate_pow_of_mem_ker {m : ℕ} (ω : LinearMap.BilinForm R N)
    (v : Fin m → N) (k : ℕ) {x y : Fin m → R}
    (hx : x ∈ LinearMap.ker (Fintype.linearCombination R v))
    (hy : y ∈ LinearMap.ker (Fintype.linearCombination R v)) :
    ω.orderedForm (v ∘ ⇑(finRotate m ^ k)) (x ∘ ⇑(finRotate m ^ k)) (y ∘ ⇑(finRotate m ^ k)) =
      ω.orderedForm v x y := by
  induction k generalizing v x y with
  | zero => simp
  | succ k ih =>
    have hpow : ⇑(finRotate m ^ (k + 1)) = ⇑(finRotate m ^ k) ∘ finRotate m := by
      rw [pow_succ, Equiv.Perm.coe_mul]
    rw [hpow, ← Function.comp_assoc v, ← Function.comp_assoc x, ← Function.comp_assoc y]
    rw [orderedForm_comp_finRotate_of_mem_ker ω (v ∘ ⇑(finRotate m ^ k))
      ((Fintype.comp_mem_ker_linearCombination_iff (finRotate m ^ k) v x).mpr hx)
      ((Fintype.comp_mem_ker_linearCombination_iff (finRotate m ^ k) v y).mpr hy)]
    exact ih v hx hy

end Rotation

/-! ### Monotone factorizations -/

section Monotone

variable {R N : Type*} [CommSemiring R] [AddCommMonoid N] [Module R N]

/-- If `ω` is alternating and `j` is monotone, `ω.orderedForm (u ∘ j) x y` is the diagonal
pairing plus the upper-triangular pairing of block sums over `κ`. -/
theorem orderedForm_comp_monotone {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt)
    {j : ι → κ} (hj : Monotone j) (u : κ → N) (x y : ι → R) :
    ω.orderedForm (u ∘ j) x y = (∑ i, x i * y i) +
      ∑ a : κ, ∑ c ∈ Finset.univ.filter (a < ·),
        (∑ i ∈ Finset.univ.filter (j · = a), x i) *
          (∑ l ∈ Finset.univ.filter (j · = c), y l) * ω (u a) (u c) := by
  rw [orderedForm_apply]
  congr 1
  simp_rw [Function.comp_apply, Finset.sum_filter]
  have hlt_iff (i l : ι) :
      (if i < l then x i * y l * ω (u (j i)) (u (j l)) else 0) =
        if j i < j l then x i * y l * ω (u (j i)) (u (j l)) else 0 := by
    by_cases h1 : i < l <;> by_cases h2 : j i < j l
    · simp [h1, h2]
    · have heq : j i = j l := le_antisymm (hj h1.le) (not_lt.mp h2)
      simp [h1, heq, hω.self_eq_zero]
    · exact absurd (lt_of_not_ge fun hle ↦ (not_lt_of_ge (hj hle)) h2) h1
    · simp [h1, h2]
  simp_rw [hlt_iff]
  calc
    ∑ i, ∑ l, (if j i < j l then x i * y l * ω (u (j i)) (u (j l)) else 0)
      = ∑ a : κ, ∑ i with j i = a, ∑ c : κ, ∑ l with j l = c,
          (if a < c then x i * y l * ω (u a) (u c) else 0) := by
        rw [← Finset.sum_fiberwise Finset.univ j]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_fiberwise Finset.univ j]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hl).2]
    _ = ∑ a : κ, ∑ c : κ, if a < c then
          (∑ i with j i = a, x i) * (∑ l with j l = c, y l) * ω (u a) (u c) else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        split_ifs with hac
        · simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        · simp
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp_rw [← Finset.sum_filter]

end Monotone

/-! ### Concrete checks -/

section Checks

-- For two copies of a vector `u` and an alternating form `ω`, `ω.orderedForm ![u, u]` takes
-- value `2` on `(1, -1)`.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (u : N) :
    ω.orderedForm ![u, u] ![1, -1] ![1, -1] = 2 := by
  rw [orderedForm_apply]
  simp [Finset.sum_filter, Fin.sum_univ_two, hω.self_eq_zero]
  ring

-- On the triangle of `ℙ²`, `![1, 1, 1]` has `orderedForm` value `2` in clockwise order and `4`
-- in counterclockwise order.
example :
    let ω : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
      (Matrix.detRowAlternating (R := ℤ) (n := Fin 2)).toMultilinearMap.toBilinMap
    ω.orderedForm ![![-1, -1], ![0, 1], ![1, 0]] ![1, 1, 1] ![1, 1, 1] = 2 ∧
      ω.orderedForm ![![1, 0], ![0, 1], ![-1, -1]] ![1, 1, 1] ![1, 1, 1] = 4 := by
  intro ω
  have hω (a b : Fin 2 → ℤ) : ω a b = a 0 * b 1 - a 1 * b 0 := by
    simpa [ω, Matrix.det] using Matrix.det_fin_two ![a, b]
  constructor <;> simp [orderedForm_apply, hω, Finset.sum_filter, Fin.sum_univ_three]

end Checks

end LinearMap.BilinForm

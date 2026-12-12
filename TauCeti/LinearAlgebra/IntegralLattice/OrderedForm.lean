/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.Algebra.Module.Lattice
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Ordered bilinear forms and kernel lattices for ray sequences

Given a finite linearly ordered sequence `v : ι → N` of vectors in an `R`-module `N` equipped
with an alternating bilinear form `ω`, the *ordered form* on `ι → R` is the bilinear form
associated to the upper-triangular matrix whose `(i, l)` entry is `ω (v i) (v l)` for `i < l`,
`1` on the diagonal `i = l`, and `0` for `i > l`.

The skew-symmetric part `orderedForm ω v x y - orderedForm ω v y x` equals `ω (V x) (V y)`,
where `V = Fintype.linearCombination R v` sends `x` to `∑ i, x i • v i`. In particular,
`orderedForm ω v` restricts to a symmetric bilinear form on `ker V`, and is invariant under
permutations preserving the relative order of non-`ω`-orthogonal pairs, reversed with `ω` negated
under order reversal, and invariant on `ker V` under cyclic rotations (`finRotate`). When `v`
factors monotonically through a sequence `u : κ → N`, `orderedForm ω (u ∘ j)` collapses to a sum
over `a < c` in `κ` of the block sums of `x` and `y` paired against `ω (u a) (u c)`.

For `N` over `ℤ`, the quotient `(ι → ℤ) ⧸ ker V` is torsion-free (so `ker V` is saturated in
`ι → ℤ`). When `ω` is right-separating and `v` spans `ℚ ⊗[ℤ] N`, the skew matrix
`ε_{i l} = ω (v i) (v l)` has kernel equal to `ker V` and rank equal to `finrank ℤ N`, so
`ker V` has rank `#ι - finrank ℤ N` (in particular `#ι - 2` in rank two). The rationalized
restriction `orderedFormLattice` is an integral lattice in `ℚ ⊗[ℤ] ker V`, which is even
whenever `N` has rank two, `ω` takes an odd value on a basis pair, and no `v i` is divisible by
`2`.

## Main definitions

* `TauCeti.IntegralLattice.orderedFormMatrix`: the matrix of the ordered form.
* `TauCeti.IntegralLattice.orderedForm`: the ordered bilinear form on `ι → R`.
* `TauCeti.IntegralLattice.orderedFormLattice`: the integral lattice on `ker V` equipped with
  the restricted ordered form.
* `TauCeti.IntegralLattice.orderedFormLattice.carrierEquiv`: the canonical identification of
  `ker V` with the carrier of `orderedFormLattice`.
* `TauCeti.IntegralLattice.orderedFormLatticeIsometryOfPerm` and
  `TauCeti.IntegralLattice.orderedFormLatticeIsometryOfFinRotate`: lattice isometries induced by
  order-compatible permutations and cyclic rotations.

## Main results

* `TauCeti.IntegralLattice.orderedForm_sub_swap`:
  `orderedForm ω v x y - orderedForm ω v y x = ω (V x) (V y)`.
* `TauCeti.IntegralLattice.isSymm_orderedForm_restrict_ker`: `orderedForm ω v` is symmetric on
  `ker V`.
* `TauCeti.IntegralLattice.orderedForm_comp_perm`,
  `TauCeti.IntegralLattice.orderedForm_comp_rev`, and
  `TauCeti.IntegralLattice.orderedForm_comp_finRotate_pow_of_mem_ker`: behaviour under
  permutations, reversal, and cyclic rotations.
* `TauCeti.IntegralLattice.orderedForm_comp_monotone`: block-sum formula for monotone
  factorizations.
* `TauCeti.IntegralLattice.isTorsionFree_quotient_ker_linearCombination`: `ker V` is saturated.
* `TauCeti.IntegralLattice.ker_skewMatrix_mulVecLin_eq_ker_linearCombination_int`,
  `TauCeti.IntegralLattice.rank_skewMatrix_rat_eq_finrank`, and
  `TauCeti.IntegralLattice.finrank_ker_linearCombination_int`: kernel and rank of the skew
  matrix and of `ker V`.
* `TauCeti.IntegralLattice.isEven_orderedFormLattice`: evenness of `orderedFormLattice` in rank
  two for non-2-divisible rays.

## References

* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties via toric geometry*, Selecta Math.
  (N.S.) 30 (2024), article 19, Proposition 3.8.
-/

public section

open Matrix Module TensorProduct

namespace TauCeti.IntegralLattice

universe u

section Basic

variable {R N ι : Type*} [CommRing R] [AddCommGroup N] [Module R N]
  [Fintype ι] [LinearOrder ι]

/-- The matrix representing the ordered form attached to a sequence `v : ι → N` and bilinear form
`ω`: `ω (v i) (v l)` for `i < l`, `1` for `i = l`, and `0` for `i > l`. -/
def orderedFormMatrix (ω : LinearMap.BilinForm R N) (v : ι → N) : Matrix ι ι R :=
  Matrix.of fun i l ↦ if i < l then ω (v i) (v l) else if i = l then 1 else 0

omit [Fintype ι] in
theorem orderedFormMatrix_apply (ω : LinearMap.BilinForm R N) (v : ι → N) (i l : ι) :
    orderedFormMatrix ω v i l = if i < l then ω (v i) (v l) else if i = l then 1 else 0 :=
  (rfl)

omit [Fintype ι] in
@[simp]
theorem orderedFormMatrix_apply_of_lt (ω : LinearMap.BilinForm R N) (v : ι → N) {i l : ι}
    (h : i < l) : orderedFormMatrix ω v i l = ω (v i) (v l) := by
  simp [orderedFormMatrix_apply, h]

omit [Fintype ι] in
@[simp]
theorem orderedFormMatrix_apply_self (ω : LinearMap.BilinForm R N) (v : ι → N) (i : ι) :
    orderedFormMatrix ω v i i = 1 := by
  simp [orderedFormMatrix_apply]

omit [Fintype ι] in
@[simp]
theorem orderedFormMatrix_apply_of_gt (ω : LinearMap.BilinForm R N) (v : ι → N) {i l : ι}
    (h : l < i) : orderedFormMatrix ω v i l = 0 := by
  simp [orderedFormMatrix_apply, not_lt_of_gt h, ne_of_gt h]

/-- The ordered bilinear form on `ι → R` attached to `v : ι → N` and `ω`. -/
def orderedForm (ω : LinearMap.BilinForm R N) (v : ι → N) : LinearMap.BilinForm R (ι → R) :=
  (orderedFormMatrix ω v).toBilin'

theorem orderedForm_def (ω : LinearMap.BilinForm R N) (v : ι → N) :
    orderedForm ω v = (orderedFormMatrix ω v).toBilin' :=
  (rfl)

/-- Explicit sum formula for the ordered bilinear form: the diagonal dot product plus the upper
triangular `ω`-weighted sum. -/
theorem orderedForm_apply (ω : LinearMap.BilinForm R N) (v : ι → N) (x y : ι → R) :
    orderedForm ω v x y = (∑ i, x i * y i) +
      ∑ i, ∑ l ∈ Finset.univ.filter (i < ·), x i * y l * ω (v i) (v l) := by
  rw [orderedForm_def, Matrix.toBilin'_apply']
  have hsum : (x ⬝ᵥ orderedFormMatrix ω v *ᵥ y) =
      ∑ i, ∑ l, x i * orderedFormMatrix ω v i l * y l := by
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

@[simp]
theorem orderedForm_single_of_lt (ω : LinearMap.BilinForm R N) (v : ι → N) {i l : ι}
    (h : i < l) :
    orderedForm ω v (Pi.single i 1) (Pi.single l 1) = ω (v i) (v l) := by
  rw [orderedForm_def, Matrix.toBilin'_apply']
  simp [h]

@[simp]
theorem orderedForm_single_self (ω : LinearMap.BilinForm R N) (v : ι → N) (i : ι) :
    orderedForm ω v (Pi.single i 1) (Pi.single i 1) = 1 := by
  rw [orderedForm_def, Matrix.toBilin'_apply']
  simp

@[simp]
theorem orderedForm_single_of_gt (ω : LinearMap.BilinForm R N) (v : ι → N) {i l : ι}
    (h : l < i) :
    orderedForm ω v (Pi.single i 1) (Pi.single l 1) = 0 := by
  rw [orderedForm_def, Matrix.toBilin'_apply']
  simp [h]

theorem orderedForm_single (ω : LinearMap.BilinForm R N) (v : ι → N) (i l : ι) :
    orderedForm ω v (Pi.single i 1) (Pi.single l 1) =
      if i < l then ω (v i) (v l) else if i = l then 1 else 0 := by
  rw [orderedForm_def, Matrix.toBilin'_apply']
  simp [orderedFormMatrix_apply]

/-- Averaging the ordered forms of `ω` and `-ω` cancels the upper-triangular terms and leaves
twice the standard diagonal pairing. -/
theorem orderedForm_add_neg (ω : LinearMap.BilinForm R N) (v : ι → N) (x y : ι → R) :
    orderedForm ω v x y + orderedForm (-ω) v x y = 2 * ∑ i, x i * y i := by
  simp only [orderedForm_apply, LinearMap.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-! ### Skew-symmetric part and symmetry on `ker V` -/

omit [Fintype ι] in
/-- The skew-symmetric part of `orderedFormMatrix ω v` is the Gram matrix of `ω` on `v`. -/
theorem orderedFormMatrix_sub_transpose {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt)
    (v : ι → N) :
    orderedFormMatrix ω v - (orderedFormMatrix ω v)ᵀ = Matrix.of fun i l ↦ ω (v i) (v l) := by
  ext i l
  simp only [Matrix.sub_apply, Matrix.transpose_apply, orderedFormMatrix_apply, Matrix.of_apply]
  rcases lt_trichotomy i l with h | rfl | h
  · simp [h, not_lt_of_gt h, ne_of_gt h]
  · simp [hω.self_eq_zero]
  · simp [h, not_lt_of_gt h, ne_of_gt h, hω.neg_eq]

/-- The skew-symmetric part of `orderedForm ω v` equals `ω` evaluated on the linear
combinations `V x` and `V y`. -/
theorem orderedForm_sub_swap {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (v : ι → N)
    (x y : ι → R) :
    orderedForm ω v x y - orderedForm ω v y x =
      ω (Fintype.linearCombination R v x) (Fintype.linearCombination R v y) := by
  rw [orderedForm_def, Matrix.toBilin'_apply', Matrix.toBilin'_apply']
  have hmat (i l : ι) :
      orderedFormMatrix ω v i l - orderedFormMatrix ω v l i = ω (v i) (v l) := by
    simpa using congrArg (fun M : Matrix ι ι R ↦ M i l) (orderedFormMatrix_sub_transpose hω v)
  have hdot (a b : ι → R) :
      a ⬝ᵥ orderedFormMatrix ω v *ᵥ b = ∑ i, ∑ l, a i * orderedFormMatrix ω v i l * b l := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  rw [hdot x y, hdot y x, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i l ↦ y i * orderedFormMatrix ω v i l * x l), ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, Fintype.linearCombination_apply, map_sum,
    LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hmat i l]
  ring

theorem orderedForm_sub_flip {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (v : ι → N) :
    orderedForm ω v - (orderedForm ω v).flip =
      ω.comp (Fintype.linearCombination R v) (Fintype.linearCombination R v) :=
  LinearMap.BilinForm.ext fun x y ↦ orderedForm_sub_swap hω v x y

/-- If `x` lies in `ker V`, then `orderedForm ω v x y = orderedForm ω v y x` for every `y`. -/
theorem orderedForm_comm_of_mem_ker_left {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (v : ι → N)
    {x : ι → R} (hx : x ∈ LinearMap.ker (Fintype.linearCombination R v)) (y : ι → R) :
    orderedForm ω v x y = orderedForm ω v y x := by
  rw [← sub_eq_zero, orderedForm_sub_swap hω v x y, LinearMap.mem_ker.mp hx, map_zero,
    LinearMap.zero_apply]

/-- Restricted to `ker V`, the ordered form is symmetric. -/
theorem isSymm_orderedForm_restrict_ker {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt)
    (v : ι → N) :
    ((orderedForm ω v).restrict (LinearMap.ker (Fintype.linearCombination R v))).IsSymm :=
  ⟨fun x y ↦ orderedForm_comm_of_mem_ker_left hω v x.property y.val⟩

end Basic

/-! ### Permutations, reversal, cyclic rotations, and monotone factorizations -/

section Invariance

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- Membership in `ker (Fintype.linearCombination R v)` is invariant under precomposition by an
equivalence of index types. -/
theorem comp_mem_ker_linearCombination_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → N) (e : κ ≃ ι) (x : ι → R) :
    x ∘ e ∈ LinearMap.ker (Fintype.linearCombination R (v ∘ e)) ↔
      x ∈ LinearMap.ker (Fintype.linearCombination R v) := by
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Function.comp_apply]
  rw [Equiv.sum_comp e (fun i ↦ x i • v i)]

/-- Reordering `v` by a permutation `σ` preserves `orderedForm` whenever `σ` preserves the
relative order of pairs with nonzero `ω`-pairing. -/
theorem orderedForm_comp_perm {ι : Type*} [Fintype ι] [LinearOrder ι]
    {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (v : ι → N) (σ : Equiv.Perm ι)
    (hσ : ∀ i l, i < l → σ l < σ i → ω (v (σ i)) (v (σ l)) = 0) (x y : ι → R) :
    orderedForm ω (v ∘ σ) (x ∘ σ) (y ∘ σ) = orderedForm ω v x y := by
  rw [orderedForm_apply, orderedForm_apply]
  congr 1
  · exact Equiv.sum_comp σ (fun i ↦ x i * y i)
  · simp_rw [Function.comp_apply, Finset.sum_filter]
    refine Fintype.sum_equiv σ _ _ fun i ↦ Fintype.sum_equiv σ _ _ fun l ↦ ?_
    rcases lt_trichotomy i l with hil | rfl | hli
    · by_cases hσlt : σ i < σ l
      · simp [hil, hσlt]
      · have hgt : σ l < σ i :=
          lt_of_le_of_ne (not_lt.mp hσlt) (fun h ↦ hil.ne (σ.injective h.symm))
        have hzero : ω (v (σ i)) (v (σ l)) = 0 := hσ i l hil hgt
        simp [hil, hσlt, hzero]
    · simp
    · by_cases hσlt : σ i < σ l
      · have hzero : ω (v (σ i)) (v (σ l)) = 0 := hω.isRefl.eq_zero (hσ l i hli hσlt)
        simp [not_lt_of_gt hli, hσlt, hzero]
      · simp [not_lt_of_gt hli, hσlt]

/-- Reindexing along an order isomorphism preserves `orderedForm`. -/
theorem orderedForm_comp_orderIso {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] (ω : LinearMap.BilinForm R N) (v : ι → N) (e : κ ≃o ι)
    (x y : ι → R) :
    orderedForm ω (v ∘ e) (x ∘ e) (y ∘ e) = orderedForm ω v x y := by
  rw [orderedForm_apply, orderedForm_apply]
  congr 1
  · exact Equiv.sum_comp e.toEquiv (fun i ↦ x i * y i)
  · simp_rw [Finset.sum_filter, Function.comp_apply]
    exact Fintype.sum_equiv e.toEquiv _ _ fun i ↦
      Fintype.sum_equiv e.toEquiv _ _ fun l ↦ by simp [e.lt_iff_lt]

/-- Reversing the order on `Fin m` negates `ω` and swaps `x` and `y` in `orderedForm`. -/
theorem orderedForm_comp_rev {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) {m : ℕ}
    (v : Fin m → N) (x y : Fin m → R) :
    orderedForm ω (v ∘ Fin.rev) (x ∘ Fin.rev) (y ∘ Fin.rev) = orderedForm (-ω) v y x := by
  rw [orderedForm_apply, orderedForm_apply]
  congr 1
  · exact Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp [mul_comm]
  · simp_rw [Finset.sum_filter, Function.comp_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i l ↦ if i < l then y i * x l * (-ω) (v i) (v l) else 0)]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦
      Fintype.sum_equiv Fin.revPerm _ _ fun l ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_lt_rev, LinearMap.neg_apply, mul_neg]
    split_ifs
    · rw [← hω.neg_eq (v i.rev) (v l.rev)]
      ring
    · rfl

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

/-- Cyclic rotation by one step (`finRotate m`) preserves `orderedForm` on `ker V`, without
even requiring `ω` to be alternating. -/
theorem orderedForm_comp_finRotate_of_mem_ker {m : ℕ} (ω : LinearMap.BilinForm R N)
    (v : Fin m → N) {x y : Fin m → R}
    (hx : x ∈ LinearMap.ker (Fintype.linearCombination R v))
    (hy : y ∈ LinearMap.ker (Fintype.linearCombination R v)) :
    orderedForm ω (v ∘ finRotate m) (x ∘ finRotate m) (y ∘ finRotate m) = orderedForm ω v x y := by
  cases m with
  | zero => simp
  | succ n =>
    rw [orderedForm_apply, orderedForm_apply]
    congr 1
    · exact Equiv.sum_comp (finRotate (n + 1)) (fun i ↦ x i * y i)
    · have hker_x : ∑ i : Fin n, x i.succ • v i.succ = -(x 0 • v 0) := by
        have h := LinearMap.mem_ker.mp hx
        rw [Fintype.linearCombination_apply, Fin.sum_univ_succ] at h
        exact eq_neg_of_add_eq_zero_right h
      have hker_y : ∑ l : Fin n, y l.succ • v l.succ = -(y 0 • v 0) := by
        have h := LinearMap.mem_ker.mp hy
        rw [Fintype.linearCombination_apply, Fin.sum_univ_succ] at h
        exact eq_neg_of_add_eq_zero_right h
      simp_rw [Function.comp_apply]
      rw [sum_upper_finRotate_succ ω v x y hker_x, sum_upper_succ ω v x y hker_y]
      simp [map_neg, add_comm]

/-- Iterated cyclic rotations preserve `orderedForm` on `ker V`. -/
theorem orderedForm_comp_finRotate_pow_of_mem_ker {m : ℕ} (ω : LinearMap.BilinForm R N)
    (v : Fin m → N) (k : ℕ) {x y : Fin m → R}
    (hx : x ∈ LinearMap.ker (Fintype.linearCombination R v))
    (hy : y ∈ LinearMap.ker (Fintype.linearCombination R v)) :
    orderedForm ω (v ∘ ⇑(finRotate m ^ k)) (x ∘ ⇑(finRotate m ^ k)) (y ∘ ⇑(finRotate m ^ k)) =
      orderedForm ω v x y := by
  induction k generalizing v x y with
  | zero => simp
  | succ k ih =>
    have hpow : ⇑(finRotate m ^ (k + 1)) = ⇑(finRotate m ^ k) ∘ finRotate m := by
      rw [pow_succ, Equiv.Perm.coe_mul]
    rw [hpow, ← Function.comp_assoc v, ← Function.comp_assoc x, ← Function.comp_assoc y]
    rw [orderedForm_comp_finRotate_of_mem_ker ω (v ∘ ⇑(finRotate m ^ k))
      ((comp_mem_ker_linearCombination_iff v (finRotate m ^ k) x).mpr hx)
      ((comp_mem_ker_linearCombination_iff v (finRotate m ^ k) y).mpr hy)]
    exact ih v hx hy

/-- When `v` factors monotonically as `u ∘ j`, `orderedForm ω (u ∘ j) x y` reduces to the
diagonal pairing plus the upper-triangular pairing of block sums over `κ`. -/
theorem orderedForm_comp_monotone {ι κ : Type*} [Fintype ι] [Fintype κ]
    [LinearOrder ι] [LinearOrder κ] {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt)
    {j : ι → κ} (hj : Monotone j) (u : κ → N) (x y : ι → R) :
    orderedForm ω (u ∘ j) x y = (∑ i, x i * y i) +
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

end Invariance

/-! ### Saturation, skew matrix kernel and rank, and kernel rank -/

section RankAndSaturation

/-- The quotient of `ι → R` by `ker (Fintype.linearCombination R v)` is torsion-free whenever `N`
is torsion-free, so `ker V` is saturated in `ι → R`. -/
theorem isTorsionFree_quotient_ker_linearCombination {R N ι : Type*} [CommRing R] [AddCommGroup N]
    [Module R N] [Module.IsTorsionFree R N] [Fintype ι] (v : ι → N) :
    Module.IsTorsionFree R ((ι → R) ⧸ LinearMap.ker (Fintype.linearCombination R v)) :=
  (Fintype.linearCombination R v).quotKerEquivRange.injective.moduleIsTorsionFree _
    (map_smul _)

/-- Multiplying the skew matrix `ε_{i l} = ω (v i) (v l)` by `x` computes `ω (v i) (V x)`. -/
@[simp]
theorem skewMatrix_mulVec_apply {R N ι : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Fintype ι] (ω : LinearMap.BilinForm R N) (v : ι → N) (x : ι → R) (i : ι) :
    ((Matrix.of fun a b ↦ ω (v a) (v b)) *ᵥ x) i =
      ω (v i) (Fintype.linearCombination R v x) := by
  simp [Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]

section Field

variable {K N ι : Type*} [Field K] [AddCommGroup N] [Module K N] [Fintype ι]

/-- Over a field, if `ω` is right-separating and `v` spans `N`, then the kernel of the skew
matrix `ε` equals `ker V`. -/
theorem ker_skewMatrix_mulVecLin_eq_ker_linearCombination {ω : LinearMap.BilinForm K N}
    (hω : ω.SeparatingRight) {v : ι → N} (hspan : Submodule.span K (Set.range v) = ⊤) :
    LinearMap.ker (Matrix.of fun a b ↦ ω (v a) (v b)).mulVecLin =
      LinearMap.ker (Fintype.linearCombination K v) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    refine hω _ fun u ↦ ?_
    have hu : u ∈ Submodule.span K (Set.range v) := hspan ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      simpa [skewMatrix_mulVec_apply] using congrFun hx i
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  · intro hx
    ext i
    simp [hx]

omit [Fintype ι] in
/-- Over a field, if `ω` is right-separating and `v` spans `N`, then the skew matrix `ε` has
rank equal to `finrank K N`. -/
theorem rank_skewMatrix_eq_finrank [Finite ι]
    {ω : LinearMap.BilinForm K N} (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span K (Set.range v) = ⊤) :
    (Matrix.of fun a b ↦ ω (v a) (v b)).rank = Module.finrank K N := by
  have := Fintype.ofFinite ι
  have hrange : LinearMap.range (Fintype.linearCombination K v) = ⊤ := by
    rw [Fintype.range_linearCombination, hspan]
  have h1 := (Matrix.of fun a b ↦ ω (v a) (v b)).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (Fintype.linearCombination K v).finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, ker_skewMatrix_mulVecLin_eq_ker_linearCombination hω hspan]
    at h1
  rw [hrange, finrank_top] at h2
  omega

/-- Over a field, if `v` spans `N`, then `ker V` has dimension `#ι - finrank K N`. -/
theorem finrank_ker_linearCombination_field {v : ι → N}
    (hspan : Submodule.span K (Set.range v) = ⊤) :
    Module.finrank K (LinearMap.ker (Fintype.linearCombination K v)) =
      Fintype.card ι - Module.finrank K N := by
  have hrange : LinearMap.range (Fintype.linearCombination K v) = ⊤ := by
    rw [Fintype.range_linearCombination, hspan]
  have h := (Fintype.linearCombination K v).finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_pi] at h
  omega

end Field

section Int

variable {N ι : Type*} [AddCommGroup N] [Fintype ι]

/-- Over `ℤ`, if `ω` is right-separating and `v` spans `ℚ ⊗[ℤ] N`, then the kernel of the skew
matrix `ε` equals `ker V`. -/
theorem ker_skewMatrix_mulVecLin_eq_ker_linearCombination_int {ω : LinearMap.BilinForm ℤ N}
    (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    LinearMap.ker (Matrix.of fun a b ↦ ω (v a) (v b)).mulVecLin =
      LinearMap.ker (Fintype.linearCombination ℤ v) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    refine hω _ fun u ↦ Int.cast_injective (α := ℚ) ?_
    have hu : (ω.baseChange ℚ) ((1 : ℚ) ⊗ₜ[ℤ] u)
        ((1 : ℚ) ⊗ₜ[ℤ] Fintype.linearCombination ℤ v x) = 0 := by
      have hq : ∀ y ∈ Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i),
          (ω.baseChange ℚ) y ((1 : ℚ) ⊗ₜ[ℤ] Fintype.linearCombination ℤ v x) = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨i, rfl⟩ := hw
          rw [LinearMap.BilinForm.baseChange_tmul]
          have hi : ω (v i) (Fintype.linearCombination ℤ v x) = 0 := by
            simpa [skewMatrix_mulVec_apply] using congrFun hx i
          simp [hi]
        | zero => simp
        | add a b _ _ ha hb => simp [ha, hb]
        | smul c a _ ha => simp [ha]
      exact hq _ (hspan ▸ Submodule.mem_top)
    simpa [LinearMap.BilinForm.baseChange_tmul] using hu
  · intro hx
    ext i
    simp [hx]

omit [Fintype ι] in
/-- Over `ℤ`, if `ω` is right-separating and `v` spans `ℚ ⊗[ℤ] N`, then the rational skew matrix
`ε` has rank equal to `finrank ℤ N`. -/
theorem rank_skewMatrix_rat_eq_finrank [Finite ι] [Module.Free ℤ N]
    {ω : LinearMap.BilinForm ℤ N} (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    (Matrix.of fun a b ↦ (ω (v a) (v b) : ℚ)).rank = Module.finrank ℤ N := by
  have := Fintype.ofFinite ι
  have hωQ : (ω.baseChange ℚ).SeparatingRight :=
    LinearMap.SeparatingRight.baseChange_of_isLocalization ℚ (nonZeroDivisors ℤ) hω
  have hmat :
      (Matrix.of fun a b ↦ (ω (v a) (v b) : ℚ)) =
        Matrix.of fun a b ↦ (ω.baseChange ℚ) ((1 : ℚ) ⊗ₜ[ℤ] v a) ((1 : ℚ) ⊗ₜ[ℤ] v b) := by
    ext a b
    simp [LinearMap.BilinForm.baseChange_tmul]
  rw [hmat, rank_skewMatrix_eq_finrank hωQ hspan, Module.finrank_baseChange]

/-- Over `ℤ`, if `v` spans `ℚ ⊗[ℤ] N`, then `ker V` is a free `ℤ`-module of rank
`#ι - finrank ℤ N`. -/
theorem finrank_ker_linearCombination_int [Module.Free ℤ N] [Module.Finite ℤ N] {v : ι → N}
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ v)) =
      Fintype.card ι - Module.finrank ℤ N := by
  have hspan_range :
      Submodule.span ℚ (Set.range fun y : LinearMap.range (Fintype.linearCombination ℤ v) ↦
        (1 : ℚ) ⊗ₜ[ℤ] (y : N)) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨⟨v i, Fintype.range_linearCombination ℤ v ▸
      Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  let e : (LinearMap.range (Fintype.linearCombination ℤ v)).baseChange ℚ ≃ₗ[ℚ] ℚ ⊗[ℤ] N :=
    LinearEquiv.ofTop _ (by
      rw [Submodule.baseChange_eq_span, eq_top_iff, ← hspan_range, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact Submodule.subset_span ⟨y, y.property, rfl⟩)
  have hfin_range :
      Module.finrank ℤ (LinearMap.range (Fintype.linearCombination ℤ v)) = Module.finrank ℤ N := by
    have h1 : Module.finrank ℤ (LinearMap.range (Fintype.linearCombination ℤ v)) ≤
        Module.finrank ℤ N := Submodule.finrank_le _
    have h3 : Module.finrank ℚ ((LinearMap.range (Fintype.linearCombination ℤ v)).baseChange ℚ) ≤
        Module.finrank ℤ (LinearMap.range (Fintype.linearCombination ℤ v)) := by
      have hle := LinearMap.finrank_range_le
        ((LinearMap.range (Fintype.linearCombination ℤ v)).subtype.baseChange ℚ)
      rwa [Module.finrank_baseChange] at hle
    have h4 : Module.finrank ℚ ((LinearMap.range (Fintype.linearCombination ℤ v)).baseChange ℚ) =
        Module.finrank ℤ N := by
      rw [e.finrank_eq, Module.finrank_baseChange]
    omega
  have hfn := (Fintype.linearCombination ℤ v).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, hfin_range] at hfn
  omega

omit [Fintype ι] in
/-- In rank two, if `ω` is right-separating and `v` spans `ℚ ⊗[ℤ] N`, then the rational skew
matrix `ε` has rank `2`. -/
theorem rank_skewMatrix_rat_eq_two [Finite ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) {ω : LinearMap.BilinForm ℤ N} (hω : ω.SeparatingRight)
    {v : ι → N} (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    (Matrix.of fun a b ↦ (ω (v a) (v b) : ℚ)).rank = 2 := by
  rw [rank_skewMatrix_rat_eq_finrank hω hspan, hN]

/-- In rank two, if `v` spans `ℚ ⊗[ℤ] N`, then `ker V` has rank `#ι - 2`. -/
theorem finrank_ker_linearCombination_eq_sub_two [Module.Free ℤ N] [Module.Finite ℤ N]
    (hN : Module.finrank ℤ N = 2) {v : ι → N}
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ v)) = Fintype.card ι - 2 := by
  rw [finrank_ker_linearCombination_int hspan, hN]

end Int

end RankAndSaturation

/-! ### The kernel integral lattice and rank-two evenness -/

section Lattice

variable {N : Type*} [AddCommGroup N] {ι : Type u} [Fintype ι] [LinearOrder ι]

/-- The integral lattice on `ker (Fintype.linearCombination ℤ v)` equipped with the restricted
ordered form, living in `ℚ ⊗[ℤ] ker V`. -/
noncomputable def orderedFormLattice (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (v : ι → N) :
    IntegralLattice (ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ v)) :=
  ofIntegralForm ((orderedForm ω v).restrict (LinearMap.ker (Fintype.linearCombination ℤ v)))
    (isSymm_orderedForm_restrict_ker hω v)

namespace orderedFormLattice

/-- Canonical `ℤ`-linear equivalence identifying `ker V` with the carrier of
`orderedFormLattice`. -/
noncomputable def carrierEquiv (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) :
    LinearMap.ker (Fintype.linearCombination ℤ v) ≃ₗ[ℤ] orderedFormLattice ω hω v :=
  ofIntegralForm.carrierEquiv _ _

@[simp]
theorem coe_carrierEquiv_apply (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N)
    (x : LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (carrierEquiv ω hω v x : ℚ ⊗[ℤ] LinearMap.ker (Fintype.linearCombination ℤ v)) =
      1 ⊗ₜ[ℤ] x :=
  ofIntegralForm.coe_carrierEquiv_apply _ _ x

@[simp]
theorem integralForm_carrierEquiv (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N)
    (x y : LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (orderedFormLattice ω hω v).integralForm (carrierEquiv ω hω v x) (carrierEquiv ω hω v y) =
      orderedForm ω v x.val y.val :=
  ofIntegralForm.integralForm_carrierEquiv _ _ x y

@[simp]
theorem integralNorm_carrierEquiv (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N)
    (x : LinearMap.ker (Fintype.linearCombination ℤ v)) :
    (orderedFormLattice ω hω v).integralNorm (carrierEquiv ω hω v x) =
      orderedForm ω v x.val x.val := by
  rw [integralNorm_apply, integralForm_carrierEquiv]

end orderedFormLattice

/-- The `ℤ`-rank of `orderedFormLattice ω hω v` equals the rank of `ker V`. -/
theorem finrank_orderedFormLattice (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : ι → N) :
    Module.finrank ℤ (orderedFormLattice ω hω v) =
      Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ v)) :=
  (orderedFormLattice.carrierEquiv ω hω v).symm.finrank_eq

/-- In rank two, if `v` spans `ℚ ⊗[ℤ] N`, then `orderedFormLattice ω hω v` has rank
`#ι - 2`. -/
theorem finrank_orderedFormLattice_eq_sub_two [Module.Free ℤ N] [Module.Finite ℤ N]
    (hN : Module.finrank ℤ N = 2) (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) {v : ι → N}
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    Module.finrank ℤ (orderedFormLattice ω hω v) = Fintype.card ι - 2 := by
  rw [finrank_orderedFormLattice, finrank_ker_linearCombination_eq_sub_two hN hspan]

private noncomputable def kerPermEquiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → N) (e : κ ≃ ι) :
    LinearMap.ker (Fintype.linearCombination ℤ (v ∘ e)) ≃ₗ[ℤ]
      LinearMap.ker (Fintype.linearCombination ℤ v) where
  toFun x := ⟨x.val ∘ e.symm, by
    simpa [Function.comp_def] using
      (comp_mem_ker_linearCombination_iff (v ∘ e) e.symm x.val).mpr x.property⟩
  invFun y := ⟨y.val ∘ e, (comp_mem_ker_linearCombination_iff v e y.val).mpr y.property⟩
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

private noncomputable def orderedFormLatticeIsometryAux (ω : LinearMap.BilinForm ℤ N)
    (hω : ω.IsAlt) (v : ι → N) (e : Equiv.Perm ι)
    (hform : ∀ x y : ι → ℤ,
      x ∈ LinearMap.ker (Fintype.linearCombination ℤ v) →
      y ∈ LinearMap.ker (Fintype.linearCombination ℤ v) →
      orderedForm ω (v ∘ e) (x ∘ e) (y ∘ e) = orderedForm ω v x y) :
    Isometry (orderedFormLattice ω hω (v ∘ e)) (orderedFormLattice ω hω v) :=
  Isometry.ofCarrierEquiv
    (((orderedFormLattice.carrierEquiv ω hω (v ∘ e)).symm.trans (kerPermEquiv v e)).trans
      (orderedFormLattice.carrierEquiv ω hω v))
    fun x y ↦ by
      let x' := (orderedFormLattice.carrierEquiv ω hω (v ∘ e)).symm x
      let y' := (orderedFormLattice.carrierEquiv ω hω (v ∘ e)).symm y
      have hx : orderedFormLattice.carrierEquiv ω hω (v ∘ e) x' = x :=
        LinearEquiv.apply_symm_apply _ x
      have hy : orderedFormLattice.carrierEquiv ω hω (v ∘ e) y' = y :=
        LinearEquiv.apply_symm_apply _ y
      simp only [LinearEquiv.trans_apply]
      rw [orderedFormLattice.integralForm_carrierEquiv]
      conv_rhs => rw [← hx, ← hy, orderedFormLattice.integralForm_carrierEquiv]
      have hx_mem : (x'.val ∘ ⇑e.symm) ∈ LinearMap.ker (Fintype.linearCombination ℤ v) := by
        simpa [Function.comp_def] using
          (comp_mem_ker_linearCombination_iff (v ∘ e) e.symm x'.val).mpr x'.property
      have hy_mem : (y'.val ∘ ⇑e.symm) ∈ LinearMap.ker (Fintype.linearCombination ℤ v) := by
        simpa [Function.comp_def] using
          (comp_mem_ker_linearCombination_iff (v ∘ e) e.symm y'.val).mpr y'.property
      -- `kerPermEquiv` acts by precomposition with `e.symm`, matching `hform`.
      change orderedForm ω v (x'.val ∘ ⇑e.symm) (y'.val ∘ ⇑e.symm) =
        orderedForm ω (v ∘ e) x'.val y'.val
      have h := (hform (x'.val ∘ ⇑e.symm) (y'.val ∘ ⇑e.symm) hx_mem hy_mem).symm
      simpa [Function.comp_assoc] using h

/-- An index permutation preserving the order of pairs with nonzero `ω`-pairing induces a
lattice isometry between the corresponding ordered-form lattices. -/
noncomputable def orderedFormLatticeIsometryOfPerm (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt)
    (v : ι → N) (σ : Equiv.Perm ι)
    (hσ : ∀ i l, i < l → σ l < σ i → ω (v (σ i)) (v (σ l)) = 0) :
    Isometry (orderedFormLattice ω hω (v ∘ σ)) (orderedFormLattice ω hω v) :=
  orderedFormLatticeIsometryAux ω hω v σ fun x y _ _ ↦ orderedForm_comp_perm hω v σ hσ x y

/-- A cyclic rotation `finRotate m ^ k` induces a lattice isometry between the ordered-form
lattices on `Fin m`. -/
noncomputable def orderedFormLatticeIsometryOfFinRotate {m : ℕ} (ω : LinearMap.BilinForm ℤ N)
    (hω : ω.IsAlt) (v : Fin m → N) (k : ℕ) :
    Isometry (orderedFormLattice ω hω (v ∘ ⇑(finRotate m ^ k))) (orderedFormLattice ω hω v) :=
  orderedFormLatticeIsometryAux ω hω v (finRotate m ^ k)
    fun _ _ hx hy ↦ orderedForm_comp_finRotate_pow_of_mem_ker ω v k hx hy

@[simp]
theorem carrierEquiv_symm_orderedFormLatticeIsometryOfPerm (ω : LinearMap.BilinForm ℤ N)
    (hω : ω.IsAlt) (v : ι → N) (σ : Equiv.Perm ι)
    (hσ : ∀ i l, i < l → σ l < σ i → ω (v (σ i)) (v (σ l)) = 0)
    (x : LinearMap.ker (Fintype.linearCombination ℤ (v ∘ σ))) :
    ((orderedFormLattice.carrierEquiv ω hω v).symm
      ((orderedFormLatticeIsometryOfPerm ω hω v σ hσ).carrierEquiv
        (orderedFormLattice.carrierEquiv ω hω (v ∘ σ) x))).val = x.val ∘ ⇑σ.symm := by
  simp [orderedFormLatticeIsometryOfPerm, orderedFormLatticeIsometryAux, kerPermEquiv]

@[simp]
theorem carrierEquiv_symm_orderedFormLatticeIsometryOfFinRotate {m : ℕ}
    (ω : LinearMap.BilinForm ℤ N) (hω : ω.IsAlt) (v : Fin m → N) (k : ℕ)
    (x : LinearMap.ker (Fintype.linearCombination ℤ (v ∘ ⇑(finRotate m ^ k)))) :
    ((orderedFormLattice.carrierEquiv ω hω v).symm
      ((orderedFormLatticeIsometryOfFinRotate ω hω v k).carrierEquiv
        (orderedFormLattice.carrierEquiv ω hω (v ∘ ⇑(finRotate m ^ k)) x))).val =
      x.val ∘ ⇑(finRotate m ^ k).symm := by
  simp [orderedFormLatticeIsometryOfFinRotate, orderedFormLatticeIsometryAux, kerPermEquiv]

private theorem sum_mul_zmod2_split (x a₀ a₁ : ι → ZMod 2) :
    (∑ i, x i * a₀ i) * (∑ l, x l * a₁ l) =
      (∑ i, x i * x i * (a₀ i * a₁ i)) +
        ∑ i, ∑ l ∈ Finset.univ.filter (i < ·),
          x i * x l * (a₀ i * a₁ l + a₁ i * a₀ l) := by
  rw [Finset.sum_mul_sum]
  have hpart (i l : ι) :
      x i * a₀ i * (x l * a₁ l) =
        (if i = l then x i * x i * (a₀ i * a₁ i) else 0) +
          (if i < l then x i * x l * (a₀ i * a₁ l) else 0) +
            if l < i then x l * x i * (a₁ l * a₀ i) else 0 := by
    rcases lt_trichotomy i l with hil | rfl | hli
    · simp [hil, hil.ne, not_lt_of_gt hil]; ring
    · simp; ring
    · simp [hli, hli.ne', not_lt_of_gt hli]; ring
  simp_rw [hpart, Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ l, if i = l then x i * x i * (a₀ i * a₁ i) else 0) =
      ∑ i, x i * x i * (a₀ i * a₁ i) := by
    simp
  have h2 : (∑ i, ∑ l, if l < i then x l * x i * (a₁ l * a₀ i) else 0) =
      ∑ i, ∑ l, if i < l then x i * x l * (a₁ i * a₀ l) else 0 :=
    Finset.sum_comm
  rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> ring

private theorem zmod2_orderedForm_pair (e : Basis (Fin 2) ℤ N) {ω : LinearMap.BilinForm ℤ N}
    (hω : ω.IsAlt) (hodd : Odd (ω (e 0) (e 1))) (v₁ v₂ : N) :
    (ω v₁ v₂ : ZMod 2) =
      (e.repr v₁ 0 : ZMod 2) * (e.repr v₂ 1 : ZMod 2) +
        (e.repr v₁ 1 : ZMod 2) * (e.repr v₂ 0 : ZMod 2) := by
  have hω_mod : (ω (e 0) (e 1) : ZMod 2) = 1 := by
    have hne : (ω (e 0) (e 1) : ZMod 2) ≠ 0 :=
      (ZMod.intCast_eq_zero_iff_even).not.mpr (Int.not_even_iff_odd.mpr hodd)
    have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (hz _).resolve_left hne
  have hv₁ : v₁ = e.repr v₁ 0 • e 0 + e.repr v₁ 1 • e 1 := by
    have hs := e.sum_repr v₁
    rw [Fin.sum_univ_two] at hs
    exact hs.symm
  have hv₂ : v₂ = e.repr v₂ 0 • e 0 + e.repr v₂ 1 • e 1 := by
    have hs := e.sum_repr v₂
    rw [Fin.sum_univ_two] at hs
    exact hs.symm
  conv_lhs => rw [hv₁, hv₂]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    hω.self_eq_zero, mul_zero, add_zero, zero_add]
  rw [← hω.neg_eq (e 0) (e 1)]
  push_cast
  rw [hω_mod]
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  rw [hneg]
  ring

private theorem zmod2_coord_nonzero (e : Basis (Fin 2) ℤ N) {u : N}
    (hu : ¬ ∃ w : N, 2 • w = u) :
    (e.repr u 0 : ZMod 2) + (e.repr u 1 : ZMod 2) +
      (e.repr u 0 : ZMod 2) * (e.repr u 1 : ZMod 2) = 1 := by
  have hnot : ¬ (Even (e.repr u 0) ∧ Even (e.repr u 1)) := by
    rintro ⟨⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩⟩
    refine hu ⟨k₀ • e 0 + k₁ • e 1, ?_⟩
    have hu_eq := e.sum_repr u
    rw [Fin.sum_univ_two, hk₀, hk₁] at hu_eq
    rw [← hu_eq]
    module
  have hmod : (e.repr u 0 : ZMod 2) ≠ 0 ∨ (e.repr u 1 : ZMod 2) ≠ 0 := by
    by_contra h
    push Not at h
    exact hnot ⟨ZMod.intCast_eq_zero_iff_even.mp h.1, ZMod.intCast_eq_zero_iff_even.mp h.2⟩
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz (e.repr u 0 : ZMod 2) with h0 | h0 <;>
    rcases hz (e.repr u 1 : ZMod 2) with h1 | h1
  · exfalso; rcases hmod with h | h <;> exact h (by assumption)
  · rw [h0, h1]; decide
  · rw [h0, h1]; decide
  · rw [h0, h1]; decide

/-- On a rank-2 lattice `N` with an alternating form `ω` taking an odd value on a basis pair,
if no `v i` is divisible by `2`, then `orderedForm ω v x x` is even for every `x ∈ ker V`. -/
theorem even_orderedForm_self_of_mem_ker (e : Basis (Fin 2) ℤ N)
    {ω : LinearMap.BilinForm ℤ N} (hω : ω.IsAlt) (hodd : Odd (ω (e 0) (e 1)))
    {v : ι → N} (hv : ∀ i, ¬ ∃ w : N, 2 • w = v i) {x : ι → ℤ}
    (hx : x ∈ LinearMap.ker (Fintype.linearCombination ℤ v)) :
    Even (orderedForm ω v x x) := by
  let a₀ (i : ι) : ZMod 2 := (e.repr (v i) 0 : ZMod 2)
  let a₁ (i : ι) : ZMod 2 := (e.repr (v i) 1 : ZMod 2)
  have hsum0 : (∑ i, (x i : ZMod 2) * a₀ i) = 0 := by
    have h := congrArg (fun z : N ↦ ((e.repr z 0 : ℤ) : ZMod 2)) (LinearMap.mem_ker.mp hx)
    simpa [Fintype.linearCombination_apply, a₀, mul_comm] using h
  have hsum1 : (∑ i, (x i : ZMod 2) * a₁ i) = 0 := by
    have h := congrArg (fun z : N ↦ ((e.repr z 1 : ℤ) : ZMod 2)) (LinearMap.mem_ker.mp hx)
    simpa [Fintype.linearCombination_apply, a₁, mul_comm] using h
  rw [← ZMod.intCast_eq_zero_iff_even, orderedForm_apply]
  push_cast
  simp_rw [zmod2_orderedForm_pair e hω hodd]
  have hdiag : (∑ i, (x i : ZMod 2) * (x i : ZMod 2)) =
      ∑ i, (x i : ZMod 2) * (x i : ZMod 2) * (a₀ i * a₁ i) := by
    have hexp : ∑ i, (x i : ZMod 2) * (x i : ZMod 2) =
        ∑ i, ((x i : ZMod 2) * (x i : ZMod 2) * a₀ i +
          (x i : ZMod 2) * (x i : ZMod 2) * a₁ i +
          (x i : ZMod 2) * (x i : ZMod 2) * (a₀ i * a₁ i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := zmod2_coord_nonzero e (hv i)
      dsimp only [a₀, a₁]
      conv_lhs => rw [← mul_one ((x i : ZMod 2) * (x i : ZMod 2)), ← h1]
      ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hx2 (i : ι) : (x i : ZMod 2) * (x i : ZMod 2) = (x i : ZMod 2) := by
      have hz : ∀ a : ZMod 2, a * a = a := by decide
      exact hz _
    have hs0 : (∑ i, (x i : ZMod 2) * (x i : ZMod 2) * a₀ i) = 0 := by simpa [hx2] using hsum0
    have hs1 : (∑ i, (x i : ZMod 2) * (x i : ZMod 2) * a₁ i) = 0 := by simpa [hx2] using hsum1
    rw [hs0, hs1, zero_add, zero_add]
  rw [hdiag, ← sum_mul_zmod2_split (fun i ↦ (x i : ZMod 2)) a₀ a₁, hsum0, zero_mul]

/-- Under the hypotheses of `even_orderedForm_self_of_mem_ker`, `orderedFormLattice ω hω v` is
an even integral lattice. -/
theorem isEven_orderedFormLattice (e : Basis (Fin 2) ℤ N)
    {ω : LinearMap.BilinForm ℤ N} (hω : ω.IsAlt) (hodd : Odd (ω (e 0) (e 1)))
    {v : ι → N} (hv : ∀ i, ¬ ∃ w : N, 2 • w = v i) :
    (orderedFormLattice ω hω v).IsEven := by
  rw [(orderedFormLattice ω hω v).isEven_iff_of_integralForm_equiv
    ((orderedForm ω v).restrict (LinearMap.ker (Fintype.linearCombination ℤ v)))
    (orderedFormLattice.carrierEquiv ω hω v)
    (fun x ↦ orderedFormLattice.integralForm_carrierEquiv ω hω v x x)]
  exact fun x ↦ even_orderedForm_self_of_mem_ker e hω hodd hv x.property

end Lattice

/-! ### Concrete checks -/

section Checks

-- For an empty sequence of rays (`Fin 0`), the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (v : Fin 0 → N) :
    LinearMap.ker (Fintype.linearCombination R v) = ⊥ := by
  ext x; rw [Submodule.mem_bot, Subsingleton.elim x 0, LinearMap.mem_ker, map_zero]; simp

-- For a single nonzero ray in a torsion-free module, the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) :
    LinearMap.ker (Fintype.linearCombination R ![u]) = ⊥ := by
  ext x
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_one,
    Matrix.cons_val_zero, Submodule.mem_bot, smul_eq_zero, hu, or_false]
  exact ⟨fun h ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ h, fun h ↦ by simp [h]⟩

-- For two copies of a nonzero vector, `ker V` consists of `(x₀, x₁)` with `x₀ + x₁ = 0`.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) (x : Fin 2 → R) :
    x ∈ LinearMap.ker (Fintype.linearCombination R ![u, u]) ↔ x 0 + x 1 = 0 := by
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← add_smul,
    smul_eq_zero, hu, or_false]

-- For two copies of a vector `u` and an alternating form `ω`, `orderedForm ω ![u, u]` takes
-- value `2` on `(1, -1)`.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (u : N) :
    orderedForm ω ![u, u] ![1, -1] ![1, -1] = 2 := by
  rw [orderedForm_apply]
  simp [Finset.sum_filter, Fin.sum_univ_two, hω.self_eq_zero]
  ring

-- On the triangle of `ℙ²`, `![1, 1, 1]` has `orderedForm` value `2` in clockwise order and `4`
-- in counterclockwise order.
example :
    let ω : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
      (Matrix.detRowAlternating (R := ℤ) (n := Fin 2)).toMultilinearMap.toBilinMap
    orderedForm ω ![![-1, -1], ![0, 1], ![1, 0]] ![1, 1, 1] ![1, 1, 1] = 2 ∧
      orderedForm ω ![![1, 0], ![0, 1], ![-1, -1]] ![1, 1, 1] ![1, 1, 1] = 4 := by
  intro ω
  have hω (a b : Fin 2 → ℤ) : ω a b = a 0 * b 1 - a 1 * b 0 := by
    simpa [ω, Matrix.det] using Matrix.det_fin_two ![a, b]
  constructor <;> simp [orderedForm_apply, hω, Finset.sum_filter, Fin.sum_univ_three]

-- For a sequence of collinear rays `fun _ ↦ u`, the skew matrix `ε` vanishes identically even
-- when `ker V` has rank `m - 1`.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (m : ℕ) (u : N) :
    (Matrix.of fun (_ _ : Fin m) ↦ ω u u) = 0 := by
  ext i l; simp [hω.self_eq_zero]

example {N : Type*} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {m : ℕ}
    (hm : 1 ≤ m) {u : N} (hu : u ≠ 0) :
    Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) =
      m - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle : Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) ≤ 1 := by
    rw [Fintype.range_linearCombination, Set.range_const]
    exact (finrank_span_le_card (R := ℤ) ({u} : Set N)).trans (by simp)
  have hge : 1 ≤ Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) := by
    have hu_mem : u ∈ LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)) :=
      ⟨Pi.single ⟨0, hm⟩ 1, by simp [Fintype.linearCombination_apply]⟩
    have hpos : 0 < Module.finrank ℤ
        (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) :=
      Module.finrank_pos_iff.mpr ⟨⟨u, hu_mem⟩, 0, by simp [hu]⟩
    omega
  have hfn := (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hfn
  omega

end Checks

end TauCeti.IntegralLattice

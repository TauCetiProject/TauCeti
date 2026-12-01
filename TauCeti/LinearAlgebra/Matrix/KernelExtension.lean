/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Extending column frames along a matrix kernel

Let `A : Matrix σ P R` and `x : Matrix P σ R` be matrices such that `u * (A * x) = 1`. Over any
commutative semiring `R`, the column span `LinearMap.range x.mulVecLin` is disjoint from
`LinearMap.ker A.mulVecLin` (`Matrix.disjoint_range_mulVecLin_ker_of_mul_eq_one`), the column span
of `fromCols x y` is the supremum of the column spans of `x` and `y`
(`Matrix.range_mulVecLin_fromCols`), and any left-invertible `y` with `A * y = 0` has trivial
column overlap with `x` (`Matrix.eq_zero_of_mulVec_mem_range_mulVecLin`). Over any ring `R`,
`fromRows (u * A) (l - l * x * (u * A))` is an explicit left inverse of `fromCols x y` whenever
`A * y = 0` and `l * y = 1` (`Matrix.fromRows_mul_fromCols_eq_one_of_mul_eq_zero`). Over any
commutative ring `R`, every submodule `L` containing `LinearMap.range x.mulVecLin` splits as the
sum `LinearMap.range x.mulVecLin ⊔ (L ⊓ LinearMap.ker A.mulVecLin)`
(`Matrix.sup_inf_ker_eq_of_mul_eq_one`), so `fromCols x y` spans `L` whenever `y` spans
`L ⊓ LinearMap.ker A.mulVecLin` (`Matrix.range_mulVecLin_fromCols_eq_of_range_eq_inf_ker`).

Over a field `K` and a finite index type `P`, every subspace `L ≤ P → K` admits a left-invertible
basis matrix `y : Matrix P (Fin (Module.finrank K L)) K`
(`Submodule.exists_matrix_leftInv_range_mulVecLin_eq`). Applying this to
`L ⊓ LinearMap.ker A.mulVecLin` when `(A * x).det ≠ 0` yields `Matrix.exists_isKernelExtension`:
the columns of `x` extend to a left-invertible basis `fromCols x y` of `L` by a basis `y` of
`L ⊓ LinearMap.ker A.mulVecLin`.

## Main definitions

* `Matrix.IsKernelExtension`: predicate that the columns of `y : Matrix P (Fin s) K` form a basis of
  `L ⊓ LinearMap.ker A.mulVecLin` extending the columns of `x` to a left-invertible basis of `L`.

## Main results

* `Matrix.mul_eq_zero_iff_range_mulVecLin_le_ker`: `A * y = 0` iff the column span of `y` lies in
  `LinearMap.ker A.mulVecLin` (over any commutative semiring `R`).
* `Matrix.range_mulVecLin_fromCols`: column span of `fromCols x y` as the supremum of column spans
  (over any commutative semiring `R`).
* `Matrix.disjoint_range_mulVecLin_ker_of_mul_eq_one`,
  `Matrix.eq_zero_of_mulVec_mem_range_mulVecLin`: disjointness from `LinearMap.ker A.mulVecLin`
  and trivial column overlap (over any commutative semiring `R`).
* `Matrix.fromRows_mul_fromCols_eq_one_of_mul_eq_zero`: explicit left inverse of `fromCols x y`
  (over any ring `R`).
* `Matrix.sup_inf_ker_eq_of_mul_eq_one`, `Matrix.range_mulVecLin_fromCols_eq_of_range_eq_inf_ker`:
  internal direct-sum splitting and column span of `fromCols x y` (over any commutative ring `R`).
* `Submodule.exists_matrix_leftInv_range_mulVecLin_eq`: existence of a left-invertible basis matrix
  for any subspace `L ≤ P → K` over a field `K` and finite index type `P`.
* `Matrix.exists_isKernelExtension`: existence of a kernel extension `y` whenever `(A * x).det ≠ 0`
  and `LinearMap.range x.mulVecLin ≤ L`.

## Provenance

Adapted from `New.Filling.mul_eq_zero_of_colSpan_le_ker`, `New.Filling.IsKernelExtension`, and
`New.Filling.exists_isKernelExtension` in `src/New/Spanning/RemainingTerms/SiegelLemma.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module

namespace Matrix

/-! ### Column span and matrix kernel over a commutative semiring -/

section CommSemiring

variable {R σ P τ : Type*} [CommSemiring R]

/-- The product `A * y` vanishes if and only if the column span of `y` lies in the kernel of
`A.mulVecLin`. -/
theorem mul_eq_zero_iff_range_mulVecLin_le_ker [Fintype P] [Fintype τ]
    {A : Matrix σ P R} {y : Matrix P τ R} :
    A * y = 0 ↔ LinearMap.range y.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  classical
  constructor
  · rintro h _ ⟨v, rfl⟩
    simp [LinearMap.mem_ker, mulVec_mulVec, h]
  · intro h
    ext i j
    have hj : (A * y) *ᵥ Pi.single j 1 = 0 := by
      rw [← mulVec_mulVec]
      exact h ⟨Pi.single j 1, rfl⟩
    simpa [mulVec_single_one] using congrFun hj i

/-- The column span of `fromCols x y` is the supremum of the column spans of `x` and `y`. -/
theorem range_mulVecLin_fromCols [Fintype σ] [Fintype τ]
    (x : Matrix P σ R) (y : Matrix P τ R) :
    LinearMap.range (fromCols x y).mulVecLin =
      LinearMap.range x.mulVecLin ⊔ LinearMap.range y.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨c, rfl⟩
    rw [mulVecLin_apply, fromCols_mulVec]
    exact Submodule.add_mem_sup ⟨c ∘ Sum.inl, rfl⟩ ⟨c ∘ Sum.inr, rfl⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨Sum.elim r 0, ?_⟩
    rw [mulVecLin_apply, fromCols_mulVec_sumElim, mulVec_zero, add_zero, mulVecLin_apply]
  · rintro _ ⟨t, rfl⟩
    refine ⟨Sum.elim 0 t, ?_⟩
    rw [mulVecLin_apply, fromCols_mulVec_sumElim, mulVec_zero, zero_add, mulVecLin_apply]

/-- If `u * (A * x) = 1`, then `LinearMap.range x.mulVecLin` is disjoint from
`LinearMap.ker A.mulVecLin`. -/
theorem disjoint_range_mulVecLin_ker_of_mul_eq_one [Fintype σ] [Fintype P] [DecidableEq σ]
    {A : Matrix σ P R} {x : Matrix P σ R} {u : Matrix σ σ R} (hu : u * (A * x) = 1) :
    Disjoint (LinearMap.range x.mulVecLin) (LinearMap.ker A.mulVecLin) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨r, rfl⟩ hker
  have hr : r = 0 := by
    calc r = (u * (A * x)) *ᵥ r := by rw [hu, one_mulVec]
      _ = u *ᵥ (A *ᵥ (x *ᵥ r)) := by rw [← mulVec_mulVec, ← mulVec_mulVec]
      _ = 0 := by
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply] at hker
        rw [hker, mulVec_zero]
  simp [hr]

/-- If `u * (A * x) = 1`, `A * y = 0`, and `l * y = 1`, then only the zero combination of the
columns of `y` lies in the column span of `x`. -/
theorem eq_zero_of_mulVec_mem_range_mulVecLin [Fintype σ] [Fintype P] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    {A : Matrix σ P R} {x : Matrix P σ R} {y : Matrix P τ R}
    {u : Matrix σ σ R} {l : Matrix τ P R}
    (hu : u * (A * x) = 1) (hAy : A * y = 0) (hl : l * y = 1)
    {t : τ → R} (ht : y *ᵥ t ∈ LinearMap.range x.mulVecLin) : t = 0 := by
  have hker : y *ᵥ t ∈ LinearMap.ker A.mulVecLin :=
    mul_eq_zero_iff_range_mulVecLin_le_ker.mp hAy ⟨t, rfl⟩
  have hyt : y *ᵥ t = 0 :=
    Submodule.disjoint_def.mp (disjoint_range_mulVecLin_ker_of_mul_eq_one hu) _ ht hker
  calc t = (l * y) *ᵥ t := by rw [hl, one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hyt, mulVec_zero]

end CommSemiring

/-! ### Explicit left inverse over a ring -/

section Ring

variable {R σ P τ : Type*} [Ring R]

/-- Explicit left inverse for `fromCols x y`: if `u * (A * x) = 1`, `A * y = 0`, and `l * y = 1`,
then `fromRows (u * A) (l - l * x * (u * A))` is a left inverse of `fromCols x y`. -/
theorem fromRows_mul_fromCols_eq_one_of_mul_eq_zero [Fintype σ] [Fintype P]
    [DecidableEq σ] [DecidableEq τ]
    {A : Matrix σ P R} {x : Matrix P σ R} {y : Matrix P τ R}
    {u : Matrix σ σ R} {l : Matrix τ P R}
    (hu : u * (A * x) = 1) (hAy : A * y = 0) (hl : l * y = 1) :
    fromRows (u * A) (l - l * x * (u * A)) * fromCols x y = 1 := by
  have hCx : (u * A) * x = 1 := by rw [Matrix.mul_assoc, hu]
  have hCy : (u * A) * y = 0 := by rw [Matrix.mul_assoc, hAy, Matrix.mul_zero]
  have hDx : (l - l * x * (u * A)) * x = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc (l * x), hCx, Matrix.mul_one, sub_self]
  have hDy : (l - l * x * (u * A)) * y = 1 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc (l * x), hCy, Matrix.mul_zero, sub_zero, hl]
  rw [fromRows_mul_fromCols, hCx, hCy, hDx, hDy, fromBlocks_one]

end Ring

/-! ### Direct-sum splitting over a commutative ring -/

section CommRing

variable {R σ P τ : Type*} [CommRing R]

/-- If `u * (A * x) = 1` and `LinearMap.range x.mulVecLin ≤ L`, then `L` is the sum of
`LinearMap.range x.mulVecLin` and `L ⊓ LinearMap.ker A.mulVecLin`. -/
theorem sup_inf_ker_eq_of_mul_eq_one [Fintype σ] [Fintype P] [DecidableEq σ]
    {A : Matrix σ P R} {x : Matrix P σ R} {u : Matrix σ σ R} (hu : u * (A * x) = 1)
    {L : Submodule R (P → R)} (hL : LinearMap.range x.mulVecLin ≤ L) :
    LinearMap.range x.mulVecLin ⊔ (L ⊓ LinearMap.ker A.mulVecLin) = L := by
  have hu' : (A * x) * u = 1 := mul_eq_one_comm.mp hu
  refine le_antisymm (sup_le hL inf_le_left) fun v hv ↦ ?_
  have hxmem : x *ᵥ ((u * A) *ᵥ v) ∈ LinearMap.range x.mulVecLin := ⟨(u * A) *ᵥ v, rfl⟩
  have hker : v - x *ᵥ ((u * A) *ᵥ v) ∈ LinearMap.ker A.mulVecLin := by
    simp [LinearMap.mem_ker, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hu']
  have hmem : v - x *ᵥ ((u * A) *ᵥ v) ∈ L ⊓ LinearMap.ker A.mulVecLin :=
    ⟨L.sub_mem hv (hL hxmem), hker⟩
  simpa only [add_sub_cancel] using Submodule.add_mem_sup hxmem hmem

/-- If `u * (A * x) = 1`, `LinearMap.range x.mulVecLin ≤ L`, and
`LinearMap.range y.mulVecLin = L ⊓ LinearMap.ker A.mulVecLin`, then `fromCols x y` has column span
equal to `L`. -/
theorem range_mulVecLin_fromCols_eq_of_range_eq_inf_ker [Fintype σ] [Fintype P] [Fintype τ]
    [DecidableEq σ]
    {A : Matrix σ P R} {x : Matrix P σ R} {y : Matrix P τ R} {u : Matrix σ σ R}
    (hu : u * (A * x) = 1) {L : Submodule R (P → R)}
    (hL : LinearMap.range x.mulVecLin ≤ L)
    (hy : LinearMap.range y.mulVecLin = L ⊓ LinearMap.ker A.mulVecLin) :
    LinearMap.range (fromCols x y).mulVecLin = L := by
  rw [range_mulVecLin_fromCols, hy, sup_inf_ker_eq_of_mul_eq_one hu hL]

end CommRing

/-! ### Left-invertible basis matrices and kernel extensions over a field -/

section Field

variable {K σ P : Type*} [Field K] [Fintype P]

/-- For a finite index type `P`, every subspace `L` of `P → K` has a basis matrix
`y : Matrix P (Fin (finrank K L)) K` admitting a left inverse `l` (`l * y = 1`) and having column
span `L`. -/
theorem _root_.Submodule.exists_matrix_leftInv_range_mulVecLin_eq (L : Submodule K (P → K)) :
    ∃ (y : Matrix P (Fin (finrank K L)) K) (l : Matrix (Fin (finrank K L)) P K),
      l * y = 1 ∧ LinearMap.range y.mulVecLin = L := by
  classical
  let b : Basis (Fin (finrank K L)) K L := Module.finBasis K L
  let y : Matrix P (Fin (finrank K L)) K := Matrix.of fun p j ↦ (b j : P → K) p
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl L
  let r : (P → K) →ₗ[K] L := L.projectionOnto Q hQ
  let l : Matrix (Fin (finrank K L)) P K :=
    LinearMap.toMatrix' (b.equivFun.toLinearMap.comp r)
  have hy_vec (c : Fin (finrank K L) → K) : y *ᵥ c = (b.equivFun.symm c : P → K) := by
    ext p
    simp only [y, of_apply, mulVec, dotProduct, b.equivFun_symm_apply, Submodule.coe_sum,
      SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨y, l, ?_, ?_⟩
  · ext i j
    have hmul : (l * y) *ᵥ Pi.single j 1 = Pi.single j 1 := by
      rw [← mulVec_mulVec, hy_vec, ← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply]
      have hproj : r (b.equivFun.symm (Pi.single j 1) : P → K) =
          b.equivFun.symm (Pi.single j 1) :=
        Submodule.projectionOnto_apply_left hQ _
      rw [hproj, LinearEquiv.coe_coe, b.equivFun.apply_symm_apply]
    simpa [mulVec_single_one, Pi.single_apply, Matrix.one_apply] using congrFun hmul i
  · ext v
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨c, rfl⟩
      rw [hy_vec]
      exact (b.equivFun.symm c).property
    · intro hv
      refine ⟨b.equivFun ⟨v, hv⟩, ?_⟩
      rw [hy_vec, b.equivFun.symm_apply_apply]

/-- Predicate that the columns of `y : Matrix P (Fin s) K` form a basis of
`L ⊓ LinearMap.ker A.mulVecLin` extending the columns of `x` to a left-invertible basis of `L`. -/
structure IsKernelExtension [Fintype σ] [DecidableEq σ] (A : Matrix σ P K) (x : Matrix P σ K)
    (L : Submodule K (P → K)) {s : ℕ} (y : Matrix P (Fin s) K) : Prop where
  /-- The number of columns of `y` is the dimension of `L ⊓ ker A`. -/
  finrank_eq : finrank K ↥(L ⊓ LinearMap.ker A.mulVecLin) = s
  /-- The combined matrix `fromCols x y` admits a left inverse. -/
  exists_leftInv : ∃ M : Matrix (σ ⊕ Fin s) P K, M * fromCols x y = 1
  /-- The columns of `x` and `y` together span `L`. -/
  range_fromCols : LinearMap.range (fromCols x y).mulVecLin = L
  /-- The columns of `y` lie in `L`. -/
  range_le : LinearMap.range y.mulVecLin ≤ L
  /-- The columns of `y` lie in the kernel of `A`. -/
  mul_eq_zero : A * y = 0
  /-- Only the trivial combination of the columns of `y` lies in the column span of `x`. -/
  eq_zero_of_mulVec_mem : ∀ t : Fin s → K, y *ᵥ t ∈ LinearMap.range x.mulVecLin → t = 0

/-- If `(A * x).det ≠ 0` and `LinearMap.range x.mulVecLin ≤ L`, then the columns of `x` extend to a
left-invertible basis of `L` by a basis `y` of `L ⊓ LinearMap.ker A.mulVecLin`. -/
theorem exists_isKernelExtension [Fintype σ] [DecidableEq σ]
    {A : Matrix σ P K} {x : Matrix P σ K} (h_det : (A * x).det ≠ 0)
    {L : Submodule K (P → K)} (hL : LinearMap.range x.mulVecLin ≤ L) :
    ∃ (s : ℕ) (y : Matrix P (Fin s) K), IsKernelExtension A x L y := by
  obtain ⟨y, l, hl, hy⟩ := (L ⊓ LinearMap.ker A.mulVecLin).exists_matrix_leftInv_range_mulVecLin_eq
  have hu : (A * x)⁻¹ * (A * x) = 1 := nonsing_inv_mul (A * x) (isUnit_iff_ne_zero.mpr h_det)
  have hAy : A * y = 0 :=
    mul_eq_zero_iff_range_mulVecLin_le_ker.mpr (hy.le.trans inf_le_right)
  exact ⟨_, y,
    { finrank_eq := rfl
      exists_leftInv := ⟨_, fromRows_mul_fromCols_eq_one_of_mul_eq_zero hu hAy hl⟩
      range_fromCols := range_mulVecLin_fromCols_eq_of_range_eq_inf_ker hu hL hy
      range_le := hy.le.trans inf_le_left
      mul_eq_zero := hAy
      eq_zero_of_mulVec_mem := fun _ ht ↦
        eq_zero_of_mulVec_mem_range_mulVecLin hu hAy hl ht }⟩

end Field

end Matrix

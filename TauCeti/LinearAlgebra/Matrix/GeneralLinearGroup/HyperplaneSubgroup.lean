/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.IntegralDomain

/-!
# The rank-one hyperplane subgroup of `GL r R`

For a row vector `l : r → R` over a ring `R`, the invertible matrices of the form
`1 + Matrix.vecMulVec v l` (which act as the identity on the hyperplane `{x | l ⬝ᵥ x = 0}`) form a
subgroup `Matrix.GeneralLinearGroup.hyperplaneSubgroup l` of `GL r R`.

When `R` is commutative and `l` has at least one unit entry, the determinant restricts to a
surjective homomorphism `hyperplaneSubgroup l →* Rˣ`
(`Matrix.GeneralLinearGroup.det_comp_subtype_hyperplaneSubgroup_surjective`). Consequently,
whenever `hyperplaneSubgroup l` is finite and `ψ : Rˣ →* A` is a nontrivial homomorphism into an
integral domain `A`, the sum `∑ s : hyperplaneSubgroup l, ψ (det s)` vanishes
(`Matrix.GeneralLinearGroup.sum_hom_det_hyperplaneSubgroup_eq_zero`).

## Main definitions

* `Matrix.GeneralLinearGroup.hyperplaneSubgroup`: the subgroup of `GL r R` consisting of matrices
  of the form `1 + Matrix.vecMulVec v l`.

## Main results

* `Matrix.GeneralLinearGroup.mem_hyperplaneSubgroup_iff`: membership characterization.
* `Matrix.GeneralLinearGroup.det_comp_subtype_hyperplaneSubgroup_surjective`: surjectivity of `det`
  on `hyperplaneSubgroup l` whenever some entry of `l` is a unit.
* `Matrix.GeneralLinearGroup.sum_hom_det_hyperplaneSubgroup_eq_zero`: vanishing of the sum of
  `ψ (det s)` over a finite `hyperplaneSubgroup l` for any nontrivial `ψ : Rˣ →* A` into an
  integral domain.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/OneLift/FalseLifts/BottomOfTower.lean`
(`section Hyperplane`: `hyperplaneGroup`, `mem_hyperplaneGroup`,
`sum_inv_det_hyperplaneGroup_eq_zero`), generalized from `[Field k]` and `MulChar k ℂ` to `[Ring R]`
for the subgroup definition, `[CommRing R]` with `∃ b, IsUnit (l b)` for determinant surjectivity,
and arbitrary nontrivial `ψ : Rˣ →* A` into an integral domain `A` for the character sum.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- The subgroup of `GL r R` consisting of invertible matrices of the form `1 + vecMulVec v l` for
a fixed row `l : r → R`. -/
def hyperplaneSubgroup {R r : Type*} [Ring R] [Fintype r] [DecidableEq r] (l : r → R) :
    Subgroup (GL r R) where
  carrier := {s : GL r R | ∃ v : r → R, (s : Matrix r r R) = 1 + vecMulVec v l}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro s t ⟨v, hv⟩ ⟨v', hv'⟩
    refine ⟨v + (s : Matrix r r R) *ᵥ v', ?_⟩
    rw [Units.val_mul, hv', mul_add, mul_one, mul_vecMulVec, add_vecMulVec, ← add_assoc, ← hv]
  inv_mem' := by
    rintro s ⟨v, hv⟩
    refine ⟨-(((s⁻¹ : GL r R) : Matrix r r R) *ᵥ v), ?_⟩
    rw [neg_vecMulVec, ← mul_vecMulVec, eq_add_neg_iff_add_eq, ← s.inv_mul, hv, mul_add, mul_one]

/-- An element `s : GL r R` belongs to `hyperplaneSubgroup l` iff its underlying matrix has the form
`1 + vecMulVec v l`. -/
@[simp]
theorem mem_hyperplaneSubgroup_iff {R r : Type*} [Ring R] [Fintype r] [DecidableEq r] {l : r → R}
    {s : GL r R} :
    s ∈ hyperplaneSubgroup l ↔ ∃ v : r → R, (s : Matrix r r R) = 1 + vecMulVec v l :=
  Iff.rfl

/-- Over a commutative ring `R`, if `l : r → R` has a unit entry, then the determinant restricts
to a surjective homomorphism `hyperplaneSubgroup l →* Rˣ`. -/
theorem det_comp_subtype_hyperplaneSubgroup_surjective {R r : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] {l : r → R} (hl : ∃ b, IsUnit (l b)) :
    Function.Surjective (det.comp (hyperplaneSubgroup l).subtype) := by
  obtain ⟨b, u_b, hub⟩ := hl
  intro τ
  let v : r → R := Pi.single b ((τ.val - 1) * (u_b⁻¹ : Rˣ).val)
  have hdet : (1 + vecMulVec v l).det = τ.val := by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_single,
      ← hub, mul_comm (u_b : R), mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]
  refine ⟨⟨mk'' (1 + vecMulVec v l) (hdet.symm ▸ τ.isUnit),
    mem_hyperplaneSubgroup_iff.mpr ⟨v, by simp⟩⟩, ?_⟩
  ext
  simp [hdet]

/-- Over a commutative ring `R`, if `l : r → R` has a unit entry, `hyperplaneSubgroup l` is finite,
and `ψ : Rˣ →* A` is a nontrivial homomorphism into an integral domain `A`, then the sum of
`ψ (det s)` over `s : hyperplaneSubgroup l` vanishes. -/
theorem sum_hom_det_hyperplaneSubgroup_eq_zero {R r A : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] [CommRing A] [IsDomain A] {l : r → R} [Fintype (hyperplaneSubgroup l)]
    (hl : ∃ b, IsUnit (l b)) {ψ : Rˣ →* A} (hψ : ψ ≠ 1) :
    ∑ s : hyperplaneSubgroup l, ψ (det (s : GL r R)) = 0 := by
  refine sum_hom_units_eq_zero (ψ.comp (det.comp (hyperplaneSubgroup l).subtype)) ?_
  intro h1
  apply hψ
  ext u
  obtain ⟨s, hs⟩ := det_comp_subtype_hyperplaneSubgroup_surjective hl u
  have h1s := DFunLike.congr_fun h1 s
  simpa [MonoidHom.comp_apply, Subgroup.coe_subtype, hs] using h1s

end Matrix.GeneralLinearGroup

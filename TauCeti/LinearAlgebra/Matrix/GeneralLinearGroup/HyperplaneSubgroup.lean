/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.IntegralDomain
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# The hyperplane-fixing subgroup of `GL r R`

For a row vector `l : r → R` over a ring `R`, the invertible matrices of the form
`1 + Matrix.vecMulVec v l` (which fix the hyperplane `{x | l ⬝ᵥ x = 0}` pointwise) form a subgroup
`TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l` of `GL r R`.

When `R` is commutative and `l` is unimodular (`∃ w, l ⬝ᵥ w = 1`), the determinant restricts to a
surjective homomorphism `hyperplaneFixingSubgroup l →* Rˣ`
(`TauCeti.Matrix.GeneralLinearGroup.det_comp_subtype_hyperplaneFixingSubgroup_surjective`).
Consequently, whenever `hyperplaneFixingSubgroup l` is finite and `ψ : Rˣ →* A` is a nontrivial
homomorphism into an integral domain `A`, the sum `∑ s : hyperplaneFixingSubgroup l, ψ (det s)`
vanishes (`TauCeti.Matrix.GeneralLinearGroup.sum_hom_det_hyperplaneFixingSubgroup_eq_zero`).

## Main definitions

* `TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup`: the subgroup of `GL r R` consisting
  of matrices of the form `1 + Matrix.vecMulVec v l`.

## Main results

* `TauCeti.Matrix.GeneralLinearGroup.mem_hyperplaneFixingSubgroup_iff`: membership characterization.
* `TauCeti.Matrix.GeneralLinearGroup.mulVec_eq_self_of_mem_hyperplaneFixingSubgroup`: elements of
  `hyperplaneFixingSubgroup l` fix `{x | l ⬝ᵥ x = 0}` pointwise.
* `TauCeti.Matrix.GeneralLinearGroup.mem_hyperplaneFixingSubgroup_iff_forall_mulVec_eq_self`: for
  unimodular `l`, these are all the invertible matrices that do so.
* `TauCeti.Matrix.GeneralLinearGroup.toLin_mem_fixingSubgroup_ker_iff`: the same, read as the
  pointwise fixer of `ker (l ⬝ᵥ ·)` among the automorphisms of `r → R`.
* `TauCeti.Matrix.GeneralLinearGroup.det_comp_subtype_hyperplaneFixingSubgroup_surjective`:
  surjectivity of `det` on `hyperplaneFixingSubgroup l` whenever `∃ w, l ⬝ᵥ w = 1`.
* `TauCeti.Matrix.GeneralLinearGroup.sum_hom_det_hyperplaneFixingSubgroup_eq_zero`: vanishing of
  the sum of `ψ (det s)` over a finite `hyperplaneFixingSubgroup l` for any nontrivial
  `ψ : Rˣ →* A` into an integral domain.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `grh/src/New/OneLift/FalseLifts/BottomOfTower.lean`
(`section Hyperplane`: `hyperplaneGroup`, `mem_hyperplaneGroup`,
`sum_inv_det_hyperplaneGroup_eq_zero`), generalized from `[Field k]` and `MulChar k ℂ` to `[Ring R]`
for the subgroup definition, `[CommRing R]` with unimodular `∃ w, l ⬝ᵥ w = 1` for determinant
surjectivity, and arbitrary nontrivial `ψ : Rˣ →* A` into an integral domain `A` for the character
sum.
-/

public section

open _root_.Matrix

namespace TauCeti.Matrix.GeneralLinearGroup

/-- The subgroup of `GL r R` consisting of invertible matrices of the form `1 + vecMulVec v l` for
a fixed row `l : r → R` (each fixing `ker l` pointwise). -/
def hyperplaneFixingSubgroup {R r : Type*} [Ring R] [Fintype r] [DecidableEq r] (l : r → R) :
    Subgroup (GL r R) where
  carrier := {s : GL r R | ∃ v : r → R, (s : Matrix r r R) = 1 + vecMulVec v l}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro s t ⟨v, hv⟩ ⟨v', hv'⟩
    refine ⟨v + (s : Matrix r r R) *ᵥ v', ?_⟩
    rw [Units.val_mul, hv']
    simp [mul_add, mul_vecMulVec, add_vecMulVec, ← add_assoc, ← hv]
  inv_mem' := by
    rintro s ⟨v, hv⟩
    refine ⟨-(((s⁻¹ : GL r R) : Matrix r r R) *ᵥ v), ?_⟩
    have hmul : (1 : Matrix r r R) =
        (s⁻¹ : GL r R) + vecMulVec (((s⁻¹ : GL r R) : Matrix r r R) *ᵥ v) l := by
      simpa [mul_add, mul_vecMulVec] using congrArg (((s⁻¹ : GL r R) : Matrix r r R) * ·) hv
    simp [neg_vecMulVec, hmul]

/-- An element `s : GL r R` belongs to `hyperplaneFixingSubgroup l` iff its underlying matrix has
the form `1 + vecMulVec v l`. -/
@[simp]
theorem mem_hyperplaneFixingSubgroup_iff {R r : Type*} [Ring R] [Fintype r] [DecidableEq r]
    {l : r → R} {s : GL r R} :
    s ∈ hyperplaneFixingSubgroup l ↔ ∃ v : r → R, (s : Matrix r r R) = 1 + vecMulVec v l :=
  Iff.rfl

/-- Membership in `hyperplaneFixingSubgroup l` is decidable over a finite ring with decidable
equality. -/
instance instDecidablePredMemHyperplaneFixingSubgroup {R r : Type*} [Ring R] [Fintype R]
    [DecidableEq R] [Fintype r] [DecidableEq r] (l : r → R) :
    DecidablePred (· ∈ hyperplaneFixingSubgroup l) := fun _ ↦
  decidable_of_iff' _ mem_hyperplaneFixingSubgroup_iff

/-- Every element of `hyperplaneFixingSubgroup l` fixes the hyperplane `{x | l ⬝ᵥ x = 0}`
pointwise. -/
theorem mulVec_eq_self_of_mem_hyperplaneFixingSubgroup {R r : Type*} [Ring R] [Fintype r]
    [DecidableEq r] {l : r → R} {s : GL r R} (hs : s ∈ hyperplaneFixingSubgroup l) {x : r → R}
    (hx : l ⬝ᵥ x = 0) : (s : Matrix r r R) *ᵥ x = x := by
  obtain ⟨v, hv⟩ := hs
  simp [hv, add_mulVec, vecMulVec_mulVec, hx]

/-- If `l : r → R` is unimodular (`∃ w, l ⬝ᵥ w = 1`), an invertible matrix lies in
`hyperplaneFixingSubgroup l` exactly when it fixes `{x | l ⬝ᵥ x = 0}` pointwise. -/
theorem mem_hyperplaneFixingSubgroup_iff_forall_mulVec_eq_self {R r : Type*} [Ring R]
    [Fintype r] [DecidableEq r] {l : r → R} (hl : ∃ w : r → R, l ⬝ᵥ w = 1) {s : GL r R} :
    s ∈ hyperplaneFixingSubgroup l ↔ ∀ x : r → R, l ⬝ᵥ x = 0 → (s : Matrix r r R) *ᵥ x = x := by
  refine ⟨fun hs _ hx ↦ mulVec_eq_self_of_mem_hyperplaneFixingSubgroup hs hx, fun h ↦ ?_⟩
  obtain ⟨w, hw⟩ := hl
  refine mem_hyperplaneFixingSubgroup_iff.mpr
    ⟨(s : Matrix r r R) *ᵥ w - w, mulVec_injective (funext fun x ↦ ?_)⟩
  -- `x - w (l ⬝ᵥ x)` lies on the hyperplane, so `s` fixes it.
  have hx := h (x - MulOpposite.op (l ⬝ᵥ x) • w) (by
    rw [dotProduct_sub, dotProduct_smul, hw, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      one_mul, sub_self])
  rw [mulVec_sub, mulVec_smul, sub_eq_iff_eq_add] at hx
  simp only [add_mulVec, one_mulVec, vecMulVec_mulVec, hx, smul_sub]
  abel

/-- Over a commutative ring `R`, for unimodular `l`, the automorphism `toLin s` of `r → R` fixes the
kernel of `l ⬝ᵥ ·` pointwise exactly when `s ∈ hyperplaneFixingSubgroup l`. -/
theorem toLin_mem_fixingSubgroup_ker_iff {R r : Type*} [CommRing R] [Fintype r] [DecidableEq r]
    {l : r → R} (hl : ∃ w : r → R, l ⬝ᵥ w = 1) {s : GL r R} :
    GeneralLinearGroup.toLin s ∈ fixingSubgroup (Module.End R (r → R))ˣ
        (LinearMap.ker (dotProductEquiv R r l) : Set (r → R)) ↔
      s ∈ hyperplaneFixingSubgroup l := by
  rw [mem_hyperplaneFixingSubgroup_iff_forall_mulVec_eq_self hl, mem_fixingSubgroup_iff]
  simp [Units.smul_def]

private theorem det_hyperplaneSectionMatrix {R r : Type*} [CommRing R] [Fintype r] [DecidableEq r]
    {l w : r → R} (hw : l ⬝ᵥ w = 1) (τ : Rˣ) :
    (1 + vecMulVec ((τ.val - 1) • w) l).det = τ.val := by
  simpa [smul_dotProduct, dotProduct_comm w l, hw] using
    det_smul_one_add_vecMulVec (1 : R) ((τ.val - 1) • w) l

/-- A vector `w` with `l ⬝ᵥ w = 1` splits the determinant of the hyperplane-fixing subgroup:
the shear `1 + (τ - 1) w l` acts by `τ` on `w` and fixes the hyperplane pointwise. -/
noncomputable def hyperplaneFixingSubgroupDetSection {R r : Type*} [CommRing R]
    [Fintype r] [DecidableEq r] {l w : r → R} (hw : l ⬝ᵥ w = 1) :
    Rˣ →* hyperplaneFixingSubgroup l := by
  let M (τ : Rˣ) := 1 + vecMulVec ((τ.val - 1) • w) l
  refine
    { toFun := fun τ ↦
        ⟨GeneralLinearGroup.mk'' (M τ) ((det_hyperplaneSectionMatrix hw τ).symm ▸ τ.isUnit),
          mem_hyperplaneFixingSubgroup_iff.mpr ⟨_, rfl⟩⟩
      map_one' := ?_
      map_mul' := ?_ }
  · apply Subtype.ext
    apply Units.ext
    change M 1 = 1
    simp [M]
  · intro τ σ
    apply Subtype.ext
    apply Units.ext
    change M (τ * σ) = M τ * M σ
    have hP : vecMulVec w l * vecMulVec w l = vecMulVec w l := by
      rw [vecMulVec_mul_vecMulVec, hw, one_smul]
    simp only [M, smul_vecMulVec, Units.val_mul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hP]
    module

/-- Taking the determinant of the shear selected by the section recovers the original unit. -/
@[simp]
theorem det_hyperplaneFixingSubgroupDetSection {R r : Type*} [CommRing R]
    [Fintype r] [DecidableEq r] {l w : r → R} (hw : l ⬝ᵥ w = 1) (τ : Rˣ) :
    GeneralLinearGroup.det (hyperplaneFixingSubgroupDetSection hw τ : GL r R) = τ := by
  ext
  change (1 + vecMulVec ((τ.val - 1) • w) l).det = τ.val
  exact det_hyperplaneSectionMatrix hw τ

/-- Over a commutative ring `R`, if `l : r → R` is unimodular (`∃ w, l ⬝ᵥ w = 1`), then the
determinant restricts to a surjective homomorphism `hyperplaneFixingSubgroup l →* Rˣ`. -/
theorem det_comp_subtype_hyperplaneFixingSubgroup_surjective {R r : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] {l : r → R} (hl : ∃ w, l ⬝ᵥ w = 1) :
    Function.Surjective (GeneralLinearGroup.det.comp (hyperplaneFixingSubgroup l).subtype) := by
  obtain ⟨w, hw⟩ := hl
  exact fun τ ↦ ⟨hyperplaneFixingSubgroupDetSection hw τ,
    det_hyperplaneFixingSubgroupDetSection hw τ⟩

/-- Over a commutative ring `R`, if `l : r → R` is unimodular (`∃ w, l ⬝ᵥ w = 1`),
`hyperplaneFixingSubgroup l` is finite, and `ψ : Rˣ →* A` is a nontrivial homomorphism into an
integral domain `A`, then the sum of `ψ (det s)` over `s : hyperplaneFixingSubgroup l` vanishes. -/
theorem sum_hom_det_hyperplaneFixingSubgroup_eq_zero {R r A : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] [CommRing A] [IsDomain A] {l : r → R} [Fintype (hyperplaneFixingSubgroup l)]
    (hl : ∃ w : r → R, l ⬝ᵥ w = 1) {ψ : Rˣ →* A} (hψ : ψ ≠ 1) :
    ∑ s : hyperplaneFixingSubgroup l, ψ (GeneralLinearGroup.det (s : GL r R)) = 0 :=
  sum_hom_units_eq_zero
    (ψ.comp (GeneralLinearGroup.det.comp (hyperplaneFixingSubgroup l).subtype))
    fun h ↦ hψ <| (MonoidHom.cancel_right
      (det_comp_subtype_hyperplaneFixingSubgroup_surjective hl)).1
        (h.trans (MonoidHom.one_comp _).symm)

end TauCeti.Matrix.GeneralLinearGroup

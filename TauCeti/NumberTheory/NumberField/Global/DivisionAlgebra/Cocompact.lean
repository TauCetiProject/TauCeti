/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.DivisionAlgebra.NormOne
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeftMulMatrix
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Compactness of the adelic quotient of a division algebra

Let `D` be a finite-dimensional division algebra over a number field `K`, with adelic points
`D(𝔸)`, and let `D(𝔸)¹` be the group of units of `D(𝔸)` whose algebra norm has idele norm `1`
(`TauCeti.GlobalNumberFields.normOneUnits`). Then the quotients `Dˣ \ D(𝔸)¹` and
`Dˣ 𝔸ˣ \ D(𝔸)ˣ` are compact. For `D = K` the first is the compactness of the group of idele classes
of norm one, which contains the finiteness of the class number and Dirichlet's unit theorem. For
matrix algebras both fail: `D` must have no zero divisors.

The proof applies Minkowski's first theorem over the adeles to left multiplication on `D(𝔸)`, a
free `𝔸`-module of rank `n = [D : K]`. Fix an idele `t` of large norm. For `g ∈ D(𝔸)¹` the
determinant of `a ↦ t g a` has idele norm `|t| ^ n`, so some nonzero `ξ ∈ D` satisfies
`t⁻¹ g⁻¹ ξ ∈ B`, for `B` the unit box in the coordinates of a basis of `D`. As `D` is a division
algebra, `ξ` is a unit, and `u = g⁻¹ ξ` lies in the set of units in the compact set `t B` of norm
one. That set is compact in `D(𝔸)ˣ`, and `ξ⁻¹ g = u⁻¹`.

As in `TauCeti.GlobalNumberFields.normOneUnits`, the adelic points are any algebra `A` over the
adeles with a homomorphism `f : D → A` that makes `A` the base change of `D`. The hypothesis on `D`
is that it is a domain, which for a finite-dimensional algebra means that it is a division algebra.

## Main results

* `TauCeti.GlobalNumberFields.isCompact_setOf_mem_and_le_ideleNorm_algebraNorm`: the units in a
  compact subset of `A` whose norm is bounded below form a compact subset of `Aˣ`.
* `TauCeti.GlobalNumberFields.compactSpace_orbitRelQuotient_normOneUnits`: `Dˣ \ D(𝔸)¹` is compact.
* `TauCeti.GlobalNumberFields.compactSpace_orbitRelQuotient_units`: `Dˣ 𝔸ˣ \ D(𝔸)ˣ` is compact.

## References

* G. Fujisaki, *On the zeta-functions of the simple algebra over the field of rational numbers*,
  J. Fac. Sci. Univ. Tokyo 7 (1958), 567–604.
* A. Weil, *Basic Number Theory*, 3rd ed., Springer (1974), Chapter IV, §3.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021), Main
  Theorem 27.6.14.
-/

public section

open Matrix Module NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti.GlobalNumberFields

/-- In the coordinates of a basis, the inverse of the matrix of `a ↦ t • (g * a)` acts as
`a ↦ t⁻¹ • (g⁻¹ * a)`. -/
private theorem inv_scalar_mul_unitsLeftMulMatrix_mulVec {R A ι : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Fintype ι] [DecidableEq ι] (b : Basis ι R A) (t : Rˣ) (g : Aˣ) (a : A) :
    ((GeneralLinearGroup.scalar ι t * unitsLeftMulMatrix b g)⁻¹).val *ᵥ b.equivFun a =
      b.equivFun ((t⁻¹).val • ((g⁻¹).val * a)) := by
  rw [GeneralLinearGroup.scalar_commute, _root_.mul_inv_rev, ← map_inv, ← map_inv,
    GeneralLinearGroup.coe_scalar_mul, Matrix.smul_mulVec, coe_unitsLeftMulMatrix, map_smul]
  exact congrArg _ (Algebra.leftMulMatrix_mulVec_repr b _ a)

variable {K : Type*} [Field K] [NumberField K]

section Compact

variable {A : Type*} [Ring A] [Algebra 𝔸[K] A]

private theorem det_unitsLeftMulMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι 𝔸[K] A) (u : Aˣ) : GeneralLinearGroup.det (unitsLeftMulMatrix b u) =
      Units.map (Algebra.norm 𝔸[K] : A →* 𝔸[K]) u :=
  Units.ext (val_det_unitsLeftMulMatrix b u)

/-- **Units in a compact set with norm bounded below form a compact set.** Let `A` be an algebra
over the adeles, free of finite rank, and let `C` be a compact subset of `A` and `c > 0`. Then the
units of `A` in `C` whose algebra norm has idele norm at least `c` form a compact subset of `Aˣ`. -/
theorem isCompact_setOf_mem_and_le_ideleNorm_algebraNorm [Module.Free 𝔸[K] A]
    [Module.Finite 𝔸[K] A] [TopologicalSpace A] [IsModuleTopology 𝔸[K] A] {C : Set A}
    (hC : IsCompact C) {c : ℝ} (hc : 0 < c) :
    IsCompact {u : Aˣ | (u : A) ∈ C ∧
      c ≤ ((ideleNorm (Units.map (Algebra.norm 𝔸[K] : A →* 𝔸[K]) u) : ℝ≥0) : ℝ)} := by
  classical
  let b := Free.chooseBasis 𝔸[K] A
  convert (isClosedEmbedding_unitsLeftMulMatrix b).isCompact_preimage
    (GeneralLinearGroup.isCompact_setOf_mem_and_le_ideleNorm_det
      (hC.image (continuous_leftMulMatrix b)) hc) using 1
  ext u
  simp [det_unitsLeftMulMatrix, (Algebra.leftMulMatrix_injective b).eq_iff]

end Compact

variable {D A : Type*} [Ring D] [IsDomain D] [Algebra K D] [FiniteDimensional K D] [Ring A]
  [Algebra 𝔸[K] A] [Algebra K A] [IsScalarTower K 𝔸[K] A] [TopologicalSpace A]
  [IsModuleTopology 𝔸[K] A] {f : D →ₐ[K] A}

/-- **Fujisaki's lemma.** Let `D` be a division algebra over a number field `K` and let `A` be its
base change to the adeles. There is a compact subset of `Aˣ` into which every unit of norm one is
moved by left multiplication by some element of `Dˣ`. -/
theorem exists_isCompact_forall_exists_unitsMap_mul_mem (hf : IsBaseChange 𝔸[K] f.toLinearMap) :
    ∃ C : Set Aˣ, IsCompact C ∧ ∀ g ∈ normOneUnits K A, ∃ ξ : Dˣ,
      Units.map (f : D →* A) ξ * g ∈ C := by
  let b₀ := Module.finBasis K D
  let b := hf.basis b₀
  have := IsModuleTopology.toContinuousAdd 𝔸[K] A
  have : Module.Free 𝔸[K] A := .of_basis b
  have : Module.Finite 𝔸[K] A := .of_basis b
  -- Take a scalar idele `t` whose norm exceeds the Minkowski bound.
  obtain ⟨t, ht⟩ : ∃ t : 𝔸[K]ˣ,
      2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊ < (ideleNorm t : ℝ≥0) := by
    obtain ⟨c, hc⟩ := exists_gt (2 ^ Fintype.card (InfinitePlace K) * NNReal.sqrt ‖discr K‖₊)
    obtain ⟨t, ht⟩ := ideleNorm_surjective (K := K) (Units.mk0 c (pos_of_gt hc).ne')
    exact ⟨t, by simpa [ht] using hc⟩
  -- Let `B` be the compact set of elements of `A` whose coordinates, divided by `t`, lie in the
  -- unit box.
  let e := ModuleTopology.equivFunHomeomorph b
  let B : Set A := (fun a ↦ (t : 𝔸[K]) • a) '' (e.symm '' Set.univ.pi fun _ ↦ closedAdeleBox K 1)
  have hB : IsCompact B :=
    ((isCompact_univ_pi fun _ ↦ isCompact_closedAdeleBox K 1).image e.symm.continuous).image
      (IsModuleTopology.continuous_of_linearMap (LinearMap.lsmul 𝔸[K] A (t : 𝔸[K])))
  refine ⟨_, (isCompact_setOf_mem_and_le_ideleNorm_algebraNorm (K := K) hB one_pos).inv,
    fun g hg ↦ ?_⟩
  let y := GeneralLinearGroup.scalar (Fin (finrank K D)) t * unitsLeftMulMatrix b g
  have hy : ideleNorm (GeneralLinearGroup.det y) = ideleNorm t ^ finrank K D := by
    simp only [y, map_mul, det_unitsLeftMulMatrix, mem_normOneUnits_iff.1 hg, mul_one,
      GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow]
  obtain ⟨x, hx0, hx⟩ := GeneralLinearGroup.exists_ne_zero_inv_mulVec_mem y (by
    rw [hy, Fintype.card_fin, Units.val_pow_eq_pow_val]
    exact pow_lt_pow_left₀ ht zero_le (finrank_pos (R := K) (M := D)).ne')
  -- The rational vector `x` is the coordinate vector of a unit `ξ` of `D`, and `g⁻¹ ξ ∈ B`.
  let ξ : Dˣ := (FiniteDimensional.isUnit K (b₀.equivFun.symm.map_ne_zero_iff.2 hx0)).unit
  have hξ : algebraMap K 𝔸[K] ∘ x = b.equivFun (f ξ) := by
    ext1 i
    have h := hf.basis_repr_comp_apply b₀ (ξ : D) i
    rw [← b₀.equivFun_apply, IsUnit.unit_spec, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  have hu : ((g⁻¹ * Units.map (f : D →* A) ξ : Aˣ) : A) ∈ B := by
    refine ⟨(t⁻¹).val • ((g⁻¹).val * f ξ), ⟨_, ?_, e.symm_apply_apply _⟩, by simp [smul_smul]⟩
    rw [hξ, inv_scalar_mul_unitsLeftMulMatrix_mulVec] at hx
    simpa [e] using Set.pi_mono (fun _ _ ↦ adeleBox_subset_closedAdeleBox 1) hx
  refine ⟨ξ⁻¹, ?_⟩
  have hinv : (Units.map (f : D →* A) ξ⁻¹ * g)⁻¹ = g⁻¹ * Units.map (f : D →* A) ξ := by
    rw [_root_.mul_inv_rev, map_inv, inv_inv]
  rw [Set.mem_inv, hinv]
  refine ⟨hu, ?_⟩
  rw [mem_normOneUnits_iff.1 (mul_mem (inv_mem hg) (unitsMap_mem_normOneUnits hf ξ))]
  simp

/-- **Compactness of `Dˣ \ D(𝔸)¹`.** Let `D` be a division algebra over a number field `K` and let
`A` be its base change to the adeles. The quotient of the units of `A` of norm one by the units of
`D` is compact. -/
theorem compactSpace_orbitRelQuotient_normOneUnits (hf : IsBaseChange 𝔸[K] f.toLinearMap) :
    CompactSpace (MulAction.orbitRel.Quotient
      ((Units.map (f : D →* A)).range.subgroupOf (normOneUnits K A)) (normOneUnits K A)) := by
  obtain ⟨C, hC, h⟩ := exists_isCompact_forall_exists_unitsMap_mul_mem hf
  refine MulAction.compactSpace_orbitRelQuotient_of_isCompact
    ((isClosed_normOneUnits K A).isClosedEmbedding_subtypeVal.isCompact_preimage hC) fun g ↦ ?_
  obtain ⟨ξ, hξ⟩ := h g g.property
  exact ⟨⟨⟨_, unitsMap_mem_normOneUnits hf ξ⟩, ξ, rfl⟩, hξ⟩

/-- **Compactness modulo scalars.** Let `D` be a division algebra over a number field `K` and let
`A` be its base change to the adeles. The quotient `Dˣ 𝔸ˣ \ Aˣ` is compact. -/
theorem compactSpace_orbitRelQuotient_units (hf : IsBaseChange 𝔸[K] f.toLinearMap) :
    CompactSpace (MulAction.orbitRel.Quotient ((Units.map (f : D →* A)).range ⊔
      (Units.map (algebraMap 𝔸[K] A : 𝔸[K] →* A)).range : Subgroup Aˣ) Aˣ) := by
  obtain ⟨C, hC, h⟩ := exists_isCompact_forall_exists_unitsMap_mul_mem hf
  refine MulAction.compactSpace_orbitRelQuotient_of_isCompact hC fun g ↦ ?_
  obtain ⟨_, ⟨z, rfl⟩, g₁, hg₁, rfl⟩ := Subgroup.mem_sup_of_normal_right.1
    ((range_unitsMap_algebraMap_sup_normOneUnits K A).ge (Subgroup.mem_top g))
  obtain ⟨ξ, hξ⟩ := h g₁ hg₁
  exact ⟨⟨_, mul_mem (Subgroup.mem_sup_left ⟨ξ, rfl⟩)
    (Subgroup.mem_sup_right (inv_mem ⟨z, rfl⟩))⟩, by
      simpa [Subgroup.smul_def, mul_assoc] using hξ⟩

end TauCeti.GlobalNumberFields

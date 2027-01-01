/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Projective
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ArithmeticLattice.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SpecialLinear
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup.Connected

/-!
# `PSL(2, ℤ)` is an arithmetic lattice in `PSL(2, ℝ)`

The group `SL₂` over `ℚ` is semisimple, its group of real points `SL(2, ℝ)` is connected, and the
projection `SL(2, ℝ) → PSL(2, ℝ)` is surjective with finite kernel `{±1}`. The integral points
`SL(2, ℤ)` form an arithmetic subgroup of `SL₂(ℚ)` with image `PSL(2, ℤ)`. So `PSL(2, ℤ)`, and with
it every subgroup of `PSL(2, ℝ)` commensurable with it, is an arithmetic lattice in `PSL(2, ℝ)`.

## Main results

* `Matrix.ProjectiveSpecialLinearGroup.isArithmeticLattice_range_psl2zToPSL2R`: `PSL(2, ℤ)` is an
  arithmetic lattice in `PSL(2, ℝ)`.
* `Subgroup.Commensurable.isArithmeticLattice_of_range_psl2zToPSL2R`: so is every subgroup
  commensurable with it.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3, pp. 33–35.
-/

public section

open IsDedekindDomain MeasureTheory
open scoped MatrixGroups

namespace TauCeti

open IntegralModel (SIntegerModel)

/-- The coordinate Hopf algebra of `SL₂` over `ℚ`. -/
private noncomputable abbrev coordSL2 : CommHopfAlgCat.{0} ℚ :=
  SpecialLinear.coordinateHopfAlgebra ℚ 2

/-- The group `SL₂` over `ℚ` is semisimple. -/
private theorem semisimple_coordSL2 :
    semisimpleCommHopfAlgProperty ℚ (.of ℚ coordSL2) := by
  rw [← SpecialLinear.finiteTypeCoordinateHopfAlgebra_eq_of]
  exact SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra ℚ 2

/-- The real points of `SL₂`, as the topological group `SL(2, ℝ)`. -/
private noncomputable abbrev realPointsSL2 : WithConv (coordSL2 →ₐ[ℚ] ℝ) ≃ₜ* SL(2, ℝ) :=
  SpecialLinear.pointsContinuousMulEquiv ℚ ℝ 2

/-- The projection `SL(2, ℝ) → PSL(2, ℝ)` from the real points of `SL₂`. -/
private noncomputable def realPointsToPSL2 : WithConv (coordSL2 →ₐ[ℚ] ℝ) →ₜ* PSL(2, ℝ) :=
  (QuotientTopGroup.mk (Subgroup.center SL(2, ℝ))).comp
    (ContinuousMonoidHom.ofClass realPointsSL2)

/-- As a homomorphism of abstract groups, `realPointsToPSL2` is the isomorphism with `SL(2, ℝ)`
followed by the quotient homomorphism. This holds by unfolding `ContinuousMonoidHom.comp`,
`ContinuousMonoidHom.ofClass` and `QuotientTopGroup.mk`; the proofs below rewrite with it instead of
unfolding them. -/
private theorem realPointsToPSL2_toMonoidHom :
    realPointsToPSL2.toMonoidHom =
      (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp
        (realPointsSL2.toMulEquiv : _ →* SL(2, ℝ)) :=
  rfl

private theorem realPointsToPSL2_apply (g : WithConv (coordSL2 →ₐ[ℚ] ℝ)) :
    realPointsToPSL2 g = QuotientGroup.mk (realPointsSL2 g) :=
  DFunLike.congr_fun realPointsToPSL2_toMonoidHom g

private theorem surjective_realPointsToPSL2 : Function.Surjective realPointsToPSL2 := by
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨g, rfl⟩ := realPointsSL2.surjective x
  exact ⟨g, realPointsToPSL2_apply g⟩

private theorem isCompact_ker_realPointsToPSL2 :
    IsCompact (realPointsToPSL2.toMonoidHom.ker : Set (WithConv (coordSL2 →ₐ[ℚ] ℝ))) := by
  have h : realPointsToPSL2.toMonoidHom.ker =
      (Subgroup.center SL(2, ℝ)).map (realPointsSL2.toMulEquiv.symm : SL(2, ℝ) →* _) := by
    rw [realPointsToPSL2_toMonoidHom, MonoidHom.ker_comp_mulEquiv, QuotientGroup.ker_mk']
  rw [h, Subgroup.coe_map]
  exact Matrix.SpecialLinearGroup.isCompact_center.image realPointsSL2.symm.continuous

/-- The integral points `SL₂(ℤ)` of the standard model of `SL₂`, inside `SL₂(ℚ)`. -/
private noncomputable def globalPointsSL2 : Subgroup (WithConv (coordSL2 →ₐ[ℚ] ℚ)) :=
  (SIntegerModel.specialLinear ℚ 2 (∅ : Set (HeightOneSpectrum ℤ))).globalPoints ∅ subset_rfl

private theorem isSArithmetic_globalPointsSL2 :
    AdelicPoints.IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) globalPointsSL2 :=
  (SIntegerModel.specialLinear ℚ 2
    (∅ : Set (HeightOneSpectrum ℤ))).isSArithmetic_globalPoints subset_rfl

/-- The image of `SL₂(ℤ)` in `PSL(2, ℝ)` is `PSL(2, ℤ)`. -/
private theorem map_globalPointsSL2_realPointsToPSL2 :
    (globalPointsSL2.map (AdelicPoints.rationalToReal ℚ coordSL2)).map
      realPointsToPSL2.toMonoidHom = psl2zToPSL2R.range := by
  rw [realPointsToPSL2_toMonoidHom, ← Subgroup.map_map, globalPointsSL2,
    show realPointsSL2.toMulEquiv = _ from SpecialLinear.coe_pointsContinuousMulEquiv 2,
    AdelicPoints.map_map_rationalToReal_globalPoints_specialLinear_empty,
    RingHom.ext_int (RingHom.comp _ _), range_psl2zToPSL2R_eq_map_range]

end TauCeti

namespace Matrix.ProjectiveSpecialLinearGroup

open TauCeti

/-- **`PSL(2, ℤ)` is an arithmetic lattice in `PSL(2, ℝ)`.** -/
theorem isArithmeticLattice_range_psl2zToPSL2R :
    psl2zToPSL2R.range.IsArithmeticLattice (volume : Measure PSL(2, ℝ)) := by
  refine Subgroup.isArithmeticLattice_iff_commensurable_map_subtype.2
    ⟨isLattice_range_psl2zToPSL2R, .ofSurjective (.of ℚ coordSL2) semisimple_coordSL2
      realPointsToPSL2 surjective_realPointsToPSL2 isCompact_ker_realPointsToPSL2, globalPointsSL2,
      isSArithmetic_globalPointsSL2, ?_⟩
  rw [RationalSemisimplePresentation.map_subtype_image_ofSurjective,
    map_globalPointsSL2_realPointsToPSL2]

/-- Every subgroup of `PSL(2, ℝ)` commensurable with `PSL(2, ℤ)` is an arithmetic lattice. -/
theorem _root_.Subgroup.Commensurable.isArithmeticLattice_of_range_psl2zToPSL2R
    {Γ : Subgroup PSL(2, ℝ)} (h : Γ.Commensurable psl2zToPSL2R.range) :
    Γ.IsArithmeticLattice (volume : Measure PSL(2, ℝ)) :=
  isArithmeticLattice_range_psl2zToPSL2R.of_commensurable h.symm

end Matrix.ProjectiveSpecialLinearGroup

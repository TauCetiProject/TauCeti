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
  SpecialLinear.pointsContinuousMulEquiv 2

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

/-- The rational points of `SL₂`, as the group `SL(2, ℚ)`. -/
private noncomputable abbrev rationalPointsSL2 : WithConv (coordSL2 →ₐ[ℚ] ℚ) ≃* SL(2, ℚ) :=
  SpecialLinear.pointsMulEquiv ℚ 2

/-- The integral points `SL₂(ℤ)` of the standard model of `SL₂`, inside `SL₂(ℚ)`. -/
private noncomputable def globalPointsSL2 : Subgroup (WithConv (coordSL2 →ₐ[ℚ] ℚ)) :=
  (SIntegerModel.specialLinear ℚ 2 (∅ : Set (HeightOneSpectrum ℤ))).globalPoints ∅ subset_rfl

private theorem isSArithmetic_globalPointsSL2 :
    AdelicPoints.IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) globalPointsSL2 :=
  (SIntegerModel.specialLinear ℚ 2
    (∅ : Set (HeightOneSpectrum ℤ))).isSArithmetic_globalPoints subset_rfl

private theorem map_globalPointsSL2 :
    globalPointsSL2.map (rationalPointsSL2 : _ →* SL(2, ℚ)) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)).range := by
  rw [globalPointsSL2, ← algebraMap_int_eq]
  exact SIntegerModel.map_globalPoints_specialLinear_empty

/-- The image of `SL₂(ℤ)` in `PSL(2, ℝ)` is `PSL(2, ℤ)`. -/
private theorem map_globalPointsSL2_realPointsToPSL2 :
    (globalPointsSL2.map (AdelicPoints.rationalToReal ℚ coordSL2)).map
      realPointsToPSL2.toMonoidHom = psl2zToPSL2R.range := by
  -- On `SL₂(ℚ)` the map to `PSL(2, ℝ)` is the inclusion into `SL(2, ℝ)` followed by the projection.
  have happly (g : WithConv (coordSL2 →ₐ[ℚ] ℚ)) :
      realPointsToPSL2 (AdelicPoints.rationalToReal ℚ coordSL2 g) =
        QuotientGroup.mk
          (Matrix.SpecialLinearGroup.map (algebraMap ℚ ℝ) (rationalPointsSL2 g)) := by
    rw [realPointsToPSL2_apply, SpecialLinear.pointsContinuousMulEquiv_apply,
      AdelicPoints.pointsMulEquiv_rationalToReal]
  have hcomp : realPointsToPSL2.toMonoidHom.comp (AdelicPoints.rationalToReal ℚ coordSL2) =
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp
        (Matrix.SpecialLinearGroup.map (algebraMap ℚ ℝ))).comp
          (rationalPointsSL2 : _ →* SL(2, ℚ)) :=
    MonoidHom.ext fun g ↦ by simpa using happly g
  have hint (g : SL(2, ℤ)) : Matrix.SpecialLinearGroup.map (algebraMap ℚ ℝ)
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ) g) =
        Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g := by
    ext i j
    simp
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map,
    map_globalPointsSL2, ← MonoidHom.range_comp,
    ← range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
  congr 1
  ext g : 1
  simp [hint]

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

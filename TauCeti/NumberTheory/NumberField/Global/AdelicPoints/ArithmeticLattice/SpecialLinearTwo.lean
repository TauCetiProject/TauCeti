/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
public import TauCeti.MeasureTheory.Group.Lattice.SpecialLinearTwo.Projective
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ArithmeticLattice.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Topology
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SpecialLinear
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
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
* `Matrix.ProjectiveSpecialLinearGroup.isArithmeticLattice_of_commensurable_range_psl2zToPSL2R`:
  so is every subgroup commensurable with it.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §3, pp. 33–35.
-/

public section

open IsDedekindDomain MeasureTheory
open scoped MatrixGroups

namespace TauCeti

open IntegralModel (SIntegerModel)

/-- The coordinate Hopf algebra of `SL₂` over `ℚ`, as a finite type Hopf algebra. -/
private noncomputable def coordSL2 : FiniteTypeCommHopfAlgCat.{0, 0} ℚ :=
  ⟨SpecialLinear.coordinateHopfAlgebra ℚ 2,
    inferInstanceAs (Algebra.FiniteType ℚ (SpecialLinear.coordinateHopfAlgebra ℚ 2))⟩

private theorem semisimple_coordSL2 : semisimpleCommHopfAlgProperty ℚ coordSL2 := by
  have h : coordSL2 = SpecialLinear.finiteTypeCoordinateHopfAlgebra ℚ 2 :=
    CategoryTheory.ObjectProperty.FullSubcategory.ext
      (SpecialLinear.finiteTypeCoordinateHopfAlgebra_obj ℚ 2).symm
  exact h ▸ SpecialLinear.semisimpleCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra ℚ 2

/-- The real points of `SL₂`, as the topological group `SL(2, ℝ)`. -/
private noncomputable def realPointsSL2 : WithConv (coordSL2 →ₐ[ℚ] ℝ) ≃ₜ* SL(2, ℝ) :=
  SpecialLinear.pointsContinuousMulEquiv (k := ℚ) (R := ℝ) 2

private instance connectedSpace_realPointsSL2 : ConnectedSpace (WithConv (coordSL2 →ₐ[ℚ] ℝ)) :=
  realPointsSL2.symm.surjective.connectedSpace realPointsSL2.symm.continuous

/-- The projection `SL(2, ℝ) → PSL(2, ℝ)` from the real points of `SL₂`. -/
private noncomputable def realPointsToPSL2 : WithConv (coordSL2 →ₐ[ℚ] ℝ) →ₜ* PSL(2, ℝ) :=
  (⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩ : SL(2, ℝ) →ₜ* PSL(2, ℝ)).comp
    (ContinuousMonoidHom.ofClass realPointsSL2)

private theorem surjective_realPointsToPSL2 : Function.Surjective realPointsToPSL2 :=
  QuotientGroup.mk_surjective.comp realPointsSL2.surjective

private theorem isCompact_ker_realPointsToPSL2 :
    IsCompact (realPointsToPSL2.toMonoidHom.ker : Set (WithConv (coordSL2 →ₐ[ℚ] ℝ))) := by
  convert (Matrix.SpecialLinearGroup.isCompact_center (n := Fin 2) (R := ℝ)).image
    realPointsSL2.symm.continuous using 1
  ext x
  constructor
  · exact fun hx ↦ ⟨realPointsSL2 x, (QuotientGroup.eq_one_iff _).1 hx,
      realPointsSL2.symm_apply_apply x⟩
  · rintro ⟨g, hg, rfl⟩
    exact (QuotientGroup.eq_one_iff _).2 ((realPointsSL2.apply_symm_apply g).symm ▸ hg)

/-- The rational points of `SL₂`, as the group `SL(2, ℚ)`. -/
private noncomputable def rationalPointsSL2 : WithConv (coordSL2 →ₐ[ℚ] ℚ) ≃* SL(2, ℚ) :=
  SpecialLinear.pointsMulEquiv (A := ℚ) ℚ 2

/-- The integral points `SL₂(ℤ)` of the standard model of `SL₂`, inside `SL₂(ℚ)`. -/
private noncomputable def globalPointsSL2 : Subgroup (WithConv (coordSL2 →ₐ[ℚ] ℚ)) :=
  (SIntegerModel.specialLinear ℚ 2 (∅ : Set (HeightOneSpectrum ℤ))).globalPoints ∅ subset_rfl

private theorem isSArithmetic_globalPointsSL2 :
    AdelicPoints.IsSArithmetic (∅ : Set (HeightOneSpectrum ℤ)) globalPointsSL2 :=
  (SIntegerModel.specialLinear ℚ 2
    (∅ : Set (HeightOneSpectrum ℤ))).isSArithmetic_globalPoints subset_rfl

private theorem map_globalPointsSL2 :
    globalPointsSL2.map (rationalPointsSL2 : _ →* SL(2, ℚ)) =
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)).range :=
  SIntegerModel.map_globalPoints_specialLinear_empty ..

private theorem realPointsSL2_rationalToReal (g : WithConv (coordSL2 →ₐ[ℚ] ℚ)) :
    realPointsSL2 (AdelicPoints.rationalToReal ℚ coordSL2 g) =
      Matrix.SpecialLinearGroup.map (algebraMap ℚ ℝ) (rationalPointsSL2 g) :=
  (SpecialLinear.pointsContinuousMulEquiv_apply (k := ℚ) (R := ℝ) 2 _).trans
    (SpecialLinear.pointsMulEquiv_mapValue ℚ 2 (Algebra.ofId ℚ ℝ) g)

/-- The image of `SL₂(ℤ)` in `PSL(2, ℝ)` is `PSL(2, ℤ)`. -/
private theorem map_globalPointsSL2_realPointsToPSL2 :
    (globalPointsSL2.map (AdelicPoints.rationalToReal ℚ coordSL2)).map
      realPointsToPSL2.toMonoidHom = psl2zToPSL2R.range := by
  -- On `SL₂(ℚ)` the map to `PSL(2, ℝ)` is the inclusion into `SL(2, ℝ)` followed by the projection.
  have hcomp : realPointsToPSL2.toMonoidHom.comp (AdelicPoints.rationalToReal ℚ coordSL2) =
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp
        (Matrix.SpecialLinearGroup.map (algebraMap ℚ ℝ))).comp
          (rationalPointsSL2 : _ →* SL(2, ℚ)) :=
    MonoidHom.ext fun g ↦ congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
      (realPointsSL2_rationalToReal g)
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map,
    map_globalPointsSL2, ← MonoidHom.range_comp,
    ← range_sl2zToPSL2R_eq_range_psl2zToPSL2R]
  congr 1
  ext g : 1
  rw [sl2zToPSL2R_apply]
  refine congrArg (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) ?_
  ext i j
  simp

end TauCeti

namespace Matrix.ProjectiveSpecialLinearGroup

open TauCeti

/-- **`PSL(2, ℤ)` is an arithmetic lattice in `PSL(2, ℝ)`.** -/
theorem isArithmeticLattice_range_psl2zToPSL2R :
    psl2zToPSL2R.range.IsArithmeticLattice (volume : Measure PSL(2, ℝ)) := by
  refine Subgroup.isArithmeticLattice_iff_commensurable_map_subtype.2
    ⟨isLattice_range_psl2zToPSL2R, .ofSurjective coordSL2 semisimple_coordSL2 realPointsToPSL2
      surjective_realPointsToPSL2 isCompact_ker_realPointsToPSL2, globalPointsSL2,
      isSArithmetic_globalPointsSL2, ?_⟩
  rw [RationalSemisimpleCover.map_subtype_image_ofSurjective, map_globalPointsSL2_realPointsToPSL2]

/-- Every subgroup of `PSL(2, ℝ)` commensurable with `PSL(2, ℤ)` is an arithmetic lattice. -/
theorem isArithmeticLattice_of_commensurable_range_psl2zToPSL2R {Γ : Subgroup PSL(2, ℝ)}
    (h : Γ.Commensurable psl2zToPSL2R.range) :
    Γ.IsArithmeticLattice (volume : Measure PSL(2, ℝ)) :=
  isArithmeticLattice_range_psl2zToPSL2R.of_commensurable h.symm

end Matrix.ProjectiveSpecialLinearGroup

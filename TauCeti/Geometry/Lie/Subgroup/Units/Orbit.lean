/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units.Inclusion
public import TauCeti.Geometry.Lie.Tangent.LieEquiv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Sard.Meagre

/-!
# Tangent coordinates and orbits of linear groups

Inclusion gives tangent coordinates. The range formula for the inclusion and the Sard
category theorem give surjective evaluation for a nonmeagre orbit.
-/

public section

noncomputable section

open scoped Pointwise Manifold ContDiff
open Manifold MulAction NormedSpace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace Subgroup

section Tangent

variable {R E : Type*} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (G : Subgroup Rˣ) [ChartedSpace H G] [LieGroup I ∞ G]

local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
local instance : CompleteSpace R := FiniteDimensional.completeSpace ℝ R

/-- The tangent Lie algebra at the identity of a linear Lie group in algebra coordinates. -/
def groupLieAlgebraEquivLinearLieSubalgebra :
    GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ G.linearLieSubalgebra :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := I) (G := G) BoundarylessManifold.isInteriorPoint).symm.trans
      (G.linearLieEquiv I)

@[simp]
theorem coe_groupLieAlgebraEquivLinearLieSubalgebra_apply (v : GroupLieAlgebra I G) :
    (G.groupLieAlgebraEquivLinearLieSubalgebra I v : R) =
      G.lieInclusion I (tangentToLeftInvariantDerivation v) := by
  rw [groupLieAlgebraEquivLinearLieSubalgebra, LieEquiv.trans_apply, coe_linearLieEquiv_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_symm_apply]

/-- In algebra coordinates the exponential line in the subgroup has initial velocity `X`. -/
theorem hasDerivAt_coe_lieExp_smul_linearLieEquiv_symm (X : G.linearLieSubalgebra) :
    HasDerivAt (fun t : ℝ ↦
      (((lieExp (t • (G.linearLieEquiv I).symm X) : G) : Rˣ) : R)) (X : R) 0 := by
  simp only [coe_lieExp, map_smul, lieInclusion_linearLieEquiv_symm]
  simpa only [expUnitHom_apply, expUnit_coe] using hasDerivAt_expUnitHom_val_zero (X : R)

end Tangent

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Subgroup (V →L[ℝ] V)ˣ}

/-- At `g` the tangent image of the orbit map is the translate by `g` of the evaluation
of the Lie algebra. -/
theorem _root_.TauCeti.Lie.EmbeddedLieSubgroupData.range_mvfderiv_orbitMap_units
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, V →L[ℝ] V) G E)
    (x : V) (g : G) :
    let _ := d.chartedSpace
    (mvfderiv 𝓘(ℝ, E) (fun k : G ↦ ((k : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) x) g).range =
      (G.linearLieSubalgebra.toSubmodule.map (ContinuousLinearMap.apply ℝ V x).toLinearMap).map
        ((g : (V →L[ℝ] V)ˣ) : V →L[ℝ] V).toLinearMap := by
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let φ : G → V →L[ℝ] V := fun k ↦ ((k : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)
  let ev := ContinuousLinearMap.apply ℝ V x
  have hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) φ g :=
    (d.contMDiff_unitsVal_subtypeVal.mdifferentiable (by simp)).mdifferentiableAt
  have hcomp : mvfderiv 𝓘(ℝ, E) (fun k : G ↦ φ k x) g = ev.comp (mvfderiv 𝓘(ℝ, E) φ g) :=
    ContinuousLinearMap.ext fun w ↦ ev.mvfderiv_comp_apply hφ w
  -- The target expands the inclusion inside a lambda, so the chain rule rewrite needs φ.
  change (mvfderiv 𝓘(ℝ, E) (fun k : G ↦ φ k x) g).range = _
  rw [hcomp, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    d.range_mvfderiv_unitsVal_subtypeVal g, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1

/-- A nonmeagre orbit of a closed linear group has surjective infinitesimal evaluation. -/
theorem surjective_domRestrict_apply_of_not_isMeagre_orbit
    (hG : IsClosed (G : Set (V →L[ℝ] V)ˣ)) {x : V}
    (hx : ¬ IsMeagre (orbit G x)) :
    Function.Surjective
      ((ContinuousLinearMap.apply ℝ V x).toLinearMap.domRestrict
        G.linearLieSubalgebra.toSubmodule) := by
  let d := TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, V →L[ℝ] V)) hG
  let E := (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, V →L[ℝ] V)) G).toSubmodule
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let f : G → V := fun g ↦ ((g : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) x
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f :=
    ((ContinuousLinearMap.apply ℝ V x).contMDiff (n := ∞)).comp d.contMDiff_unitsVal_subtypeVal
  rw [← LinearMap.range_eq_top, LinearMap.range_domRestrict]
  by_contra hne
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
  rw [finrank_top] at hlt
  have : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  have : SecondCountableTopology (V →L[ℝ] V)ˣ :=
    Units.isOpenEmbedding_val.isInducing.secondCountableTopology
  apply hx
  refine hf.isMeagre_range_of_finrank_mfderiv_lt le_rfl fun g ↦ ?_
  have hr : Module.finrank ℝ (mvfderiv 𝓘(ℝ, E) f g).range =
      Module.finrank ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f g).range := by
    rw [mvfderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
    exact (fromTangentSpace (f g)).toLinearEquiv.finrank_map_eq _
  rw [← hr, d.range_mvfderiv_orbitMap_units x g]
  exact ((ContinuousLinearEquiv.unitsEquiv ℝ V g.val).toLinearEquiv.finrank_map_eq _).trans_lt hlt

end Subgroup

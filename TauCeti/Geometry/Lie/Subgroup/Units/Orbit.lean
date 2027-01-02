/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Manifold.Sard.Meagre
import TauCeti.Topology.Algebra.Module.Equiv.AutomorphismGroup

/-!
# Orbit maps of linear groups

The differential of an orbit map has constant rank. The range formula for the inclusion
and the Sard category theorem give surjective evaluation for a nonmeagre orbit of a closed
linear group.
-/

public section

noncomputable section

open scoped Pointwise Manifold ContDiff
open Manifold MulAction NormedSpace TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Subgroup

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
  -- Express the orbit as evaluation after inclusion so the chain rule matches the target.
  change (mvfderiv 𝓘(ℝ, E) (ev ∘ φ) g).range = _
  rw [ev.mvfderiv_comp hφ, ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    d.range_mvfderiv_unitsVal_subtypeVal g, ← Submodule.map_comp, ← Submodule.map_comp]
  apply congrArg (fun f : (V →L[ℝ] V) →ₗ[ℝ] V ↦ G.linearLieSubalgebra.toSubmodule.map f)
  ext X
  simp only [ev, LinearMap.comp_apply, LinearMap.mulLeft_apply, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- A nonmeagre orbit of a closed linear group has surjective infinitesimal evaluation. -/
theorem surjective_eval_linearLieSubalgebra_of_not_isMeagre_orbit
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
  have hlt := Submodule.finrank_lt hne
  have : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  have : SecondCountableTopology (V →L[ℝ] V)ˣ :=
    Units.isOpenEmbedding_val.isInducing.secondCountableTopology
  have horbit : orbit G x = Set.range f := by
    ext y
    simp only [mem_orbit_iff, Set.mem_range, Subgroup.smul_def, Units.smul_def,
      ContinuousLinearMap.smul_def, f]
  rw [horbit] at hx
  refine hx (hf.isMeagre_range_of_finrank_mfderiv_lt le_rfl fun g ↦ ?_)
  have hr : Module.finrank ℝ (mvfderiv 𝓘(ℝ, E) f g).range =
      Module.finrank ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f g).range := by
    rw [TauCeti.range_mvfderiv]
    exact (fromTangentSpace (f g)).toLinearEquiv.finrank_map_eq _
  have hg : ((g : (V →L[ℝ] V)ˣ) : V →L[ℝ] V).toLinearMap =
      (ContinuousLinearEquiv.unitsEquiv ℝ V g.val).toLinearEquiv.toLinearMap := by
    apply LinearMap.coe_injective
    rw [ContinuousLinearMap.coe_coe, LinearEquiv.coe_toLinearMap,
      ContinuousLinearEquiv.coe_toLinearEquiv_unitsEquiv]
  rwa [← hr, d.range_mvfderiv_orbitMap_units x g, hg, LinearEquiv.finrank_map_eq]

end Subgroup

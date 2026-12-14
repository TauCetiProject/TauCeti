/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.LambdaUniversalCover.FiniteCovers
/-!
# Inverse constructions and compactifications for finite lambda covers

This file proves that the two based finite-cover constructions are inverse, computes their
compactified cusp ramification, and records the corresponding ordinary subgroup-cover results.
-/
public noncomputable section
open Complex Filter MulAction OnePoint Set Subgroup Topology UpperHalfPlane
open TauCeti.RiemannSurface
open scoped ContDiff Manifold MatrixGroups
namespace TauCeti.ModularForm

/-! ### Scaled and compactified lambda covers -/

/-- The integral coordinate `x = λ / 16` is the identical quotient covering after rescaling the
punctured target. -/
theorem isQuotientCoveringMap_scaledModularLambdaToPuncturedPlane :
    IsQuotientCoveringMap scaledModularLambdaToPuncturedPlane GammaTwoEffective := by
  have hfun : scaledModularLambdaToPuncturedPlane =
      lambdaPuncturedPlaneHomeomorphScaled ∘ modularLambdaToPuncturedPlane := by
    funext τ
    exact (lambdaPuncturedPlaneHomeomorphScaled_apply τ).symm
  rw [hfun]
  exact isQuotientCoveringMap_modularLambdaToPuncturedPlane.homeomorph_comp
    lambdaPuncturedPlaneHomeomorphScaled

/-- Hence `x = λ / 16` universally covers `ℂ ∖ {0, 1/16}` with the same effective deck group. -/
theorem scaledModularLambda_universalCovering :
    IsCoveringMap scaledModularLambdaToPuncturedPlane ∧ SimplyConnectedSpace ℍ :=
  ⟨isQuotientCoveringMap_scaledModularLambdaToPuncturedPlane.isCoveringMap, inferInstance⟩

/-- The compactified integral coordinate, with infinity fixed by the rescaling. -/
def scaledLambdaSphere : GammaTwoEffective.CompactifiedQuotient → OnePoint ℂ :=
  OnePoint.map (fun z : ℂ ↦ z / 16) ∘ modularLambdaSphere

@[simp]
theorem scaledLambdaSphere_ofQuotient
    (p : orbitRel.Quotient GammaTwoEffective ℍ) :
    scaledLambdaSphere (_root_.Subgroup.CompactifiedQuotient.ofQuotient p) =
      ((scaledModularLambdaOnGammaTwoQuotient p : ScaledLambdaPuncturedPlane) : ℂ) := by
  induction p using Quotient.inductionOn with
  | h τ => simp [scaledLambdaSphere, scaledModularLambdaToPuncturedPlane_coe]

@[simp]
theorem scaledLambdaSphere_ofCuspInfty :
    scaledLambdaSphere
      (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspInfty) =
        ((0 : ℂ) : OnePoint ℂ) := by
  simp [scaledLambdaSphere]

@[simp]
theorem scaledLambdaSphere_ofCuspZero :
    scaledLambdaSphere
      (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspZero) =
        (((1 / 16 : ℂ)) : OnePoint ℂ) := by
  simp [scaledLambdaSphere]

@[simp]
theorem scaledLambdaSphere_ofCuspOne :
    scaledLambdaSphere
      (_root_.Subgroup.CompactifiedQuotient.ofCusp gammaTwoCuspOne) =
        (∞ : OnePoint ℂ) := by
  simp [scaledLambdaSphere]

/-! ### Concrete finite compactifications -/

/-- The effective principal level-four subgroup used by the concrete finite-cover consumer. -/
abbrev GammaFourEffective : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma 4).map sl2zToPSL2R

theorem gammaFourEffective_le_gammaTwoEffective :
    GammaFourEffective ≤ GammaTwoEffective :=
  Subgroup.map_mono (CongruenceSubgroup.Gamma_le_Gamma_of_dvd (by norm_num))

instance : GammaFourEffective.IsFiniteRelIndex GammaTwoEffective := by
  have h := Subgroup.isFiniteRelIndex_of_le_right GammaFourEffective
    (CongruenceSubgroup.Gamma 2).map_sl2zToPSL2R_le_range_psl2zToPSL2R
  simpa only [inf_eq_left.mpr gammaFourEffective_le_gammaTwoEffective] using h

/-- The degree of the compactified cover attached to `Δ ≤ Γ(2)/{±I}` is its exact subgroup
index. -/
theorem degree_gammaTwoCompactifiedCover {Δ : Subgroup PSL(2, ℝ)}
    (h : Δ ≤ GammaTwoEffective) [Δ.IsFiniteRelIndex GammaTwoEffective] :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset
      (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2)) h
    degree (_root_.Subgroup.compactifiedQuotientMap h) =
      (Δ.subgroupOf GammaTwoEffective).index :=
  _root_.Subgroup.degree_compactifiedQuotientMap h

/-- The index-one compactified cover has degree one. -/
theorem degree_gammaTwoCompactifiedCover_refl :
    degree (_root_.Subgroup.compactifiedQuotientMap
      (le_refl GammaTwoEffective)) = 1 := by
  simp

/-- The deck normalizer quotient of the index-one cover is trivial. -/
theorem gammaTwoFiniteCoverDeckGroup_refl_subsingleton :
    Subsingleton (gammaTwoFiniteCoverDeckGroup (le_refl GammaTwoEffective)) := by
  let H := GammaTwoEffective.subgroupOf GammaTwoEffective
  change Subsingleton H.normalizerQuotient
  have hH : H = ⊤ := by
    ext g
    simp [H]
  rw [hH]
  constructor
  intro a b
  induction a using QuotientGroup.induction_on with
  | _ a =>
      induction b using QuotientGroup.induction_on with
      | _ b =>
          apply QuotientGroup.eq_iff_div_mem.mpr
          simp

/-- At every compactified cusp, ramification is the relative index of the primitive effective
cusp stabilizers, equivalently the ratio of their normalized cusp widths. -/
theorem localMultiplicity_gammaTwoCompactifiedCover_ofCusp
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoEffective)
    (c : Δ.cuspPoints) :
    letI : DiscreteTopology Δ := DiscreteTopology.of_subset
      (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2)) h
    localMultiplicity
        (_root_.Subgroup.compactifiedQuotientMap h)
        (_root_.Subgroup.CompactifiedQuotient.ofCusp (Δ.cuspOrbitMk c)) =
      (Δ.subgroupOf GammaTwoEffective).relIndex
        (MulAction.stabilizer GammaTwoEffective (c : OnePoint ℝ)) :=
  _root_.Subgroup.CompactifiedQuotient.localMultiplicity_compactifiedQuotientMap_ofCusp_cuspOrbitMk
    h c

/-- The principal level-four compactification has the actual finite degree prescribed by its
index in the effective level-two group. -/
theorem degree_gammaFourCompactifiedCover :
    letI : DiscreteTopology GammaFourEffective :=
      DiscreteTopology.of_subset
        (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2))
        gammaFourEffective_le_gammaTwoEffective
    degree (_root_.Subgroup.compactifiedQuotientMap
      gammaFourEffective_le_gammaTwoEffective) =
        (GammaFourEffective.subgroupOf GammaTwoEffective).index :=
  degree_gammaTwoCompactifiedCover gammaFourEffective_le_gammaTwoEffective

/-! ### The two based constructions are inverse -/

/-- The orbit of `i` in an effective-subgroup quotient is its distinguished point over `λ(i)`. -/
def gammaTwoEffectiveSubgroupCoverBasePoint (H : Subgroup GammaTwoEffective) :
    gammaTwoEffectiveSubgroupCoverMap H ⁻¹' {lambdaPuncturedBasePoint} :=
  ⟨Quotient.mk (orbitRel H ℍ) lambdaUpperHalfPlaneBasePoint, by
    simpa using gammaTwoEffectiveSubgroupCoverMap_mk H lambdaUpperHalfPlaneBasePoint⟩

/-- The effective-subgroup orbit projection, as a continuous map. -/
def gammaTwoEffectiveSubgroupOrbitContinuousMap (H : Subgroup GammaTwoEffective) :
    C(ℍ, orbitRel.Quotient H ℍ) :=
  ⟨Quotient.mk (orbitRel H ℍ), continuous_quotient_mk'⟩

/-- The distinguished lift through a standard effective-subgroup cover is its orbit projection. -/
theorem modularLambdaLift_gammaTwoEffectiveSubgroupCover_eq_quotientMk
    (H : Subgroup GammaTwoEffective) :
    modularLambdaLift (isCoveringMap_gammaTwoEffectiveSubgroupCoverMap H)
        (gammaTwoEffectiveSubgroupCoverBasePoint H) =
      gammaTwoEffectiveSubgroupOrbitContinuousMap H := by
  apply (existsUnique_modularLambdaLift
    (isCoveringMap_gammaTwoEffectiveSubgroupCoverMap H)
    (gammaTwoEffectiveSubgroupCoverBasePoint H)).unique
  · exact ⟨modularLambdaLift_I _ _, modularLambdaLift_comp _ _⟩
  · exact ⟨rfl, gammaTwoEffectiveSubgroupCoverMap_comp_quotientMk H⟩

/-- Recovering the geometric stabilizer from the standard quotient cover returns the original
effective subgroup on the nose. -/
theorem modularLambdaLiftStabilizer_gammaTwoEffectiveSubgroupCover
    (H : Subgroup GammaTwoEffective) :
    modularLambdaLiftStabilizer (isCoveringMap_gammaTwoEffectiveSubgroupCoverMap H)
        (gammaTwoEffectiveSubgroupCoverBasePoint H) = H := by
  ext g
  rw [mem_modularLambdaLiftStabilizer_iff_I]
  constructor
  · intro hgi
    rw [modularLambdaLift_gammaTwoEffectiveSubgroupCover_eq_quotientMk H] at hgi
    change (Quotient.mk (orbitRel H ℍ) (g • lambdaUpperHalfPlaneBasePoint)) =
      Quotient.mk (orbitRel H ℍ) lambdaUpperHalfPlaneBasePoint at hgi
    exact (MulAction.orbitRelQuotient_smul_eq_base_iff H g
      lambdaUpperHalfPlaneBasePoint).mp hgi
  · intro hg
    rw [modularLambdaLift_gammaTwoEffectiveSubgroupCover_eq_quotientMk H]
    exact (MulAction.orbitRelQuotient_smul_eq_base_iff H g
      lambdaUpperHalfPlaneBasePoint).mpr hg

/-- The canonical compactification of an effective-subgroup cover is the native holomorphic map
of compactified Fuchsian quotients, not merely a continuous extension of the open cover. -/
theorem mdifferentiable_effectiveSubgroupCompactifiedCover
    (H : Subgroup GammaTwoEffective) :
    letI : DiscreteTopology (H.map GammaTwoEffective.subtype) :=
      DiscreteTopology.of_subset
        (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2))
        (effectiveSubgroupPSLImage_le H)
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (_root_.Subgroup.compactifiedQuotientMap
        (effectiveSubgroupPSLImage_le H)) := by
  letI : DiscreteTopology (H.map GammaTwoEffective.subtype) :=
    DiscreteTopology.of_subset
      (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2))
      (effectiveSubgroupPSLImage_le H)
  exact _root_.Subgroup.CompactifiedQuotient.mdifferentiable_compactifiedQuotientMap
    (effectiveSubgroupPSLImage_le H)

/-- The compactified cover attached to an effective subgroup has degree equal to its index. -/
theorem degree_effectiveSubgroupCompactifiedCover (H : Subgroup GammaTwoEffective)
    [(H.map GammaTwoEffective.subtype).IsFiniteRelIndex GammaTwoEffective] :
    letI : DiscreteTopology (H.map GammaTwoEffective.subtype) :=
      DiscreteTopology.of_subset
        (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2))
        (effectiveSubgroupPSLImage_le H)
    degree (_root_.Subgroup.compactifiedQuotientMap
      (effectiveSubgroupPSLImage_le H)) = H.index := by
  simpa [effectiveSubgroupPSLImage_subgroupOf] using
    degree_gammaTwoCompactifiedCover (effectiveSubgroupPSLImage_le H)

/-- At a cusp of the recovered effective-subgroup cover, compactification ramification is the
relative index of the primitive effective cusp stabilizers, hence the native cusp-width ratio. -/
theorem localMultiplicity_effectiveSubgroupCompactifiedCover_ofCusp
    (H : Subgroup GammaTwoEffective)
    (c : (H.map GammaTwoEffective.subtype).cuspPoints) :
    letI : DiscreteTopology (H.map GammaTwoEffective.subtype) :=
      DiscreteTopology.of_subset
        (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2))
        (effectiveSubgroupPSLImage_le H)
    localMultiplicity
        (_root_.Subgroup.compactifiedQuotientMap
          (effectiveSubgroupPSLImage_le H))
        (_root_.Subgroup.CompactifiedQuotient.ofCusp
          ((H.map GammaTwoEffective.subtype).cuspOrbitMk c)) =
      H.relIndex (MulAction.stabilizer GammaTwoEffective (c : OnePoint ℝ)) := by
  simpa [effectiveSubgroupPSLImage_subgroupOf] using
    localMultiplicity_gammaTwoCompactifiedCover_ofCusp
      (effectiveSubgroupPSLImage_le H) c

/-- The concrete principal-level-four consumer: at the cusp over `∞`, the map
`X(4) → X(2)` has ramification index `4 / 2 = 2`, computed from the native normalized cusp
widths rather than from a manually selected fibre. -/
@[simp]
theorem localMultiplicity_gammaFourCompactifiedCover_ofCuspInfty :
    letI : DiscreteTopology GammaFourEffective :=
      DiscreteTopology.of_subset
        (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2))
        gammaFourEffective_le_gammaTwoEffective
    localMultiplicity
        (_root_.Subgroup.compactifiedQuotientMap
          gammaFourEffective_le_gammaTwoEffective)
        (_root_.Subgroup.CompactifiedQuotient.ofCusp
          (TauCeti.cuspDatumInftyGamma 4).cuspOrbit) = 2 := by
  letI : DiscreteTopology GammaFourEffective :=
    DiscreteTopology.of_subset
      (Subgroup.discreteTopology_map_sl2zToPSL2R (CongruenceSubgroup.Gamma 2))
      gammaFourEffective_le_gammaTwoEffective
  have hσ : (TauCeti.cuspDatumInftyGamma 4).scaling =
      (TauCeti.cuspDatumInftyGamma 2).scaling := by
    rw [TauCeti.cuspDatumInftyGamma_scaling, TauCeti.cuspDatumInftyGamma_scaling]
  have hw := TauCeti.Subgroup.CuspDatum.width_eq_widthIndex_mul
    gammaFourEffective_le_gammaTwoEffective (TauCeti.cuspDatumInftyGamma 4)
      (TauCeti.cuspDatumInftyGamma 2) hσ
  rw [Subgroup.CompactifiedQuotient.localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex
        gammaFourEffective_le_gammaTwoEffective (TauCeti.cuspDatumInftyGamma 4)
          (TauCeti.cuspDatumInftyGamma 2) hσ]
  rw [TauCeti.cuspDatumInftyGamma_width, TauCeti.cuspDatumInftyGamma_width] at hw
  have hw' : TauCeti.Subgroup.CuspDatum.widthIndex gammaFourEffective_le_gammaTwoEffective
      (TauCeti.cuspDatumInftyGamma 4) (TauCeti.cuspDatumInftyGamma 2) hσ * 2 = 4 := by
    exact_mod_cast hw.symm
  omega

/-- The orbit projection, bundled as a continuous map. -/
def gammaTwoSubgroupOrbitContinuousMap (Δ : Subgroup PSL(2, ℝ)) :
    C(ℍ, orbitRel.Quotient Δ ℍ) :=
  ⟨Quotient.mk (orbitRel Δ ℍ), continuous_quotient_mk'⟩

/-- The orbit of `i` is the distinguished point over `λ(i)` in the subgroup cover. -/
def gammaTwoSubgroupCoverBasePoint { Δ : Subgroup PSL(2, ℝ)}
    (h : Δ ≤ GammaTwoEffective) :
    gammaTwoSubgroupCoverMap h ⁻¹' {lambdaPuncturedBasePoint} :=
  ⟨Quotient.mk (orbitRel Δ ℍ) lambdaUpperHalfPlaneBasePoint, by
    simpa using congrFun (gammaTwoSubgroupCoverMap_comp_quotientMk h)
      lambdaUpperHalfPlaneBasePoint⟩

/-- Lifting native lambda through the subgroup cover recovers the original orbit projection. -/
theorem modularLambdaLift_gammaTwoSubgroupCover_eq_quotientMk
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoEffective) :
    modularLambdaLift (isCoveringMap_gammaTwoSubgroupCoverMap h)
        (gammaTwoSubgroupCoverBasePoint h) =
      gammaTwoSubgroupOrbitContinuousMap Δ := by
  apply (existsUnique_modularLambdaLift
    (isCoveringMap_gammaTwoSubgroupCoverMap h)
    (gammaTwoSubgroupCoverBasePoint h)).unique
  · exact ⟨modularLambdaLift_I _ _, modularLambdaLift_comp _ _⟩
  · constructor
    · rfl
    · exact gammaTwoSubgroupCoverMap_comp_quotientMk h

/-- The reverse construction applied to a subgroup quotient recovers that subgroup exactly. -/
theorem modularLambdaLiftStabilizer_gammaTwoSubgroupCover
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoEffective) :
    modularLambdaLiftStabilizer (isCoveringMap_gammaTwoSubgroupCoverMap h)
        (gammaTwoSubgroupCoverBasePoint h) =
      Δ.subgroupOf GammaTwoEffective := by
  ext g
  rw [mem_modularLambdaLiftStabilizer_iff_I]
  constructor
  · intro hgi
    rw [modularLambdaLift_gammaTwoSubgroupCover_eq_quotientMk h] at hgi
    change (Quotient.mk (orbitRel Δ ℍ) ((g : PSL(2, ℝ)) • lambdaUpperHalfPlaneBasePoint)) =
      Quotient.mk (orbitRel Δ ℍ) lambdaUpperHalfPlaneBasePoint at hgi
    obtain ⟨δ, hδ⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hgi)
    have hδg : (⟨δ, h δ.property⟩ : GammaTwoEffective) = g :=
      IsCancelSMul.right_cancel _ _ lambdaUpperHalfPlaneBasePoint hδ
    exact hδg ▸ δ.property
  · intro hg
    rw [modularLambdaLift_gammaTwoSubgroupCover_eq_quotientMk h]
    apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr ⟨⟨g, hg⟩, rfl⟩

/-- The subgroup cover is onto: lift a target point to the upper half-plane and then take its
`Δ`-orbit. -/
theorem gammaTwoSubgroupCoverMap_surjective
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoEffective) :
    Function.Surjective (gammaTwoSubgroupCoverMap h) := by
  intro z
  obtain ⟨τ, hτ⟩ := modularLambdaToPuncturedPlane_surjective z
  refine ⟨Quotient.mk (orbitRel Δ ℍ) τ, ?_⟩
  have hc := congrFun (gammaTwoSubgroupCoverMap_comp_quotientMk h) τ
  exact hc.trans hτ

/-- Composing the ordinary orbit map with the lambda homeomorphism merely relabels its fibres. -/
def gammaTwoSubgroupCoverFiberEquiv
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoEffective) (z : LambdaPuncturedPlane) :
    gammaTwoSubgroupCoverMap h ⁻¹' {z} ≃
      {q : orbitRel.Quotient Δ ℍ //
        Setoid.map_of_le
          (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ) h) q =
            modularLambdaQuotientHomeomorph.symm z} where
  toFun q := ⟨q, by
    have hq : gammaTwoSubgroupCoverMap h q = z := Set.mem_singleton_iff.mp q.property
    apply modularLambdaQuotientHomeomorph.injective
    rw [gammaTwoSubgroupCoverMap_apply] at hq
    exact hq.trans (modularLambdaQuotientHomeomorph.apply_symm_apply z).symm⟩
  invFun q := ⟨q, by
    have hq := q.property
    change gammaTwoSubgroupCoverMap h q = z
    rw [gammaTwoSubgroupCoverMap_apply, hq, Homeomorph.apply_symm_apply]⟩
  left_inv q := Subtype.ext rfl
  right_inv q := Subtype.ext rfl

/-- A finite-index effective subgroup gives a genuine finite-sheeted cover of the lambda line. -/
theorem isFiniteCover_gammaTwoSubgroupCoverMap
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoEffective)
    [Δ.IsFiniteRelIndex GammaTwoEffective] :
    IsFiniteCover (gammaTwoSubgroupCoverMap h) where
  isCoveringMap := isCoveringMap_gammaTwoSubgroupCoverMap h
  surjective := gammaTwoSubgroupCoverMap_surjective h
  finite_fiber z := by
    have hfinite := TauCeti.finite_fiber_orbitRel_map_of_isFiniteRelIndex
      (X := ℍ) h (modularLambdaQuotientHomeomorph.symm z)
    exact @Finite.of_equiv _ _ hfinite (gammaTwoSubgroupCoverFiberEquiv h z).symm

/-! ### Public endpoint consequences -/

/-- Every lambda fibre is a torsor for the effective deck group. -/
theorem existsUnique_gammaTwoEffective_smul_eq_of_modularLambda_eq {τ υ : ℍ}
    (h : modularLambda τ = modularLambda υ) :
    ∃! g : GammaTwoEffective, g • τ = υ := by
  obtain ⟨g, hg⟩ := modularLambda_eq_iff_gammaTwoEffective_orbit.mp h
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  exact IsCancelSMul.right_cancel g' g τ (hg'.trans hg.symm)

/-- The zero of `1 - λ` at the cusp `0` is simple. -/
theorem analyticOrderAt_cuspExtension_one_sub_modularLambda_div_sixteen_at_zero :
    analyticOrderAt
        (TauCeti.Subgroup.CuspDatum.cuspExtension gammaTwoCuspDatumZero
          (fun τ : ℍ ↦ (1 - modularLambda τ) / 16)) 0 = 1 := by
  rw [cuspExtension_one_sub_modularLambda_div_sixteen_at_zero]
  exact analyticOrderAt_cuspFunction_scaledModularLambda

/-- The distinguished point `i` maps to the midpoint of the two omitted values. -/
theorem modularLambdaToPuncturedPlane_I :
    (modularLambdaToPuncturedPlane ⟨I, by simp⟩ : ℂ) = 1 / 2 :=
  (modularLambdaToPuncturedPlane_coe _).trans modularLambda_I

end TauCeti.ModularForm

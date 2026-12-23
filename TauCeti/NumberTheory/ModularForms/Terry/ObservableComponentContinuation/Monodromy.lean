/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Analysis.Complex.Fuchsian.CoarseQuotient
public import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.NumberTheory.ModularForms.Terry.ObservableComponentContinuation.Germs
public import TauCeti.Topology.Covering.AssociatedBundle

/-!
# Deck transformations and monodromy for quotient coverings

This file fixes the convention relating an endpoint of a lifted loop to the monodromy element.
For a left action by `G`, concatenation of loops corresponds to multiplication in `Gᵐᵒᵖ`.
-/

@[expose] public section

open Function Topology unitInterval
open MulAction UpperHalfPlane
open scoped MatrixGroups Manifold

namespace TauCeti.ObservableComponentContinuation

/-- The effective level-two modular group `Γ(2) / {±I}`, realized inside `PSL(2, ℝ)`. -/
abbrev GammaTwoPSL : Subgroup PSL(2, ℝ) :=
  (CongruenceSubgroup.Gamma 2).map sl2zToPSL2R

/-- The intrinsic open modular curve `Y₂ = (Γ(2) / {±I}) ∖ ℍ`. -/
abbrev YTwo := orbitRel.Quotient GammaTwoPSL ℍ

private theorem conjugate_S_not_mem_Gamma_two (γ : SL(2, ℤ)) :
    γ * ModularGroup.S * γ⁻¹ ∉ CongruenceSubgroup.Gamma 2 := by
  intro h
  have hS : ModularGroup.S ∈ CongruenceSubgroup.Gamma 2 := by
    simpa [mul_assoc] using (CongruenceSubgroup.Gamma_normal 2).conj_mem _ h γ⁻¹
  rw [CongruenceSubgroup.Gamma_mem] at hS
  revert hS
  decide

private theorem conjugate_T_inv_mul_S_not_mem_Gamma_two (γ : SL(2, ℤ)) :
    γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹ ∉ CongruenceSubgroup.Gamma 2 := by
  intro h
  have hTS : ModularGroup.T⁻¹ * ModularGroup.S ∈ CongruenceSubgroup.Gamma 2 := by
    simpa [mul_assoc] using (CongruenceSubgroup.Gamma_normal 2).conj_mem _ h γ⁻¹
  rw [CongruenceSubgroup.Gamma_mem] at hTS
  revert hTS
  decide

/-- The effective `Γ(2)` action on the upper half-plane is free. -/
theorem gammaTwoPSL_stabilizer_eq_bot (z : ℍ) :
    stabilizer GammaTwoPSL z = ⊥ := by
  rw [← Subgroup.card_eq_one]
  by_contra hcard
  rcases (CongruenceSubgroup.Gamma 2).exists_smul_eq_of_card_stabilizer_ne_one hcard with
    ⟨γ, rfl, htwo⟩ | ⟨γ, rfl, hthree⟩
  · rw [(CongruenceSubgroup.Gamma 2).card_stabilizer_map_smul_I,
      ite_eq_right (conjugate_S_not_mem_Gamma_two γ)] at htwo
    omega
  · rw [(CongruenceSubgroup.Gamma 2).card_stabilizer_map_smul_ρ,
      ite_eq_right (conjugate_T_inv_mul_S_not_mem_Gamma_two γ)] at hthree
    omega

noncomputable instance gammaTwoPSLIsCancelSMul : IsCancelSMul GammaTwoPSL ℍ := by
  rw [isCancelSMul_iff_stabilizer_eq_bot]
  exact gammaTwoPSL_stabilizer_eq_bot

/-- The orbit projection `ℍ → Y₂` is the covering associated with the free effective
`Γ(2)`-action. -/
theorem yTwoIsQuotientCoveringMap :
    IsQuotientCoveringMap (Quotient.mk (orbitRel GammaTwoPSL ℍ)) GammaTwoPSL :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The intrinsic covering projection `ℍ → Y₂` is holomorphic. -/
theorem yTwoProjection_mdifferentiable :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Quotient.mk (orbitRel GammaTwoPSL ℍ)) :=
  Subgroup.mdifferentiable_quotientMk GammaTwoPSL

/-! ### Actual local component germs on the quotient -/

/-- The scalar branch in the quotient neighbourhood selected by the lift `τ₀`.  Outside the
domain of that local inverse its value is irrelevant. Under neighborhood holomorphy
upstairs, its germ at the orbit of `τ₀` is the actual local holomorphic component germ. -/
noncomputable def yTwoLocalComponent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : ℍ) (ell : Module.Dual ℂ V) (F : ℍ → V) : YTwo → ℂ :=
  fun y ↦ ell (F (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt τ₀ y))

/-- Pulling the quotient-chart branch selected by `τ₀` back to `ℍ` recovers the original
scalar component near `τ₀`. -/
theorem yTwoLocalComponent_comp_projection_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : ℍ) (ell : Module.Dual ℂ V) (F : ℍ → V) :
    yTwoLocalComponent τ₀ ell F ∘ Quotient.mk (orbitRel GammaTwoPSL ℍ) =ᶠ[𝓝 τ₀]
      fun τ ↦ ell (F τ) := by
  have hinv := yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt_comp_eventuallyEq
    (e := τ₀) (z := τ₀) (Continuous.continuousAt continuous_id)
    yTwoIsQuotientCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
    (Filter.EventuallyEq.rfl :
      (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ∘ id =ᶠ[𝓝 τ₀]
        Quotient.mk (orbitRel GammaTwoPSL ℍ))
  filter_upwards [hinv] with τ hτ
  simp only [Function.comp_apply, id_eq] at hτ ⊢
  rw [yTwoLocalComponent, hτ]

/-- The fixed chart selected by `τ₀` recovers the scalar component near every point of its
upstairs domain, rather than selecting a new chart at that point. -/
theorem yTwoLocalComponent_comp_projection_eventuallyEq_of_mem_target
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : ℍ) (ell : Module.Dual ℂ V) (F : ℍ → V) {τ : ℍ}
    (hτ : τ ∈ (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt τ₀).target) :
    yTwoLocalComponent τ₀ ell F ∘ Quotient.mk (orbitRel GammaTwoPSL ℍ) =ᶠ[𝓝 τ]
      fun z ↦ ell (F z) := by
  have hinv := yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt_comp_eventuallyEq
    (e := τ₀) (z := τ) (Continuous.continuousAt continuous_id) hτ
    (Filter.EventuallyEq.rfl :
      (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ∘ id =ᶠ[𝓝 τ]
        Quotient.mk (orbitRel GammaTwoPSL ℍ))
  filter_upwards [hinv] with z hz
  simp only [Function.comp_apply, id_eq] at hz ⊢
  rw [yTwoLocalComponent, hz]

/-- Neighborhood holomorphy upstairs descends to neighborhood holomorphy of the one fixed
quotient-chart representative selected by `τ₀`. -/
theorem yTwoLocalComponent_mdifferentiableAt_eventually
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : ℍ) (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : ∀ᶠ τ in 𝓝 τ₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ ell (F z)) τ) :
    ∀ᶠ y in 𝓝 (Quotient.mk (orbitRel GammaTwoPSL ℍ) τ₀),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (yTwoLocalComponent τ₀ ell F) y := by
  let e := yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt τ₀
  have hy : Quotient.mk (orbitRel GammaTwoPSL ℍ) τ₀ ∈ e.source :=
    yTwoIsQuotientCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hnear : ∀ᶠ y in 𝓝 (Quotient.mk (orbitRel GammaTwoPSL ℍ) τ₀),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ ell (F z)) (e y) := by
    apply (e.continuousAt hy).eventually
    simpa only [e, yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt_apply_self]
      using hF
  filter_upwards [e.open_source.mem_nhds hy, hnear] with y hy hFy
  have hproj := yTwoIsQuotientCoveringMap.isLocalHomeomorph.apply_localInverseAt_of_mem hy
  rw [← hproj]
  apply Subgroup.mdifferentiableAt_of_comp_quotientMk (gammaTwoPSL_stabilizer_eq_bot (e y))
  exact hFy.congr_of_eventuallyEq
    (yTwoLocalComponent_comp_projection_eventuallyEq_of_mem_target τ₀ ell F (e.map_source hy))

/-- Pointwise differentiability of the selected quotient branch at its base orbit. For a
holomorphic germ on a neighborhood, use `yTwoLocalComponent_mdifferentiableAt_eventually`. -/
theorem yTwoLocalComponent_mdifferentiableAt
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : ℍ) (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ ell (F τ)) τ₀) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (yTwoLocalComponent τ₀ ell F)
      (Quotient.mk (orbitRel GammaTwoPSL ℍ) τ₀) := by
  apply Subgroup.mdifferentiableAt_of_comp_quotientMk (gammaTwoPSL_stabilizer_eq_bot τ₀)
  exact hF.congr_of_eventuallyEq
    (yTwoLocalComponent_comp_projection_eventuallyEq τ₀ ell F)

/-- The scalar quotient germ is independent of the local quotient chart.  Any continuous local
section through the chosen lift that is a right inverse to the quotient projection gives the
same germ as the native `localInverseAt` chart. -/
theorem yTwoLocalComponent_eq_of_localSection
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : ℍ} {y : YTwo}
    (s : YTwo → ℍ) (hs : ContinuousAt s y) (hsy : s y = τ)
    (hsection : Quotient.mk (orbitRel GammaTwoPSL ℍ) ∘ s =ᶠ[𝓝 y] id)
    (ell : Module.Dual ℂ V) (F : ℍ → V) :
    (fun z ↦ ell (F (s z))) =ᶠ[𝓝 y] yTwoLocalComponent τ ell F := by
  have hy : Quotient.mk (orbitRel GammaTwoPSL ℍ) τ = y := by
    simpa only [Function.comp_apply, id_eq, hsy] using hsection.eq_of_nhds
  let e := yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt τ
  have hySource : y ∈ e.source := by
    rw [← hy]
    exact yTwoIsQuotientCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hsTarget : ∀ᶠ z in 𝓝 y, s z ∈ e.target := by
    apply hs.eventually
    rw [hsy]
    exact e.open_target.mem_nhds
      yTwoIsQuotientCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
  filter_upwards [hsTarget, e.open_source.mem_nhds hySource, hsection]
      with z hsz hzSource hzSection
  simp only [Function.comp_apply, id_eq] at hzSection
  apply congrArg (fun w ↦ ell (F w))
  apply yTwoIsQuotientCoveringMap.isLocalHomeomorph.injOn_localInverseAt_target
  · exact hsz
  · exact e.map_source hzSource
  · exact hzSection.trans
      (yTwoIsQuotientCoveringMap.isLocalHomeomorph.apply_localInverseAt_of_mem hzSource).symm

/-! ### Analytic continuation along paths -/

/-- The endpoint lift selected by analytic continuation along a homotopy class of paths in
`Y₂`.  This uses the native monodromy of the actual quotient covering, so it is intrinsically
homotopy invariant. -/
noncomputable def yTwoPathEndpointLift {x y : YTwo}
    (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x}) :
    (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {y} :=
  yTwoIsQuotientCoveringMap.isCoveringMap.monodromy γ τ

/-- The actual scalar germ obtained by analytically continuing the component selected at `τ`
along `γ`.  Its quotient chart is the chart selected by the endpoint of the uniquely lifted
path, rather than an independently postulated transport. -/
noncomputable def yTwoAnalyticContinuation {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V) : YTwo → ℂ :=
  yTwoLocalComponent (yTwoPathEndpointLift γ τ) ell F

/-- The endpoint representative is differentiable at its center. Its neighborhood holomorphy
is recorded by `yTwoAnalyticContinuation_mdifferentiableAt_eventually`. -/
theorem yTwoAnalyticContinuation_mdifferentiableAt
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ ell (F z))
      (yTwoPathEndpointLift γ τ : ℍ)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (yTwoAnalyticContinuation γ τ ell F) y := by
  let e : ℍ := yTwoPathEndpointLift γ τ
  have hend : Quotient.mk (orbitRel GammaTwoPSL ℍ) e = y := by
    have h := (yTwoPathEndpointLift γ τ).property
    change Quotient.mk (orbitRel GammaTwoPSL ℍ) (yTwoPathEndpointLift γ τ : ℍ) = y at h
    simpa only [e] using h
  have he := yTwoLocalComponent_mdifferentiableAt e ell F hF
  have hey : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (yTwoLocalComponent e ell F) y := by
    simpa only [hend] using he
  simpa only [yTwoAnalyticContinuation, e] using hey

/-- The fixed endpoint representative of analytic continuation is holomorphic on a
neighborhood of the endpoint; the representative does not vary with the nearby base point. -/
theorem yTwoAnalyticContinuation_mdifferentiableAt_eventually
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : ∀ᶠ z in 𝓝 (yTwoPathEndpointLift γ τ : ℍ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ ell (F w)) z) :
    ∀ᶠ z in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (yTwoAnalyticContinuation γ τ ell F) z := by
  have hend : Quotient.mk (orbitRel GammaTwoPSL ℍ) (yTwoPathEndpointLift γ τ : ℍ) = y :=
    (yTwoPathEndpointLift γ τ).property
  simpa only [yTwoAnalyticContinuation, hend] using
    yTwoLocalComponent_mdifferentiableAt_eventually (yTwoPathEndpointLift γ τ) ell F
      hF

/-- The continuation assigned to a representative path. -/
noncomputable def yTwoAnalyticContinuationAlongPath
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V) : YTwo → ℂ :=
  yTwoAnalyticContinuation (.mk γ) τ ell F

/-- Homotopic paths relative to their endpoints give exactly the same continued germ. -/
theorem yTwoAnalyticContinuationAlongPath_eq_of_homotopicRel
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} {γ δ : Path x y} (h : γ.Homotopic δ)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V) :
    yTwoAnalyticContinuationAlongPath γ τ ell F =
      yTwoAnalyticContinuationAlongPath δ τ ell F := by
  unfold yTwoAnalyticContinuationAlongPath
  exact congrArg (fun η ↦ yTwoAnalyticContinuation η τ ell F) (Quotient.sound h)

/-- The native lift of a representative path, starting at the chosen point of the fibre.  This
is the path whose endpoint is used in `yTwoAnalyticContinuationAlongPath`; exposing it makes the
local analytic continuation data along the whole path available, rather than retaining only its
endpoint. -/
noncomputable def yTwoLiftedPathAlongPath {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x}) : C(I, ℍ) :=
  yTwoIsQuotientCoveringMap.isCoveringMap.liftPath γ.toContinuousMap τ (by
    simpa using τ.property.symm)

/-- The native lifted path projects to the original path at every parameter. -/
theorem yTwoLiftedPathAlongPath_lifts {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x}) :
    Quotient.mk (orbitRel GammaTwoPSL ℍ) ∘ yTwoLiftedPathAlongPath γ τ = γ := by
  exact yTwoIsQuotientCoveringMap.isCoveringMap.liftPath_lifts
    γ.toContinuousMap (τ : ℍ) (by simpa using τ.property.symm)

/-- The native lift starts at the selected point of the initial fibre. -/
@[simp]
theorem yTwoLiftedPathAlongPath_zero {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x}) :
    yTwoLiftedPathAlongPath γ τ 0 = τ := by
  exact yTwoIsQuotientCoveringMap.isCoveringMap.liftPath_zero
    γ.toContinuousMap (τ : ℍ) (by simpa using τ.property.symm)

/-- The endpoint of the native lift is definitionally the endpoint used by monodromy. -/
@[simp]
theorem yTwoLiftedPathAlongPath_one {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x}) :
    yTwoLiftedPathAlongPath γ τ 1 = yTwoPathEndpointLift (.mk γ) τ := rfl

/-- The path-indexed family of actual scalar quotient germs obtained from the native lifted
path.  At parameter `t`, its quotient chart is centred at the actual lift of `γ t`. -/
noncomputable def yTwoPathLocalGerm
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V) (t : I) : YTwo → ℂ :=
  yTwoLocalComponent (yTwoLiftedPathAlongPath γ τ t) ell F

/-- Each path-indexed representative is differentiable at its center. Its neighborhood
holomorphy is recorded by `yTwoPathLocalGerm_mdifferentiableAt_eventually`. -/
theorem yTwoPathLocalGerm_mdifferentiableAt
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (t : I)
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ ell (F z))
      (yTwoLiftedPathAlongPath γ τ t)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (yTwoPathLocalGerm γ τ ell F t) (γ t) := by
  have hpoint : Quotient.mk (orbitRel GammaTwoPSL ℍ)
      (yTwoLiftedPathAlongPath γ τ t) = γ t := by
    exact congrFun (yTwoLiftedPathAlongPath_lifts γ τ) t
  simpa only [yTwoPathLocalGerm, hpoint] using
    yTwoLocalComponent_mdifferentiableAt
      (yTwoLiftedPathAlongPath γ τ t) ell F hF

/-- For each fixed path parameter, its fixed quotient-chart representative is holomorphic
on a neighborhood of the corresponding base-path point. -/
theorem yTwoPathLocalGerm_mdifferentiableAt_eventually
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (t : I)
    (hF : ∀ᶠ z in 𝓝 (yTwoLiftedPathAlongPath γ τ t),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ ell (F w)) z) :
    ∀ᶠ z in 𝓝 (γ t), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (yTwoPathLocalGerm γ τ ell F t) z := by
  have hpoint : Quotient.mk (orbitRel GammaTwoPSL ℍ)
      (yTwoLiftedPathAlongPath γ τ t) = γ t :=
    congrFun (yTwoLiftedPathAlongPath_lifts γ τ) t
  simpa only [yTwoPathLocalGerm, hpoint] using
    yTwoLocalComponent_mdifferentiableAt_eventually (yTwoLiftedPathAlongPath γ τ t) ell F
      hF

/-- Any local section through the native lifted path represents its path-indexed germ.  Hence
the construction is compatible on every overlap of quotient charts met along the path. -/
theorem yTwoPathLocalGerm_eq_of_localSection
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x}) (t : I)
    (s : YTwo → ℍ) (hs : ContinuousAt s (γ t))
    (hst : s (γ t) = yTwoLiftedPathAlongPath γ τ t)
    (hsection : Quotient.mk (orbitRel GammaTwoPSL ℍ) ∘ s =ᶠ[𝓝 (γ t)] id)
    (ell : Module.Dual ℂ V) (F : ℍ → V) :
    (fun z ↦ ell (F (s z))) =ᶠ[𝓝 (γ t)] yTwoPathLocalGerm γ τ ell F t := by
  apply yTwoLocalComponent_eq_of_localSection
      (τ := yTwoLiftedPathAlongPath γ τ t) (y := γ t)
      (s := s) (ell := ell) (F := F)
  · exact hs
  · exact hst
  · exact hsection

/-- Two quotient charts through the native lifted path give the same scalar germ on their
overlap.  This is the explicit local-overlap compatibility needed to glue the germs along the
whole path. -/
theorem yTwoPathLocalGerm_sections_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x}) (t : I)
    (s₁ s₂ : YTwo → ℍ) (hs₁ : ContinuousAt s₁ (γ t))
    (hs₂ : ContinuousAt s₂ (γ t))
    (hs₁t : s₁ (γ t) = yTwoLiftedPathAlongPath γ τ t)
    (hs₂t : s₂ (γ t) = yTwoLiftedPathAlongPath γ τ t)
    (hsection₁ : Quotient.mk (orbitRel GammaTwoPSL ℍ) ∘ s₁ =ᶠ[𝓝 (γ t)] id)
    (hsection₂ : Quotient.mk (orbitRel GammaTwoPSL ℍ) ∘ s₂ =ᶠ[𝓝 (γ t)] id)
    (ell : Module.Dual ℂ V) (F : ℍ → V) :
    (fun z ↦ ell (F (s₁ z))) =ᶠ[𝓝 (γ t)] fun z ↦ ell (F (s₂ z)) :=
  (yTwoPathLocalGerm_eq_of_localSection γ τ t s₁ hs₁ hs₁t hsection₁ ell F).trans
    (yTwoPathLocalGerm_eq_of_localSection γ τ t s₂ hs₂ hs₂t hsection₂ ell F).symm

/-- At every parameter, one fixed native quotient chart represents the lifted path on a whole
parameter neighbourhood.  Thus the family above is genuine analytic continuation by locally
compatible branches, rather than an unrelated collection of pointwise germs. -/
theorem yTwoPathLocalInverse_comp_eventuallyEq_lift
    {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x}) (t : I) :
    (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt
        (yTwoLiftedPathAlongPath γ τ t)) ∘ γ =ᶠ[𝓝 t]
      yTwoLiftedPathAlongPath γ τ := by
  have hinv :=
    yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt_comp_eventuallyEq
      (e := yTwoLiftedPathAlongPath γ τ t)
      (z := yTwoLiftedPathAlongPath γ τ t) (φ := id)
      continuousAt_id
      yTwoIsQuotientCoveringMap.isLocalHomeomorph.self_mem_localInverseAt_target
      (Filter.EventuallyEq.rfl :
        Quotient.mk (orbitRel GammaTwoPSL ℍ) ∘ id =ᶠ[
          𝓝 (yTwoLiftedPathAlongPath γ τ t)]
            Quotient.mk (orbitRel GammaTwoPSL ℍ))
  have hpath := hinv.comp_tendsto
    (yTwoLiftedPathAlongPath γ τ).continuous.continuousAt
  filter_upwards [hpath] with u hu
  simp only [Function.comp_apply, id_eq] at hu ⊢
  rw [← congrFun (yTwoLiftedPathAlongPath_lifts γ τ) u]
  exact hu

/-- The terminal member of the overlap-compatible lifted-path germ family is the continuation
assigned to the original representative path. -/
theorem yTwoPathLocalGerm_one
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : YTwo} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V) :
    yTwoPathLocalGerm γ τ ell F 1 =
      yTwoAnalyticContinuationAlongPath γ τ ell F := by
  simp only [yTwoPathLocalGerm, yTwoAnalyticContinuationAlongPath,
    yTwoAnalyticContinuation, yTwoLiftedPathAlongPath_one]

/-- Changing the chosen lift by `g` changes the actual quotient-chart component germ by the
contragredient action of `g⁻¹`.  This is the explicit lift-independence transport for scalar
analytic germs. -/
theorem yTwoLocalComponent_change_lift_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ GammaTwoPSL V) (F : ℍ → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (τ₀ : ℍ) (ell : Module.Dual ℂ V) (g : GammaTwoPSL) :
    yTwoLocalComponent (g • τ₀) ell F =ᶠ[𝓝 (Quotient.mk (orbitRel GammaTwoPSL ℍ) τ₀)]
      yTwoLocalComponent τ₀ (rho.dual g⁻¹ ell) F := by
  let p : ℍ → YTwo := Quotient.mk (orbitRel GammaTwoPSL ℍ)
  have hτ : p τ₀ ∈
      (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt τ₀).source :=
    yTwoIsQuotientCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hgτ : p τ₀ ∈
      (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt (g • τ₀)).source := by
    have := yTwoIsQuotientCoveringMap.isLocalHomeomorph.apply_self_mem_localInverseAt_source
      (x := g • τ₀)
    rwa [yTwoIsQuotientCoveringMap.map_smul] at this
  filter_upwards [
    (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt τ₀).open_source.mem_nhds hτ,
    (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt (g • τ₀)).open_source.mem_nhds hgτ,
    yTwoIsQuotientCoveringMap.eventually_deckChange_eq ⟨hτ, hgτ⟩]
      with y hy hy' hdeck
  have hlift := yTwoIsQuotientCoveringMap.deckChange_smul_localInverseAt ⟨hy, hy'⟩
  rw [yTwoIsQuotientCoveringMap.deckChange_self_smul] at hdeck
  rw [hdeck] at hlift
  change ell (F (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt (g • τ₀) y)) =
    (rho.dual g⁻¹ ell) (F (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt τ₀ y))
  rw [← hlift, hF]
  change ell (rho g _) = ell (rho (g⁻¹)⁻¹ _)
  rw [inv_inv]

/-- Changing the initial lift commutes with continuation along every path.  The native covering
monodromy changes the endpoint lift by the same deck element, and the resulting quotient-chart
germ is conjugated by the explicit contragredient transport. -/
theorem yTwoAnalyticContinuation_change_lift_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ GammaTwoPSL V) (F : ℍ → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {x y : YTwo} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (g : GammaTwoPSL) :
    yTwoAnalyticContinuation γ
        (yTwoIsQuotientCoveringMap.toPermFiber x g τ) ell F =ᶠ[𝓝 y]
      yTwoAnalyticContinuation γ τ (rho.dual g⁻¹ ell) F := by
  have hend :
      (yTwoPathEndpointLift γ
          (yTwoIsQuotientCoveringMap.toPermFiber x g τ) : ℍ) =
        g • (yTwoPathEndpointLift γ τ : ℍ) := by
    exact congrArg Subtype.val
      (yTwoIsQuotientCoveringMap.monodromy_toPermFiber (e := τ) (g := g) (γ := γ))
  unfold yTwoAnalyticContinuation
  rw [hend]
  let e : ℍ := yTwoPathEndpointLift γ τ
  change yTwoLocalComponent (g • e) ell F =ᶠ[𝓝 y]
    yTwoLocalComponent e (rho.dual g⁻¹ ell) F
  have hbase : Quotient.mk (orbitRel GammaTwoPSL ℍ) e = y := by
    have h := (yTwoPathEndpointLift γ τ).property
    change Quotient.mk (orbitRel GammaTwoPSL ℍ) (yTwoPathEndpointLift γ τ : ℍ) = y at h
    simpa only [e] using h
  simpa only [hbase] using
    yTwoLocalComponent_change_lift_eventuallyEq rho F hF e ell g

/-- The continuation local system of an actual observable component.  Its standard model fibre
has exactly the finrank of `C_ell / (C_ell ∩ N_F)`, rather than the ambient rank. -/
noncomputable def yTwoObservableLocalSystem
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ GammaTwoPSL V) (ell : Module.Dual ℂ V)
    (F : ℍ → V)
    [FiniteDimensional ℂ ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) :
    VectorBundleCore ℂ YTwo
      (Fin (Module.finrank ℂ
        ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)) → ℂ) ℍ :=
  yTwoIsQuotientCoveringMap.associatedCore
    (continuousObservableQuotientRepresentation rho ell F hF).toHomUnits


section AssociatedLocalSystems

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- The rank-`dim V` local system on `Y₂` associated with the ambient representation.  Its
carrier is independent of any observable component; in particular it is not identified with the
possibly smaller detected branch local system below. -/
noncomputable def yTwoAmbientLocalSystem (rho : Representation ℂ GammaTwoPSL V) :
    VectorBundleCore ℂ YTwo V ℍ :=
  yTwoIsQuotientCoveringMap.associatedCore
    (finiteDimensionalContinuousRepresentation rho).toHomUnits

/-- The transition of the ambient local system is the original representation evaluated on the
deck change between the two quotient charts. -/
@[simp]
theorem yTwoAmbientLocalSystem_coordChange_apply
    (rho : Representation ℂ GammaTwoPSL V) (e e' : ℍ) (x : YTwo) (v : V) :
    (yTwoAmbientLocalSystem rho).coordChange e e' x v =
      rho (yTwoIsQuotientCoveringMap.deckChange e e' x) v := by
  rw [yTwoAmbientLocalSystem,
    yTwoIsQuotientCoveringMap.associatedCore_coordChange,
    finiteDimensionalContinuousRepresentation_toHomUnits_apply]

section Product

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- The ambient local system of a product representation has coordinatewise transition maps.
This is an ambient direct-sum statement only; it does not assert additivity of detected branch
ranks for an observable of the product. -/
theorem yTwoAmbientLocalSystem_prod_coordChange_apply
    (rho : Representation ℂ GammaTwoPSL V) (sigma : Representation ℂ GammaTwoPSL W)
    (e e' : ℍ) (x : YTwo) (v : V) (w : W) :
    (yTwoAmbientLocalSystem (rho.prod sigma)).coordChange e e' x (v, w) =
      ((yTwoAmbientLocalSystem rho).coordChange e e' x v,
        (yTwoAmbientLocalSystem sigma).coordChange e e' x w) := by
  simp only [yTwoAmbientLocalSystem_coordChange_apply]
  rfl

end Product

end AssociatedLocalSystems

/-- The transition of the observable continuation local system is precisely its detected-rank
quotient representation evaluated on the same deck change. -/
@[simp]
theorem yTwoObservableLocalSystem_coordChange_apply
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ GammaTwoPSL V) (ell : Module.Dual ℂ V)
    (F : ℍ → V)
    [FiniteDimensional ℂ ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (e e' : ℍ) (x : YTwo)
    (v : Fin (Module.finrank ℂ
      ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)) → ℂ) :
    (yTwoObservableLocalSystem rho ell F hF).coordChange e e' x v =
      observableQuotientCoordinateRepresentation rho ell F hF
        (yTwoIsQuotientCoveringMap.deckChange e e' x) v := by
  rw [yTwoObservableLocalSystem,
    yTwoIsQuotientCoveringMap.associatedCore_coordChange,
    continuousObservableQuotientRepresentation,
    finiteDimensionalContinuousRepresentation_toHomUnits_apply]

/-- At an ordinary point of the upper half-plane, the standard fibre used by the observable
local system is linearly equivalent to the space of actual analytic continuation germs.  Thus
the bundle fibre is not merely an abstract quotient of the cyclic dual: it has exactly the
germs detected by the observable component. -/
noncomputable def yTwoObservableFiberEquivContinuationGerms
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ GammaTwoPSL V) (ell : Module.Dual ℂ V)
    (F : ℍ → V)
    [FiniteDimensional ℂ ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (τ₀ : ℍ)
    (hFhol : ∀ a : (cyclicDual rho ell).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    (Fin (Module.finrank ℂ
      ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)) → ℂ) ≃ₗ[ℂ]
      upperHalfPlaneContinuationGermSpace rho ell τ₀ F :=
  upperHalfPlaneObservableFiberEquivContinuationGerms rho ell F τ₀ hFhol

/-- Under the intrinsic quotient-to-germs equivalence, observable monodromy sends a quotient
class to the concrete scalar germ indexed by the dual orbit.  This is the analytic transport
law, not an identification inferred only from equality of dimensions. -/
theorem upperHalfPlaneObservableMonodromy_apply_mk
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ GammaTwoPSL V) (ell : Module.Dual ℂ V)
    (F : ℍ → V) (hF : ∀ g z, F (g • z) = rho g (F z))
    (τ₀ : ℍ) (hFhol : ∀ a : (cyclicDual rho ell).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ))
    (g : GammaTwoPSL) (a : (cyclicDual rho ell).toSubmodule) :
    upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms rho ell τ₀ F hFhol
        (observableQuotientRepresentation rho ell F hF g ⟦a⟧) =
      ⟨upperHalfPlaneCyclicGermMap rho ell τ₀ F
          ((cyclicDual rho ell).toRepresentation g a),
        ⟨(cyclicDual rho ell).toRepresentation g a, rfl⟩⟩ := by
  rw [observableQuotientRepresentation_apply_mk,
    upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms_apply_mk]

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [Group G] [MulAction G E] {p : E → X}

/-- The deck element detected by a loop, with the opposite-group convention forced by a left
action on the covering space. -/
noncomputable def deckElement (hp : IsQuotientCoveringMap p G) {x : X}
    (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) : G :=
  (hp.fundamentalGroupToMulOpposite e γ).unop

/-- Every deck transformation is detected by a loop when the covering space is path-connected.
The target of Mathlib's native map is the opposite group, so the equality is stated after
`unop`, in the convention used by `deckElement`. -/
theorem exists_deckElement_eq (hp : IsQuotientCoveringMap p G) [PathConnectedSpace E]
    {x : X} (e : p ⁻¹' {x}) (g : G) :
    ∃ γ : FundamentalGroup X x, deckElement hp e γ = g := by
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective e (MulOpposite.op g)
  exact ⟨γ, congrArg MulOpposite.unop hγ⟩

/-- On the intrinsic upper-half-plane covering of `Y₂`, every effective `Γ(2)` deck element is
the endpoint element of an actual based loop. -/
theorem exists_yTwo_deckElement_eq {y : YTwo}
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {y}) (g : GammaTwoPSL) :
    ∃ γ : FundamentalGroup YTwo y, deckElement yTwoIsQuotientCoveringMap τ γ = g :=
  exists_deckElement_eq yTwoIsQuotientCoveringMap τ g

/-- Every transition of the actual observable continuation local system is realized by the
continuation action of one based loop on the entire fibre. The loop detects the inverse
deck change; its inverse deck element acts on observable coordinates, consistently with
`yTwoAnalyticContinuation_loop_eventuallyEq`. -/
theorem exists_yTwoObservableLocalSystem_coordChange_eq_loopAction
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ GammaTwoPSL V) (ell : Module.Dual ℂ V)
    (F : ℍ → V)
    [FiniteDimensional ℂ ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (e e' : ℍ) (x : YTwo)
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {x}) :
    ∃ γ : FundamentalGroup YTwo x,
      ∀ v : Fin (Module.finrank ℂ
        ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)) → ℂ,
      (yTwoObservableLocalSystem rho ell F hF).coordChange e e' x v =
        observableQuotientCoordinateRepresentation rho ell F hF
          (deckElement yTwoIsQuotientCoveringMap τ γ)⁻¹ v := by
  obtain ⟨γ, hγ⟩ := exists_yTwo_deckElement_eq τ
    (yTwoIsQuotientCoveringMap.deckChange e e' x)⁻¹
  refine ⟨γ, fun v ↦ ?_⟩
  rw [yTwoObservableLocalSystem_coordChange_apply, hγ, inv_inv]

@[simp]
theorem deckElement_one (hp : IsQuotientCoveringMap p G) {x : X}
    (e : p ⁻¹' {x}) : deckElement hp e 1 = 1 := by
  simp [deckElement]

/-- For the left deck action, loop multiplication is read in the opposite order in `G`. -/
theorem deckElement_mul (hp : IsQuotientCoveringMap p G) {x : X}
    (e : p ⁻¹' {x}) (γ δ : FundamentalGroup X x) :
    deckElement hp e (γ * δ) = deckElement hp e δ * deckElement hp e γ := by
  simp [deckElement]

/-- Replacing the chosen lift by `g • e` conjugates every detected deck element by `g`.
This is the explicit transport identifying the two based monodromy representations. -/
theorem deckElement_change_lift (hp : IsQuotientCoveringMap p G) {x : X}
    (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) (g : G) :
    deckElement hp (hp.toPermFiber x g e) γ = g * deckElement hp e γ * g⁻¹ := by
  simpa [deckElement] using congrArg MulOpposite.unop
    (hp.fundamentalGroupToMulOpposite_toPermFiber (e := e) (γ := γ) (g := g))

/-- The endpoint of monodromy at the chosen lift is obtained by the detected deck element. -/
theorem deckElement_smul (hp : IsQuotientCoveringMap p G) {x : X}
    (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) :
    deckElement hp e γ • (e : E) = hp.isCoveringMap.monodromy γ.asHom e := by
  exact hp.unop_fundamentalGroupToMulOpposite_smul

/-- Analytic continuation of the actual scalar quotient germ around a loop is the germ indexed
by the contragredient action of the inverse detected deck element.  This fixes both the
left-action convention upstairs and the opposite multiplication convention on loops. -/
theorem yTwoAnalyticContinuation_loop_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ GammaTwoPSL V) (F : ℍ → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {y : YTwo}
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {y})
    (ell : Module.Dual ℂ V) (γ : FundamentalGroup YTwo y) :
    yTwoAnalyticContinuation γ.asHom τ ell F =ᶠ[𝓝 y]
      yTwoLocalComponent τ (rho.dual
        (deckElement yTwoIsQuotientCoveringMap τ γ)⁻¹ ell) F := by
  have hend : (yTwoPathEndpointLift γ.asHom τ : ℍ) =
      deckElement yTwoIsQuotientCoveringMap τ γ • (τ : ℍ) := by
    exact (deckElement_smul yTwoIsQuotientCoveringMap τ γ).symm
  unfold yTwoAnalyticContinuation
  rw [hend]
  let e : ℍ := τ
  change yTwoLocalComponent (deckElement yTwoIsQuotientCoveringMap τ γ • e) ell F =ᶠ[𝓝 y]
    yTwoLocalComponent e
      (rho.dual (deckElement yTwoIsQuotientCoveringMap τ γ)⁻¹ ell) F
  have hbase : Quotient.mk (orbitRel GammaTwoPSL ℍ) e = y := by
    have h := τ.property
    change Quotient.mk (orbitRel GammaTwoPSL ℍ) (τ : ℍ) = y at h
    simpa only [e] using h
  simpa only [hbase] using yTwoLocalComponent_change_lift_eventuallyEq rho F hF
    e ell (deckElement yTwoIsQuotientCoveringMap τ γ)

/-- Pulling the analytically continued loop germ back through the original quotient chart gives
exactly the upstairs scalar germ indexed by the corresponding dual-orbit element.  Thus the
cyclic-dual action genuinely intertwines the analytic continuation transport. -/
theorem yTwoAnalyticContinuation_loop_comp_projection_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ GammaTwoPSL V) (F : ℍ → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {y : YTwo}
    (τ : (Quotient.mk (orbitRel GammaTwoPSL ℍ)) ⁻¹' {y})
    (ell : Module.Dual ℂ V) (γ : FundamentalGroup YTwo y) :
    yTwoAnalyticContinuation γ.asHom τ ell F ∘
        Quotient.mk (orbitRel GammaTwoPSL ℍ) =ᶠ[𝓝 (τ : ℍ)]
      fun z ↦ (rho.dual
        (deckElement yTwoIsQuotientCoveringMap τ γ)⁻¹ ell) (F z) := by
  have hp : Filter.Tendsto (Quotient.mk (orbitRel GammaTwoPSL ℍ))
      (𝓝 (τ : ℍ)) (𝓝 y) := by
    let e : ℍ := τ
    have hbase : Quotient.mk (orbitRel GammaTwoPSL ℍ) e = y := by
      have h := τ.property
      change Quotient.mk (orbitRel GammaTwoPSL ℍ) (τ : ℍ) = y at h
      simpa only [e] using h
    change Filter.Tendsto (Quotient.mk (orbitRel GammaTwoPSL ℍ)) (𝓝 e) (𝓝 y)
    have hc : Filter.Tendsto (Quotient.mk (orbitRel GammaTwoPSL ℍ)) (𝓝 e)
        (𝓝 (Quotient.mk (orbitRel GammaTwoPSL ℍ) e)) :=
      yTwoIsQuotientCoveringMap.continuous.continuousAt
    rw [hbase] at hc
    exact hc
  exact ((yTwoAnalyticContinuation_loop_eventuallyEq rho F hF τ ell γ).comp_tendsto hp).trans
    (yTwoLocalComponent_comp_projection_eventuallyEq (τ : ℍ)
      (rho.dual (deckElement yTwoIsQuotientCoveringMap τ γ)⁻¹ ell) F)

/-- Characterization of the detected deck element by its action on the chosen lift. -/
theorem deckElement_eq_iff (hp : IsQuotientCoveringMap p G) {x : X}
    (e : p ⁻¹' {x}) (γ : FundamentalGroup X x) (g : G) :
    deckElement hp e γ = g ↔
      g • (e : E) = hp.isCoveringMap.monodromy γ.asHom e := by
  change (hp.fundamentalGroupToMulOpposite e γ).unop = g ↔ _
  rw [← MulOpposite.op_inj, MulOpposite.op_unop]
  exact hp.fundamentalGroupToMulOpposite_apply_eq_iff

/-- A concrete lift ending at `g • e` detects exactly `g`. This is the path-level form used for
analytic continuation along a representative loop. -/
theorem deckElement_of_lift (hp : IsQuotientCoveringMap p G) {x : X}
    (e : p ⁻¹' {x}) (γ : Path x x) (g : G) (Γ : C(I, E))
    (hpΓ : p ∘ Γ = γ) (hΓzero : Γ 0 = e) (hΓone : Γ 1 = g • e) :
    deckElement hp e (.of (.mk γ)) = g := by
  change (hp.fundamentalGroupToMulOpposite e (.of (.mk γ))).unop = g
  rw [hp.fundamentalGroupToMulOpposite_apply_mk_eq hpΓ hΓzero hΓone]
  rfl

/-- The quotient-covering monodromy commutes with every deck transformation. -/
theorem monodromy_deck_smul (hp : IsQuotientCoveringMap p G)
    {x y : X} (γ : Path.Homotopic.Quotient x y) (g : G) (e : p ⁻¹' {x}) :
    hp.isCoveringMap.monodromy γ (hp.toPermFiber x g e) =
      hp.toPermFiber y g (hp.isCoveringMap.monodromy γ e) := by
  exact hp.monodromy_toPermFiber

end TauCeti.ObservableComponentContinuation

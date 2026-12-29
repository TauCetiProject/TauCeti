/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Algebra.Group.Equiv.Opposite
public import TauCeti.NumberTheory.ModularForms.Terry.LambdaUniversalCover.Basic
public import TauCeti.Topology.Homotopy.Monodromy.Basic
public import TauCeti.Topology.Homotopy.Monodromy.Full
public import TauCeti.Topology.Covering.Quotient
public import TauCeti.Topology.Covering.Clopen
public import TauCeti.Topology.Covering.Factorization
public import TauCeti.Topology.IsLocalHomeomorph.Basic
public import TauCeti.GroupTheory.GroupAction.Free
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.Quotient.Normalizer
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity.LocalDiffeomorph
public import TauCeti.GroupTheory.DoubleCoset.Fiber
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer
/-!
# Connected finite covers of the lambda line
This file starts the reverse direction of the finite-cover correspondence for the modular lambda
universal cover.  It deliberately uses the native unbundled monodromy API: a chosen point above a
basepoint recovers the image of the fundamental group of the total space, the fibre is its coset
space, and changing the chosen point conjugates that subgroup.
The next layer transports this subgroup across the opposite-group equivalence supplied by
`IsQuotientCoveringMap.fundamentalGroupEquiv` for the lambda universal cover, and then identifies
the given cover with the corresponding quotient of the upper half-plane.
-/
public noncomputable section
open Complex Filter MulAction OnePoint Set Subgroup Topology UpperHalfPlane
open TauCeti.RiemannSurface
open TauCeti.UpperHalfPlane (GammaTwoPSL YTwo)
open scoped ContDiff Manifold MatrixGroups
namespace TauCeti.ModularForm
/-! ### Transport to the effective level-two group -/
/-- The preferred basepoint of the twice-punctured lambda line, namely `λ(i) = 1 / 2`. -/
abbrev lambdaPuncturedBasePoint : ThricePuncturedSphere.opens :=
  modularLambdaToPuncturedPlane UpperHalfPlane.I
/-- The fundamental group of the lambda line at `λ(i)` is the effective level-two deck group.
The native quotient-cover equivalence lands in the opposite group; the inverse of
Mathlib's `MulEquiv.inv'` records the required inversion convention. -/
def modularLambdaFundamentalGroupEquivEffective :
    FundamentalGroup ThricePuncturedSphere.opens lambdaPuncturedBasePoint ≃* GammaTwoPSL :=
  (isQuotientCoveringMap_modularLambdaToPuncturedPlane.fundamentalGroupEquiv
      ⟨UpperHalfPlane.I, rfl⟩).trans
    (MulEquiv.inv' GammaTwoPSL).symm
/-- The explicit endpoint formula for the opposite/inversion convention: the lift of a loop
ends at the inverse of its transported effective deck transformation applied to `i`. -/
theorem modularLambdaFundamentalGroupEquivEffective_inv_smul_I
    (γ : FundamentalGroup ThricePuncturedSphere.opens lambdaPuncturedBasePoint) :
    (modularLambdaFundamentalGroupEquivEffective γ)⁻¹ •
        UpperHalfPlane.I =
      ((isCoveringMap_modularLambdaToPuncturedPlane.monodromy γ.toPath
        ⟨UpperHalfPlane.I, rfl⟩ :
          modularLambdaToPuncturedPlane ⁻¹' {lambdaPuncturedBasePoint}) : ℍ) := by
  have hγ :
      (isQuotientCoveringMap_modularLambdaToPuncturedPlane.fundamentalGroupEquiv
        ⟨UpperHalfPlane.I, rfl⟩) γ =
        isQuotientCoveringMap_modularLambdaToPuncturedPlane.fundamentalGroupToMulOpposite
          ⟨UpperHalfPlane.I, rfl⟩ γ := rfl
  rw [show modularLambdaFundamentalGroupEquivEffective γ =
      (MulEquiv.inv' GammaTwoPSL).symm
        ((isQuotientCoveringMap_modularLambdaToPuncturedPlane.fundamentalGroupEquiv
          ⟨UpperHalfPlane.I, rfl⟩) γ) from rfl, hγ]
  simp only [MulEquiv.inv'_symm_apply, Function.comp_apply, inv_inv]
  exact IsQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul
    (hp := isQuotientCoveringMap_modularLambdaToPuncturedPlane)
    (e := ⟨UpperHalfPlane.I, rfl⟩) (γ := γ)
/-! ### Quotient covers by subgroups of the effective deck group -/
/-- A subgroup of the effective level-two group is discrete in `PSL(2, ℝ)`. -/
instance discreteTopology_map_subtype_gammaTwoPSL (H : Subgroup GammaTwoPSL) :
    DiscreteTopology (H.map GammaTwoPSL.subtype) :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology GammaTwoPSL)
    (Subgroup.map_subtype_le H)
/-- The normalizer quotient used by the compactified `PSL(2, ℝ)` cover is canonically the
normalizer quotient of the original effective subgroup. -/
def gammaTwoFiniteCoverDeckGroupPSLImageEquiv (H : Subgroup GammaTwoPSL) :
    gammaTwoFiniteCoverDeckGroup (Subgroup.map_subtype_le H) ≃*
      H.normalizerQuotient :=
  Subgroup.normalizerQuotientCongr
    (Subgroup.comap_map_eq_self_of_injective GammaTwoPSL.subtype_injective H)
/-- The open lambda-line cover attached to a subgroup of the effective level-two group. -/
def gammaTwoSubgroupCoverMap {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoPSL) :
    orbitRel.Quotient Δ ℍ → ThricePuncturedSphere.opens :=
  modularLambdaQuotientHomeomorph ∘
    Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ) h)
@[simp]
theorem gammaTwoSubgroupCoverMap_apply {Δ : Subgroup PSL(2, ℝ)}
    (h : Δ ≤ GammaTwoPSL) (q : orbitRel.Quotient Δ ℍ) :
    gammaTwoSubgroupCoverMap h q = modularLambdaQuotientHomeomorph
      (Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ) h) q) :=
  by simp [gammaTwoSubgroupCoverMap]
/-- Pulling the subgroup cover back to `ℍ` gives native lambda. -/
theorem gammaTwoSubgroupCoverMap_comp_quotientMk
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoPSL) :
    gammaTwoSubgroupCoverMap h ∘ Quotient.mk (orbitRel Δ ℍ) =
      modularLambdaToPuncturedPlane := by
  funext τ
  simp [gammaTwoSubgroupCoverMap, modularLambdaOnGammaTwoQuotient_mk]
/-- Every subgroup of the effective deck group gives an actual covering of the lambda line. -/
theorem isCoveringMap_gammaTwoSubgroupCoverMap
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoPSL) :
    IsCoveringMap (gammaTwoSubgroupCoverMap h) := by
  let : DiscreteTopology Δ := DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology GammaTwoPSL) h
  let : IsCancelSMul Δ ℍ := IsCancelSMul.of_le h
  let e : Δ ≃* Δ.subgroupOf GammaTwoPSL := (Subgroup.subgroupOfEquivOfLe h).symm
  have hqΔ : IsQuotientCoveringMap (Quotient.mk (orbitRel Δ ℍ)) Δ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Δ) (E := ℍ)
  have hqH : IsQuotientCoveringMap (Quotient.mk (orbitRel Δ ℍ))
      (Δ.subgroupOf GammaTwoPSL) :=
    hqΔ.of_smul_eq e fun {_ _} ↦ rfl
  apply isQuotientCoveringMap_modularLambdaToPuncturedPlane.isCoveringMap_of_comp
    hqH
  exact gammaTwoSubgroupCoverMap_comp_quotientMk h
/-- The standard lambda-line cover attached directly to a subgroup of the effective deck group. -/
def gammaTwoEffectiveSubgroupCoverMap (H : Subgroup GammaTwoPSL) :
    orbitRel.Quotient H ℍ → ThricePuncturedSphere.opens :=
  MulAction.orbitRelQuotientLift modularLambdaToPuncturedPlane fun g τ ↦
    modularLambdaToPuncturedPlane_smul (g : GammaTwoPSL) τ
@[simp]
theorem gammaTwoEffectiveSubgroupCoverMap_mk (H : Subgroup GammaTwoPSL) (τ : ℍ) :
    gammaTwoEffectiveSubgroupCoverMap H (Quotient.mk (orbitRel H ℍ) τ) =
      modularLambdaToPuncturedPlane τ :=
  MulAction.orbitRelQuotientLift_mk τ
theorem gammaTwoEffectiveSubgroupCoverMap_comp_quotientMk
    (H : Subgroup GammaTwoPSL) :
    gammaTwoEffectiveSubgroupCoverMap H ∘ Quotient.mk (orbitRel H ℍ) =
      modularLambdaToPuncturedPlane :=
  MulAction.orbitRelQuotientLift_comp_mk
/-- Passing to the image in `PSL(2, ℝ)` does not change the associated lambda-line cover. -/
theorem gammaTwoEffectiveSubgroupCoverMap_eq_PSLImageCoverMap
    (H : Subgroup GammaTwoPSL) :
    gammaTwoEffectiveSubgroupCoverMap H =
      gammaTwoSubgroupCoverMap (Subgroup.map_subtype_le H) ∘
        H.orbitRelQuotientHomeomorphMap (f := GammaTwoPSL.subtype) (fun _ _ ↦ rfl) rfl := by
  funext z
  refine Quotient.inductionOn z ?_
  intro u
  simp only [Function.comp_apply]
  rw [gammaTwoEffectiveSubgroupCoverMap_mk]
  erw [Subgroup.orbitRelQuotientHomeomorphMap_mk]
  exact (congrFun
    (gammaTwoSubgroupCoverMap_comp_quotientMk (Subgroup.map_subtype_le H)) u).symm
/-- Every effective subgroup gives the corresponding intermediate covering of the lambda line. -/
theorem isCoveringMap_gammaTwoEffectiveSubgroupCoverMap (H : Subgroup GammaTwoPSL) :
    IsCoveringMap (gammaTwoEffectiveSubgroupCoverMap H) := by
  apply isQuotientCoveringMap_modularLambdaToPuncturedPlane.isCoveringMap_of_comp
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := H) (E := ℍ))
  exact gammaTwoEffectiveSubgroupCoverMap_comp_quotientMk H
/-- The effective-subgroup cover is onto. -/
theorem gammaTwoEffectiveSubgroupCoverMap_surjective (H : Subgroup GammaTwoPSL) :
    Function.Surjective (gammaTwoEffectiveSubgroupCoverMap H) := by
  intro z
  obtain ⟨τ, hτ⟩ := modularLambdaToPuncturedPlane_surjective z
  exact ⟨Quotient.mk (orbitRel H ℍ) τ, by simpa using hτ⟩
theorem mdifferentiable_gammaTwoEffectiveSubgroupPSLImageCoverMap
    (H : Subgroup GammaTwoPSL) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (gammaTwoSubgroupCoverMap (Subgroup.map_subtype_le H)) := by
  intro z
  induction z using Quotient.inductionOn with
  | h τ =>
      apply Subgroup.mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk
        (Γ := H.map GammaTwoPSL.subtype)
      exact Filter.Eventually.of_forall fun w ↦ by
        change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (gammaTwoSubgroupCoverMap (Subgroup.map_subtype_le H) ∘
            Quotient.mk (orbitRel (H.map GammaTwoPSL.subtype) ℍ)) w
        rw [gammaTwoSubgroupCoverMap_comp_quotientMk]
        exact mdifferentiable_modularLambdaToPuncturedPlane w
/-- Standard finite-index subgroup covers are analytically unramified. -/
theorem isLocalDiffeomorph_gammaTwoEffectiveSubgroupPSLImageCoverMap
    (H : Subgroup GammaTwoPSL) :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1
      (gammaTwoSubgroupCoverMap (Subgroup.map_subtype_le H)) :=
  MDifferentiable.isLocalDiffeomorph_of_isLocallyInjective
    (mdifferentiable_gammaTwoEffectiveSubgroupPSLImageCoverMap H)
    (isCoveringMap_gammaTwoSubgroupCoverMap _).isLocalHomeomorph.isLocallyInjective
/-- Native lambda bundled as a continuous map, for the universal lifting API. -/
def modularLambdaContinuousMap : C(ℍ, ThricePuncturedSphere.opens) :=
  ⟨modularLambdaToPuncturedPlane,
    isCoveringMap_modularLambdaToPuncturedPlane.continuous⟩
/-! ### The deck group of a subgroup cover -/

/-- **The deck group of the standard effective-subgroup cover is the normalizer quotient**
`N(H) / H`: an instance of `IsQuotientCoveringMap.normalizerQuotientDeckMulEquiv` for the lambda
covering and the `H`-orbit covering. -/
def gammaTwoEffectiveSubgroupDeckGroupEquiv (H : Subgroup GammaTwoPSL) :
    H.normalizerQuotient ≃* deck (gammaTwoEffectiveSubgroupCoverMap H) :=
  isQuotientCoveringMap_modularLambdaToPuncturedPlane.normalizerQuotientDeckMulEquiv
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := H) (E := ℍ))
    (gammaTwoEffectiveSubgroupCoverMap_comp_quotientMk H)
    (isCoveringMap_gammaTwoEffectiveSubgroupCoverMap H)

/-- The deck transformation attached to the class of a normalizer element `g` is the descent of
translation by `g`. -/
theorem gammaTwoEffectiveSubgroupDeckGroupEquiv_mk_apply (H : Subgroup GammaTwoPSL)
    (g : Subgroup.normalizer (H : Set GammaTwoPSL)) (τ : ℍ) :
    (gammaTwoEffectiveSubgroupDeckGroupEquiv H (QuotientGroup.mk g)).val
        (Quotient.mk (orbitRel H ℍ) τ) =
      Quotient.mk (orbitRel H ℍ) ((g : GammaTwoPSL) • τ) := by
  rw [gammaTwoEffectiveSubgroupDeckGroupEquiv,
    IsQuotientCoveringMap.normalizerQuotientDeckMulEquiv_mk]
  exact IsQuotientCoveringMap.normalizerDeckHom_apply _ _ _ g τ

/-- The deck group of the index-one cover is trivial. -/
theorem gammaTwoEffectiveSubgroupDeckGroup_top_subsingleton :
    Subsingleton (deck (gammaTwoEffectiveSubgroupCoverMap (⊤ : Subgroup GammaTwoPSL))) := by
  have : Subsingleton (⊤ : Subgroup GammaTwoPSL).normalizerQuotient := by
    constructor
    intro a b
    induction a using QuotientGroup.induction_on with
    | _ a =>
      induction b using QuotientGroup.induction_on with
      | _ b => exact QuotientGroup.eq_iff_div_mem.mpr (by simp)
  exact (gammaTwoEffectiveSubgroupDeckGroupEquiv ⊤).symm.injective.subsingleton

section LambdaCover
variable {E : Type*} [TopologicalSpace E]
  {q : E → ThricePuncturedSphere.opens}
/-- The actual effective level-two subgroup recovered from a based connected cover of the lambda
line. -/
def lambdaCoverEffectiveSubgroup (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) : Subgroup GammaTwoPSL :=
  ((FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ e.property).range).map
    modularLambdaFundamentalGroupEquivEffective
/-- The same recovered subgroup, embedded in `PSL(2, ℝ)` so that it can act on the upper
half-plane through the native Fuchsian-group quotient API. -/
def lambdaCoverPSLSubgroup (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) : Subgroup PSL(2, ℝ) :=
  (lambdaCoverEffectiveSubgroup hq e).map GammaTwoPSL.subtype
/-- The actual sheet number is also the index of the transported effective level-two subgroup. -/
theorem natCard_lambdaCoverFiber_eq_index_effective
    [PathConnectedSpace E] (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Nat.card (q ⁻¹' {lambdaPuncturedBasePoint}) =
      (lambdaCoverEffectiveSubgroup hq e).index := by
  rw [hq.card_fiber_eq_index e,
    lambdaCoverEffectiveSubgroup]
  exact (Subgroup.index_map_equiv _ modularLambdaFundamentalGroupEquivEffective).symm
/-- After transport across the explicit opposite/inversion equivalence, changing the chosen point
over `λ(i)` conjugates the effective level-two subgroup.  This is the precise unpointed-cover
ambiguity on the `GammaTwoPSL` side. -/
theorem exists_lambdaCoverEffectiveSubgroup_eq_map_conj
    [PathConnectedSpace E] (hq : IsCoveringMap q)
    (e e' : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃ g : GammaTwoPSL,
      lambdaCoverEffectiveSubgroup hq e' =
        (lambdaCoverEffectiveSubgroup hq e).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨γ, hγ⟩ := hq.exists_range_eq_map_conj e e'
  refine ⟨modularLambdaFundamentalGroupEquivEffective γ, ?_⟩
  have hcomm :
      modularLambdaFundamentalGroupEquivEffective.toMonoidHom.comp
          (MulAut.conj γ).toMonoidHom =
        (MulAut.conj (modularLambdaFundamentalGroupEquivEffective γ)).toMonoidHom.comp
          modularLambdaFundamentalGroupEquivEffective.toMonoidHom := by
    ext δ
    simp
  rw [lambdaCoverEffectiveSubgroup, lambdaCoverEffectiveSubgroup, hγ,
    Subgroup.map_map, Subgroup.map_map]
  exact congrArg
    (fun φ ↦ ((FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ e.property).range).map φ) hcomm
/-- The lambda universal cover lifts uniquely through every cover once a point over `λ(i)` is
chosen.  This is the map `ℍ → E` used to compare the given cover with the subgroup quotient. -/
theorem existsUnique_modularLambdaLift
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃! F : C(ℍ, E),
      F UpperHalfPlane.I = e ∧ q ∘ F = modularLambdaToPuncturedPlane := by
  have he : q e = modularLambdaContinuousMap UpperHalfPlane.I := by
    have he₀ : q e = lambdaPuncturedBasePoint := Set.mem_singleton_iff.mp e.property
    change q e = modularLambdaToPuncturedPlane _
    rw [he₀]
  simpa [modularLambdaContinuousMap] using
    hq.existsUnique_continuousMap_lifts modularLambdaContinuousMap
      UpperHalfPlane.I e he
/-- The distinguished lift of native lambda through a based cover. -/
def modularLambdaLift (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) : C(ℍ, E) :=
  Classical.choose (existsUnique_modularLambdaLift hq e).exists
@[simp]
theorem modularLambdaLift_I (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    modularLambdaLift hq e UpperHalfPlane.I = e :=
  (Classical.choose_spec (existsUnique_modularLambdaLift hq e).exists).1
/-- The distinguished lift lies over native lambda. -/
theorem modularLambdaLift_comp (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    q ∘ modularLambdaLift hq e = modularLambdaToPuncturedPlane :=
  (Classical.choose_spec (existsUnique_modularLambdaLift hq e).exists).2
/-- Transporting a loop through the quotient-cover equivalence and then evaluating the
distinguished lift at its universal-cover endpoint gives native monodromy in the target cover. -/
theorem modularLambdaLift_fundamentalGroupEquivEffective_inv_smul_I
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint})
    (γ : FundamentalGroup ThricePuncturedSphere.opens lambdaPuncturedBasePoint) :
    modularLambdaLift hq e
        ((modularLambdaFundamentalGroupEquivEffective γ)⁻¹ • UpperHalfPlane.I) =
      hq.monodromy γ.toPath e := by
  let F : C(ℍ, E) := modularLambdaLift hq e
  let hp : IsCoveringMap modularLambdaToPuncturedPlane :=
    isCoveringMap_modularLambdaToPuncturedPlane
  let i : modularLambdaToPuncturedPlane ⁻¹' {lambdaPuncturedBasePoint} :=
    ⟨UpperHalfPlane.I, rfl⟩
  have hF : q ∘ F = modularLambdaToPuncturedPlane := modularLambdaLift_comp hq e
  have hmono := hp.fiberMap_monodromy hq F hF γ.toPath i
  have hi : Function.fiberMap F hF lambdaPuncturedBasePoint i = e := by
    apply Subtype.ext
    simpa only [Function.fiberMap_apply_coe] using modularLambdaLift_I hq e
  rw [hi] at hmono
  have hend := modularLambdaFundamentalGroupEquivEffective_inv_smul_I γ
  change F ((modularLambdaFundamentalGroupEquivEffective γ)⁻¹ •
      UpperHalfPlane.I) = (hq.monodromy γ.toPath e : E)
  rw [hend]
  simpa only [Function.fiberMap_apply_coe] using congrArg Subtype.val hmono
/-- The distinguished lift is itself a covering map, since native lambda factors through it and
the given covering. -/
theorem isCoveringMap_modularLambdaLift (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) : IsCoveringMap (modularLambdaLift hq e) :=
  haveI : LocallyPathConnectedSpace ThricePuncturedSphere.opens :=
    ThricePuncturedSphere.opens.isOpen.locallyPathConnectedSpace
  haveI : LocallyPathConnectedSpace E := hq.isLocalHomeomorph.locallyPathConnectedSpace
  isCoveringMap_modularLambdaToPuncturedPlane.of_comp_eq hq (modularLambdaLift hq e).continuous
    (modularLambdaLift_comp hq e)

/-- The distinguished lift onto a connected cover is surjective. -/
theorem modularLambdaLift_surjective [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Function.Surjective (modularLambdaLift hq e) :=
  (isCoveringMap_modularLambdaLift hq e).surjective

/-- The geometric subgroup fixing the distinguished lift.  Membership is global invariance, not
an assumed classification field. -/
def modularLambdaLiftStabilizer (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) : Subgroup GammaTwoPSL where
  carrier := {g | ∀ τ, modularLambdaLift hq e (g • τ) = modularLambdaLift hq e τ}
  one_mem' τ := by simp
  mul_mem' {g h} hg hh τ := by
    rw [mul_smul, hg, hh]
  inv_mem' {g} hg τ := by
    have h := hg (g⁻¹ • τ)
    simpa using h.symm
/-- A translation fixing the distinguished lift at one point fixes it everywhere, by uniqueness of
lifts through `q`. -/
private theorem modularLambdaLift_smul_eq_of_eq (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) (g : GammaTwoPSL) {u : ℍ}
    (h : modularLambdaLift hq e (g • u) = modularLambdaLift hq e u) (τ : ℍ) :
    modularLambdaLift hq e (g • τ) = modularLambdaLift hq e τ := by
  have hcomp : q ∘ (fun τ ↦ modularLambdaLift hq e (g • τ)) = q ∘ modularLambdaLift hq e := by
    funext τ
    exact (congrFun (modularLambdaLift_comp hq e) (g • τ)).trans
      ((modularLambdaToPuncturedPlane_smul g τ).trans
        (congrFun (modularLambdaLift_comp hq e) τ).symm)
  exact congrFun (hq.eq_of_comp_eq ((modularLambdaLift hq e).continuous.comp
    (continuous_const_smul g)) (modularLambdaLift hq e).continuous hcomp u h) τ

/-- A deck transformation fixes the distinguished lift globally exactly when it fixes its value
at `i`. -/
theorem mem_modularLambdaLiftStabilizer_iff_I (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) (g : GammaTwoPSL) :
    g ∈ modularLambdaLiftStabilizer hq e ↔
      modularLambdaLift hq e (g • UpperHalfPlane.I) =
        modularLambdaLift hq e UpperHalfPlane.I :=
  ⟨fun hg ↦ hg UpperHalfPlane.I, fun hg ↦ modularLambdaLift_smul_eq_of_eq hq e g hg⟩

/-- The subgroup transported from native monodromy is exactly the geometric stabilizer of the
distinguished universal lift. -/
theorem lambdaCoverEffectiveSubgroup_eq_modularLambdaLiftStabilizer
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    lambdaCoverEffectiveSubgroup hq e = modularLambdaLiftStabilizer hq e := by
  ext g
  change (∃ γ, γ ∈ (FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ e.property).range ∧
    modularLambdaFundamentalGroupEquivEffective γ = g) ↔ _
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [← inv_mem_iff, mem_modularLambdaLiftStabilizer_iff_I]
    rw [← hq.stabilizer_eq_range e] at hγ
    change hq.monodromy γ.toPath e = e at hγ
    exact (modularLambdaLift_fundamentalGroupEquivEffective_inv_smul_I hq e γ).trans
      ((congrArg Subtype.val hγ).trans (modularLambdaLift_I hq e).symm)
  · intro hg
    let γ := modularLambdaFundamentalGroupEquivEffective.symm g
    refine ⟨γ, ?_, by simp [γ]⟩
    rw [← hq.stabilizer_eq_range e]
    apply Subtype.ext
    have := (mem_modularLambdaLiftStabilizer_iff_I hq e g⁻¹).mp
      ((modularLambdaLiftStabilizer hq e).inv_mem hg)
    exact (modularLambdaLift_fundamentalGroupEquivEffective_inv_smul_I hq e γ).symm.trans
      (by simpa [γ] using this.trans (modularLambdaLift_I hq e))
/-- Changing the chosen point above `λ(i)` conjugates the geometric subgroup used by the
reverse construction. -/
theorem exists_modularLambdaLiftStabilizer_eq_map_conj [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e e' : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃ g : GammaTwoPSL, modularLambdaLiftStabilizer hq e' =
      (modularLambdaLiftStabilizer hq e).map (MulAut.conj g).toMonoidHom := by
  simpa only [← lambdaCoverEffectiveSubgroup_eq_modularLambdaLiftStabilizer] using
    exists_lambdaCoverEffectiveSubgroup_eq_map_conj hq e e'
/-- Equality in a fibre of the distinguished lift is exactly orbit equivalence for its geometric
stabilizer: the native lambda fibre theorem supplies a `GammaTwoPSL` element, which fixes the lift
by uniqueness of lifts. -/
theorem modularLambdaLift_eq_iff_stabilizer_orbit
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) {u v : ℍ} :
    modularLambdaLift hq e u = modularLambdaLift hq e v ↔
      ∃ g : modularLambdaLiftStabilizer hq e, g • u = v := by
  have hF : q ∘ modularLambdaLift hq e = modularLambdaToPuncturedPlane :=
    modularLambdaLift_comp hq e
  constructor
  · intro huv
    have hp : modularLambdaToPuncturedPlane u = modularLambdaToPuncturedPlane v := by
      calc
        modularLambdaToPuncturedPlane u = q (modularLambdaLift hq e u) := (congrFun hF u).symm
        _ = q (modularLambdaLift hq e v) := congrArg q huv
        _ = modularLambdaToPuncturedPlane v := congrFun hF v
    obtain ⟨g, hguv⟩ := modularLambda_eq_iff_gammaTwoEffective_orbit.mp
      (by simpa only [modularLambdaToPuncturedPlane_coe] using congrArg Subtype.val hp)
    exact ⟨⟨g, modularLambdaLift_smul_eq_of_eq hq e g
      ((congrArg (modularLambdaLift hq e) hguv).trans huv.symm)⟩, hguv⟩
  · rintro ⟨g, rfl⟩
    exact (g.property u).symm

/-- **The reverse construction.** The distinguished lift, a covering map onto the connected cover,
descends to a homeomorphism from the quotient by its geometric stabilizer. -/
def modularLambdaStabilizerQuotientHomeomorph [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    orbitRel.Quotient (modularLambdaLiftStabilizer hq e) ℍ ≃ₜ E :=
  ((isCoveringMap_modularLambdaLift hq e).isQuotientMap
      (modularLambdaLift_surjective hq e)).orbitRelQuotientHomeomorph fun u v ↦ by
    rw [eq_comm, modularLambdaLift_eq_iff_stabilizer_orbit hq e]
    exact MulAction.mem_orbit_iff.symm

/-- The reverse homeomorphism sends the orbit of `u` to the value of the distinguished lift. -/
@[simp]
theorem modularLambdaStabilizerQuotientHomeomorph_mk [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) (u : ℍ) :
    modularLambdaStabilizerQuotientHomeomorph hq e
        (Quotient.mk (orbitRel (modularLambdaLiftStabilizer hq e) ℍ) u) =
      modularLambdaLift hq e u :=
  Topology.IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ u

/-- The reverse homeomorphism identifies the given cover with the standard effective subgroup
quotient cover. -/
theorem modularLambdaStabilizerQuotientHomeomorph_over_effectiveSubgroupCover
    [PathConnectedSpace E] (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint})
    (z : orbitRel.Quotient (modularLambdaLiftStabilizer hq e) ℍ) :
    q (modularLambdaStabilizerQuotientHomeomorph hq e z) =
      gammaTwoEffectiveSubgroupCoverMap (modularLambdaLiftStabilizer hq e) z := by
  induction z using Quotient.inductionOn with
  | h u =>
    rw [modularLambdaStabilizerQuotientHomeomorph_mk, gammaTwoEffectiveSubgroupCoverMap_mk]
    exact congrFun (modularLambdaLift_comp hq e) u

/-- The reverse homeomorphism, expressed on the native analytic `PSL(2, ℝ)` quotient. -/
def modularLambdaPSLStabilizerQuotientHomeomorph [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    orbitRel.Quotient
        ((modularLambdaLiftStabilizer hq e).map GammaTwoPSL.subtype) ℍ ≃ₜ E :=
  ((modularLambdaLiftStabilizer hq e).orbitRelQuotientHomeomorphMap
    (f := GammaTwoPSL.subtype) (fun _ _ ↦ rfl) rfl).symm.trans
      (modularLambdaStabilizerQuotientHomeomorph hq e)
theorem modularLambdaPSLStabilizerQuotientHomeomorph_over [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) (z) :
    q (modularLambdaPSLStabilizerQuotientHomeomorph hq e z) =
      gammaTwoSubgroupCoverMap
        (Subgroup.map_subtype_le (modularLambdaLiftStabilizer hq e)) z := by
  let H := modularLambdaLiftStabilizer hq e
  calc
    q (modularLambdaPSLStabilizerQuotientHomeomorph hq e z) =
        gammaTwoEffectiveSubgroupCoverMap H
          ((H.orbitRelQuotientHomeomorphMap (f := GammaTwoPSL.subtype) (fun _ _ ↦ rfl)
            rfl).symm z) :=
      modularLambdaStabilizerQuotientHomeomorph_over_effectiveSubgroupCover hq e _
    _ = gammaTwoSubgroupCoverMap (Subgroup.map_subtype_le H) z := by
      rw [gammaTwoEffectiveSubgroupCoverMap_eq_PSLImageCoverMap]
      simp
/-- An analytic unramified cover is biholomorphic to the standard subgroup cover. -/
def modularLambdaPSLStabilizerQuotientBiholomorph [PathConnectedSpace E]
    [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) 1 E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint})
    (hqAnalytic : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 q) :
    orbitRel.Quotient
        ((modularLambdaLiftStabilizer hq e).map GammaTwoPSL.subtype) ℍ
      ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ E := by
  let Φ := modularLambdaPSLStabilizerQuotientHomeomorph hq e
  have hΦloc : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 Φ := fun z ↦ by
    apply IsLocalDiffeomorphAt.of_comp_left (I := 𝓘(ℂ)) (J := 𝓘(ℂ))
      (K := 𝓘(ℂ)) (f := q)
    · rw [show q ∘ Φ = gammaTwoSubgroupCoverMap
          (Subgroup.map_subtype_le (modularLambdaLiftStabilizer hq e)) from
        funext (modularLambdaPSLStabilizerQuotientHomeomorph_over hq e)]
      exact isLocalDiffeomorph_gammaTwoEffectiveSubgroupPSLImageCoverMap _ z
    · exact hqAnalytic _
    · exact Φ.continuous.continuousAt
  have hΦ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Φ := fun z ↦
    (hΦloc z).mdifferentiableAt one_ne_zero
  exact { toEquiv := Φ.toEquiv, contMDiff_toFun := hΦ.contMDiff
          contMDiff_invFun := (Φ.mdifferentiable_symm hΦ).contMDiff }
/-- A right coset of the geometric stabilizer gives a point in the fibre over `λ(i)` by acting
on `i` and applying the distinguished lift. -/
def modularLambdaLiftStabilizerCosetToFiber (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Quotient (QuotientGroup.rightRel (modularLambdaLiftStabilizer hq e)) →
      q ⁻¹' {lambdaPuncturedBasePoint} :=
  Quotient.lift
    (fun g ↦ ⟨modularLambdaLift hq e (g • UpperHalfPlane.I), by
      have hcomp := congrFun (modularLambdaLift_comp hq e) (g • UpperHalfPlane.I)
      simpa [lambdaPuncturedBasePoint, modularLambdaToPuncturedPlane_smul] using hcomp⟩)
    (fun a b hab ↦ by
      apply Subtype.ext
      have habmem : b * a⁻¹ ∈ modularLambdaLiftStabilizer hq e :=
        QuotientGroup.rightRel_apply.mp hab
      have hinv := habmem (a • UpperHalfPlane.I)
      simpa [mul_smul] using hinv.symm)
@[simp]
theorem modularLambdaLiftStabilizerCosetToFiber_mk (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) (g : GammaTwoPSL) :
    modularLambdaLiftStabilizerCosetToFiber hq e (Quotient.mk'' g) =
      ⟨modularLambdaLift hq e (g • UpperHalfPlane.I), by
        have hcomp := congrFun (modularLambdaLift_comp hq e) (g • UpperHalfPlane.I)
        simpa [lambdaPuncturedBasePoint, modularLambdaToPuncturedPlane_smul] using hcomp⟩ :=
  by
    rw [modularLambdaLiftStabilizerCosetToFiber, Quotient.lift_mk]
/-- The cosets of the geometric stabilizer are exactly the sheets of the connected cover. -/
theorem modularLambdaLiftStabilizerCosetToFiber_bijective [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Function.Bijective (modularLambdaLiftStabilizerCosetToFiber hq e) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have habF :
        modularLambdaLift hq e (a • UpperHalfPlane.I) =
          modularLambdaLift hq e (b • UpperHalfPlane.I) := by
      exact congrArg Subtype.val hab
    obtain ⟨g, hg⟩ :=
      (modularLambdaLift_eq_iff_stabilizer_orbit hq e).mp habF
    have hact :
        (b * a⁻¹) • (a • UpperHalfPlane.I) =
          g • (a • UpperHalfPlane.I) := by
      rw [hg]
      simp [mul_smul]
    have hgroup : b * a⁻¹ = (g : GammaTwoPSL) :=
      IsCancelSMul.right_cancel _ _ _ hact
    rw [hgroup]
    exact g.property
  · intro y
    obtain ⟨u, hu⟩ := modularLambdaLift_surjective hq e y
    have hlambda : modularLambda u = modularLambda UpperHalfPlane.I := by
      have hcomp := modularLambdaLift_comp hq e
      have huq : q (modularLambdaLift hq e u) = q y := congrArg q hu
      have hyq : q y = lambdaPuncturedBasePoint := Set.mem_singleton_iff.mp y.property
      have hvalue : modularLambdaToPuncturedPlane u = lambdaPuncturedBasePoint := by
        exact (congrFun hcomp u).symm.trans (huq.trans hyq)
      simpa only [modularLambdaToPuncturedPlane_coe] using congrArg Subtype.val hvalue
    obtain ⟨g, hg⟩ := modularLambda_eq_iff_gammaTwoEffective_orbit.mp hlambda.symm
    refine ⟨Quotient.mk'' g, ?_⟩
    apply Subtype.ext
    change modularLambdaLift hq e (g • UpperHalfPlane.I) = y
    rw [hg, hu]
/-- The fibre/coset equivalence for the geometric subgroup recovered by lifting native lambda. -/
def lambdaCoverFiberEquivGeometricStabilizer [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Quotient (QuotientGroup.rightRel (modularLambdaLiftStabilizer hq e)) ≃
      q ⁻¹' {lambdaPuncturedBasePoint} :=
  Equiv.ofBijective (modularLambdaLiftStabilizerCosetToFiber hq e)
    (modularLambdaLiftStabilizerCosetToFiber_bijective hq e)
/-- Consequently the geometric stabilizer has index equal to the actual sheet number. -/
theorem index_modularLambdaLiftStabilizer_eq_natCard_fiber [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    (modularLambdaLiftStabilizer hq e).index =
      Nat.card (q ⁻¹' {lambdaPuncturedBasePoint}) := by
  simpa [Subgroup.index] using
    Nat.card_congr ((QuotientGroup.quotientRightRelEquivQuotientLeftRel
      (modularLambdaLiftStabilizer hq e)).symm.trans
        (lambdaCoverFiberEquivGeometricStabilizer hq e))
/-- For a finite connected cover the recovered geometric subgroup really has finitely many
cosets; this records the typeclass-level finiteness needed by the quotient-cover and
compactification APIs, not merely a numerical index identity. -/
theorem finite_quotient_modularLambdaLiftStabilizer [PathConnectedSpace E]
    (hq : IsFiniteCover q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Finite (GammaTwoPSL ⧸ modularLambdaLiftStabilizer hq.isCoveringMap e) :=
  @Finite.of_equiv _ _ (hq.finite_fiber lambdaPuncturedBasePoint)
    ((lambdaCoverFiberEquivGeometricStabilizer hq.isCoveringMap e).symm.trans
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel
        (modularLambdaLiftStabilizer hq.isCoveringMap e)))
/-- The equality above also identifies the two independently computed subgroup indices. -/
theorem index_lambdaCoverEffectiveSubgroup_eq_index_geometricStabilizer
    [PathConnectedSpace E] (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    (lambdaCoverEffectiveSubgroup hq e).index =
      (modularLambdaLiftStabilizer hq e).index := by
  rw [index_modularLambdaLiftStabilizer_eq_natCard_fiber hq e,
    natCard_lambdaCoverFiber_eq_index_effective hq e]

/-- **Reverse finite-cover classification, based form.** Every connected finite cover of the
punctured lambda line is isomorphic over the base to the quotient by a finite-index subgroup of
the effective level-two group. The isomorphism sends the orbit of `i` to the chosen point `e`,
and its subgroup index is the exact number of sheets. -/
theorem finiteConnectedCover_exists_effectiveSubgroup_homeomorph_over
    [ConnectedSpace E] (hq : IsFiniteCover q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃ H : Subgroup GammaTwoPSL,
      Finite (GammaTwoPSL ⧸ H) ∧
      H.index = Nat.card (q ⁻¹' {lambdaPuncturedBasePoint}) ∧
      ∃ Φ : orbitRel.Quotient H ℍ ≃ₜ E,
        (∀ z, q (Φ z) = gammaTwoEffectiveSubgroupCoverMap H z) ∧
          Φ (Quotient.mk (orbitRel H ℍ) UpperHalfPlane.I) = (e : E) := by
  have : LocallyPathConnectedSpace ThricePuncturedSphere.opens :=
    ThricePuncturedSphere.opens.isOpen.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E := hq.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  let : PathConnectedSpace E := PathConnectedSpace.of_locallyPathConnectedSpace
  let H := modularLambdaLiftStabilizer hq.isCoveringMap e
  refine ⟨H, finite_quotient_modularLambdaLiftStabilizer hq e,
    index_modularLambdaLiftStabilizer_eq_natCard_fiber hq.isCoveringMap e,
    modularLambdaStabilizerQuotientHomeomorph hq.isCoveringMap e, ?_, ?_⟩
  · exact modularLambdaStabilizerQuotientHomeomorph_over_effectiveSubgroupCover
      hq.isCoveringMap e
  · rw [modularLambdaStabilizerQuotientHomeomorph_mk, modularLambdaLift_I]

/-- **Reverse finite analytic-cover classification.** Every connected finite analytic unramified
cover is biholomorphic over the lambda line to the quotient by its recovered finite-index
effective level-two subgroup. -/
theorem finiteConnectedAnalyticCover_exists_effectiveSubgroup_biholomorph_over
    [ConnectedSpace E] [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) 1 E]
    (hq : IsFiniteCover q)
    (hqAnalytic : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 q) :
    ∃ H : Subgroup GammaTwoPSL, Finite (GammaTwoPSL ⧸ H) ∧
      H.index = Nat.card (q ⁻¹' {lambdaPuncturedBasePoint}) ∧
      ∃ Φ : orbitRel.Quotient (H.map GammaTwoPSL.subtype) ℍ
          ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ E,
        ∀ z, q (Φ z) =
          gammaTwoSubgroupCoverMap (Subgroup.map_subtype_le H) z := by
  let : LocallyPathConnectedSpace E :=
    ChartedSpace.locallyPathConnectedSpace (H := ℂ) (M := E)
  let : PathConnectedSpace E := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := hq.surjective lambdaPuncturedBasePoint
  let e : q ⁻¹' {lambdaPuncturedBasePoint} := ⟨e₀, by simpa using he₀⟩
  let H := modularLambdaLiftStabilizer hq.isCoveringMap e
  exact ⟨H, finite_quotient_modularLambdaLiftStabilizer hq e,
    index_modularLambdaLiftStabilizer_eq_natCard_fiber hq.isCoveringMap e,
    modularLambdaPSLStabilizerQuotientBiholomorph hq.isCoveringMap e hqAnalytic,
    modularLambdaPSLStabilizerQuotientHomeomorph_over hq.isCoveringMap e⟩

end LambdaCover

end TauCeti.ModularForm

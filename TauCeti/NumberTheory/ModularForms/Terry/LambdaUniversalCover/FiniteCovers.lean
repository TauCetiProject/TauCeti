/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.LambdaUniversalCover
public import TauCeti.Topology.Homotopy.Monodromy.Basic
public import TauCeti.Topology.Homotopy.Monodromy.Full
public import TauCeti.Topology.Covering.Quotient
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
open scoped ContDiff Manifold MatrixGroups
namespace TauCeti.ModularForm
section RecoveredFundamentalSubgroup
variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
  {q : E → X} {x : X}
/-- The based subgroup recovered from a connected covering map by monodromy. -/
def recoveredFundamentalSubgroup (hq : IsCoveringMap q) (e : q ⁻¹' {x}) :
    Subgroup (FundamentalGroup X x) :=
  (FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ e.property).range
/-- The fibre of a connected cover is the coset space of its recovered based subgroup. -/
def coveringFiberEquivRecoveredCosets [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {x}) :
    q ⁻¹' {x} ≃ FundamentalGroup X x ⧸ recoveredFundamentalSubgroup hq e :=
  hq.fiberEquivQuotientRange e
/-- The exact sheet number of a connected cover is the index of its recovered subgroup. -/
theorem natCard_coveringFiber_eq_index_recoveredFundamentalSubgroup
    [PathConnectedSpace E] (hq : IsCoveringMap q) (e : q ⁻¹' {x}) :
    Nat.card (q ⁻¹' {x}) = (recoveredFundamentalSubgroup hq e).index :=
  hq.card_fiber_eq_index e
/-- Changing the point above the basepoint conjugates the recovered subgroup.  Thus an unpointed
connected cover determines a conjugacy class, rather than a distinguished subgroup. -/
theorem exists_recoveredFundamentalSubgroup_eq_map_conj
    [PathConnectedSpace E] (hq : IsCoveringMap q) (e e' : q ⁻¹' {x}) :
    ∃ γ : FundamentalGroup X x,
      recoveredFundamentalSubgroup hq e' =
        (recoveredFundamentalSubgroup hq e).map (MulAut.conj γ).toMonoidHom :=
  hq.exists_range_eq_map_conj e e'
/-- The recovered subgroup is the stabilizer of the chosen point for native monodromy. -/
theorem monodromyStabilizer_eq_recoveredFundamentalSubgroup
    (hq : IsCoveringMap q) (e : q ⁻¹' {x}) :
    letI := hq.fundamentalGroupMulAction x
    MulAction.stabilizer (FundamentalGroup X x) e = recoveredFundamentalSubgroup hq e :=
  hq.stabilizer_eq_range e
end RecoveredFundamentalSubgroup
/-! ### Transport to the effective level-two group -/
/-- The preferred point `i` of the upper half-plane. -/
abbrev lambdaUpperHalfPlaneBasePoint : ℍ := ⟨Complex.I, by simp⟩
/-- The preferred basepoint of the twice-punctured lambda line, namely `λ(i) = 1 / 2`. -/
abbrev lambdaPuncturedBasePoint : LambdaPuncturedPlane :=
  modularLambdaToPuncturedPlane lambdaUpperHalfPlaneBasePoint
/-- We turn a right action, encoded as an action of the opposite group, into the corresponding
left-action convention by inversion.  Writing this equivalence explicitly prevents the subgroup
transport from silently dropping the opposite convention in `fundamentalGroupEquiv`. -/
def oppositeInverseMulEquiv (G : Type*) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun g := g.unop⁻¹
  invFun g := MulOpposite.op g⁻¹
  left_inv g := by simp
  right_inv g := by simp
  map_mul' g h := by simp
@[simp] private theorem oppositeInverseMulEquiv_apply_inv
    {G : Type*} [Group G] (g : Gᵐᵒᵖ) : ((oppositeInverseMulEquiv G) g)⁻¹ = g.unop := by
  change (g.unop⁻¹)⁻¹ = g.unop
  exact inv_inv _
/-- The fundamental group of the lambda line at `λ(i)` is the effective level-two deck group.
The native quotient-cover equivalence lands in the opposite group; `oppositeInverseMulEquiv`
records the required inversion convention. -/
def modularLambdaFundamentalGroupEquivEffective :
    FundamentalGroup LambdaPuncturedPlane lambdaPuncturedBasePoint ≃* GammaTwoEffective :=
  (isQuotientCoveringMap_modularLambdaToPuncturedPlane.fundamentalGroupEquiv
      ⟨lambdaUpperHalfPlaneBasePoint, rfl⟩).trans
    (oppositeInverseMulEquiv GammaTwoEffective)
/-- The explicit endpoint formula for the opposite/inversion convention: the lift of a loop
ends at the inverse of its transported effective deck transformation applied to `i`. -/
theorem modularLambdaFundamentalGroupEquivEffective_inv_smul_I
    (γ : FundamentalGroup LambdaPuncturedPlane lambdaPuncturedBasePoint) :
    (modularLambdaFundamentalGroupEquivEffective γ)⁻¹ •
        (lambdaUpperHalfPlaneBasePoint : ℍ) =
      ((isCoveringMap_modularLambdaToPuncturedPlane.monodromy γ.toPath
        ⟨lambdaUpperHalfPlaneBasePoint, rfl⟩ :
          modularLambdaToPuncturedPlane ⁻¹' {lambdaPuncturedBasePoint}) : ℍ) := by
  have hγ :
      (isQuotientCoveringMap_modularLambdaToPuncturedPlane.fundamentalGroupEquiv
        ⟨lambdaUpperHalfPlaneBasePoint, rfl⟩) γ =
        isQuotientCoveringMap_modularLambdaToPuncturedPlane.fundamentalGroupToMulOpposite
          ⟨lambdaUpperHalfPlaneBasePoint, rfl⟩ γ := rfl
  rw [show modularLambdaFundamentalGroupEquivEffective γ =
      (oppositeInverseMulEquiv GammaTwoEffective)
        ((isQuotientCoveringMap_modularLambdaToPuncturedPlane.fundamentalGroupEquiv
          ⟨lambdaUpperHalfPlaneBasePoint, rfl⟩) γ) from rfl, hγ]
  rw [oppositeInverseMulEquiv_apply_inv]
  exact IsQuotientCoveringMap.unop_fundamentalGroupToMulOpposite_smul
    (hp := isQuotientCoveringMap_modularLambdaToPuncturedPlane)
    (e := ⟨lambdaUpperHalfPlaneBasePoint, rfl⟩) (γ := γ)
/-! ### Quotient covers by subgroups of the effective deck group -/
/-- Inclusion identifies an effective subgroup with its image in `PSL(2, ℝ)`. -/
private def effectiveSubgroupToPSLImageHom (H : Subgroup GammaTwoEffective) :
    H →* H.map GammaTwoEffective.subtype where
  toFun h := ⟨(h : GammaTwoEffective), ⟨h, h.property, rfl⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
private theorem effectiveSubgroupToPSLImageHom_bijective
    (H : Subgroup GammaTwoEffective) :
    Function.Bijective (effectiveSubgroupToPSLImageHom H) := by
  constructor
  · intro a b hab
    apply Subtype.ext
    exact Subtype.ext <| congrArg
      (fun y : H.map GammaTwoEffective.subtype ↦ (y : PSL(2, ℝ))) hab
  · intro y
    obtain ⟨g, hg, hgy⟩ := y.property
    refine ⟨⟨g, hg⟩, ?_⟩
    apply Subtype.ext
    exact hgy
/-- The effective subgroup and its `PSL(2, ℝ)` image are canonically isomorphic. -/
def effectiveSubgroupEquivPSLImage (H : Subgroup GammaTwoEffective) :
    H ≃* H.map GammaTwoEffective.subtype :=
  MulEquiv.ofBijective (effectiveSubgroupToPSLImageHom H)
    (effectiveSubgroupToPSLImageHom_bijective H)
theorem effectiveSubgroupPSLImage_le (H : Subgroup GammaTwoEffective) :
    H.map GammaTwoEffective.subtype ≤ GammaTwoEffective := by
  rintro g ⟨h, hh, rfl⟩
  exact h.property
private noncomputable instance (H : Subgroup GammaTwoEffective) :
    DiscreteTopology (H.map GammaTwoEffective.subtype) :=
  DiscreteTopology.of_subset (inferInstance : DiscreteTopology GammaTwoEffective)
    (effectiveSubgroupPSLImage_le H)
/-- Taking the subgroup of `GammaTwoEffective` underlying the `PSL(2, ℝ)` image returns the
original effective subgroup. -/
theorem effectiveSubgroupPSLImage_subgroupOf (H : Subgroup GammaTwoEffective) :
    (H.map GammaTwoEffective.subtype).subgroupOf GammaTwoEffective = H := by
  ext g
  simp [Subgroup.mem_subgroupOf]
/-- The normalizer quotient used by the compactified `PSL(2, ℝ)` cover is canonically the
normalizer quotient of the original effective subgroup. -/
def gammaTwoFiniteCoverDeckGroupPSLImageEquiv (H : Subgroup GammaTwoEffective) :
    gammaTwoFiniteCoverDeckGroup (effectiveSubgroupPSLImage_le H) ≃*
      H.normalizerQuotient :=
  Subgroup.normalizerQuotientCongr (effectiveSubgroupPSLImage_subgroupOf H)
/-- The nested-subgroup quotient and the quotient by its `PSL(2, ℝ)` image have the same
underlying orbit space. -/
def effectiveSubgroupOrbitEquivPSLImage (H : Subgroup GammaTwoEffective) :
    orbitRel.Quotient H ℍ ≃ orbitRel.Quotient (H.map GammaTwoEffective.subtype) ℍ :=
  MulAction.orbitRelQuotientCongr (effectiveSubgroupEquivPSLImage H) (Equiv.refl ℍ)
    fun _ _ ↦ rfl
/-- The preceding orbit-space equivalence is a homeomorphism. -/
def effectiveSubgroupOrbitHomeomorphPSLImage (H : Subgroup GammaTwoEffective) :
    orbitRel.Quotient H ℍ ≃ₜ orbitRel.Quotient (H.map GammaTwoEffective.subtype) ℍ where
  toEquiv := effectiveSubgroupOrbitEquivPSLImage H
  continuous_toFun := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    have hcomp :
        (effectiveSubgroupOrbitEquivPSLImage H).toFun ∘
          (@Quot.mk ℍ (orbitRel H ℍ)) =
        (@Quot.mk ℍ (orbitRel (H.map GammaTwoEffective.subtype) ℍ)) := by
      funext u
      exact MulAction.orbitRelQuotientCongr_mk _ _ _ u
    exact hcomp.symm ▸ continuous_quot_mk
  continuous_invFun := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    have hcomp :
        (effectiveSubgroupOrbitEquivPSLImage H).invFun ∘
          (@Quot.mk ℍ (orbitRel (H.map GammaTwoEffective.subtype) ℍ)) =
        (@Quot.mk ℍ (orbitRel H ℍ)) := by
      funext u
      exact MulAction.orbitRelQuotientCongr_symm_mk _ _ _ u
    exact hcomp.symm ▸ continuous_quot_mk
@[simp]
theorem effectiveSubgroupOrbitHomeomorphPSLImage_mk
    (H : Subgroup GammaTwoEffective) (u : ℍ) :
    effectiveSubgroupOrbitHomeomorphPSLImage H (Quotient.mk (orbitRel H ℍ) u) =
      Quotient.mk (orbitRel (H.map GammaTwoEffective.subtype) ℍ) u :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ u
/-- The open lambda-line cover attached to a subgroup of the effective level-two group. -/
def gammaTwoSubgroupCoverMap {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoEffective) :
    orbitRel.Quotient Δ ℍ → LambdaPuncturedPlane :=
  modularLambdaQuotientHomeomorph ∘
    Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ) h)
@[simp]
theorem gammaTwoSubgroupCoverMap_apply {Δ : Subgroup PSL(2, ℝ)}
    (h : Δ ≤ GammaTwoEffective) (q : orbitRel.Quotient Δ ℍ) :
    gammaTwoSubgroupCoverMap h q = modularLambdaQuotientHomeomorph
      (Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := ℍ) h) q) :=
  by simp [gammaTwoSubgroupCoverMap]
/-- Pulling the subgroup cover back to `ℍ` gives native lambda. -/
theorem gammaTwoSubgroupCoverMap_comp_quotientMk
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoEffective) :
    gammaTwoSubgroupCoverMap h ∘ Quotient.mk (orbitRel Δ ℍ) =
      modularLambdaToPuncturedPlane := by
  funext τ
  simp [gammaTwoSubgroupCoverMap, modularLambdaOnGammaTwoQuotient_mk]
/-- Every subgroup of the effective deck group gives an actual covering of the lambda line. -/
theorem isCoveringMap_gammaTwoSubgroupCoverMap
    {Δ : Subgroup PSL(2, ℝ)} (h : Δ ≤ GammaTwoEffective) :
    IsCoveringMap (gammaTwoSubgroupCoverMap h) := by
  letI : DiscreteTopology Δ := DiscreteTopology.of_subset
    (inferInstance : DiscreteTopology GammaTwoEffective) h
  letI : IsCancelSMul Δ ℍ := {
    left_cancel' a b c hab := by
      exact IsCancelSMul.left_cancel
        (⟨a, h a.property⟩ : GammaTwoEffective) b c hab
    right_cancel' a b c hab := by
      apply Subtype.ext
      exact congrArg (fun g : GammaTwoEffective ↦ (g : PSL(2, ℝ))) <|
        IsCancelSMul.right_cancel
        (⟨a, h a.property⟩ : GammaTwoEffective)
        (⟨b, h b.property⟩ : GammaTwoEffective) c hab
  }
  let e : Δ ≃* Δ.subgroupOf GammaTwoEffective := {
    toFun g := ⟨⟨g, h g.property⟩, g.property⟩
    invFun g := ⟨(g : GammaTwoEffective), g.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl
  }
  have hqΔ : IsQuotientCoveringMap (Quotient.mk (orbitRel Δ ℍ)) Δ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Δ) (E := ℍ)
  have hqH : IsQuotientCoveringMap (Quotient.mk (orbitRel Δ ℍ))
      (Δ.subgroupOf GammaTwoEffective) :=
    hqΔ.of_smul_eq e fun {_ _} ↦ rfl
  apply isQuotientCoveringMap_modularLambdaToPuncturedPlane.isCoveringMap_of_comp
    hqH
  exact gammaTwoSubgroupCoverMap_comp_quotientMk h
/-- The standard lambda-line cover attached directly to a subgroup of the effective deck group. -/
def gammaTwoEffectiveSubgroupCoverMap (H : Subgroup GammaTwoEffective) :
    orbitRel.Quotient H ℍ → LambdaPuncturedPlane :=
  MulAction.orbitRelQuotientLift modularLambdaToPuncturedPlane fun g τ ↦
    modularLambdaToPuncturedPlane_smul (g : GammaTwoEffective) τ
@[simp]
theorem gammaTwoEffectiveSubgroupCoverMap_mk (H : Subgroup GammaTwoEffective) (τ : ℍ) :
    gammaTwoEffectiveSubgroupCoverMap H (Quotient.mk (orbitRel H ℍ) τ) =
      modularLambdaToPuncturedPlane τ :=
  MulAction.orbitRelQuotientLift_mk τ
theorem gammaTwoEffectiveSubgroupCoverMap_comp_quotientMk
    (H : Subgroup GammaTwoEffective) :
    gammaTwoEffectiveSubgroupCoverMap H ∘ Quotient.mk (orbitRel H ℍ) =
      modularLambdaToPuncturedPlane :=
  MulAction.orbitRelQuotientLift_comp_mk
/-- Passing to the image in `PSL(2, ℝ)` does not change the associated lambda-line cover. -/
theorem gammaTwoEffectiveSubgroupCoverMap_eq_PSLImageCoverMap
    (H : Subgroup GammaTwoEffective) :
    gammaTwoEffectiveSubgroupCoverMap H =
      gammaTwoSubgroupCoverMap (effectiveSubgroupPSLImage_le H) ∘
        effectiveSubgroupOrbitHomeomorphPSLImage H := by
  funext z
  refine Quotient.inductionOn z ?_
  intro u
  simp only [Function.comp_apply]
  rw [gammaTwoEffectiveSubgroupCoverMap_mk,
    effectiveSubgroupOrbitHomeomorphPSLImage_mk]
  exact (congrFun
    (gammaTwoSubgroupCoverMap_comp_quotientMk (effectiveSubgroupPSLImage_le H)) u).symm
/-- Every effective subgroup gives the corresponding intermediate covering of the lambda line. -/
theorem isCoveringMap_gammaTwoEffectiveSubgroupCoverMap (H : Subgroup GammaTwoEffective) :
    IsCoveringMap (gammaTwoEffectiveSubgroupCoverMap H) := by
  apply isQuotientCoveringMap_modularLambdaToPuncturedPlane.isCoveringMap_of_comp
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := H) (E := ℍ))
  exact gammaTwoEffectiveSubgroupCoverMap_comp_quotientMk H
/-- The effective-subgroup cover is onto. -/
theorem gammaTwoEffectiveSubgroupCoverMap_surjective (H : Subgroup GammaTwoEffective) :
    Function.Surjective (gammaTwoEffectiveSubgroupCoverMap H) := by
  intro z
  obtain ⟨τ, hτ⟩ := modularLambdaToPuncturedPlane_surjective z
  exact ⟨Quotient.mk (orbitRel H ℍ) τ, by simpa using hτ⟩
theorem isCoveringMap_gammaTwoEffectiveSubgroupPSLImageCoverMap
    (H : Subgroup GammaTwoEffective) :
    IsCoveringMap (gammaTwoSubgroupCoverMap (effectiveSubgroupPSLImage_le H)) :=
  isCoveringMap_gammaTwoSubgroupCoverMap (effectiveSubgroupPSLImage_le H)
theorem mdifferentiable_gammaTwoEffectiveSubgroupPSLImageCoverMap
    (H : Subgroup GammaTwoEffective) :
    letI : DiscreteTopology (H.map GammaTwoEffective.subtype) :=
      DiscreteTopology.of_subset (inferInstance : DiscreteTopology GammaTwoEffective)
        (effectiveSubgroupPSLImage_le H)
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (gammaTwoSubgroupCoverMap (effectiveSubgroupPSLImage_le H)) := by
  intro z
  induction z using Quotient.inductionOn with
  | h τ =>
      apply Subgroup.mdifferentiableAt_of_eventually_mdifferentiableAt_comp_quotientMk
        (Γ := H.map GammaTwoEffective.subtype)
      exact Filter.Eventually.of_forall fun w ↦ by
        change MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (gammaTwoSubgroupCoverMap (effectiveSubgroupPSLImage_le H) ∘
            Quotient.mk (orbitRel (H.map GammaTwoEffective.subtype) ℍ)) w
        rw [gammaTwoSubgroupCoverMap_comp_quotientMk]
        exact mdifferentiable_modularLambdaToPuncturedPlane w
/-- Standard finite-index subgroup covers are analytically unramified. -/
theorem isLocalDiffeomorph_gammaTwoEffectiveSubgroupPSLImageCoverMap
    (H : Subgroup GammaTwoEffective) :
    letI : DiscreteTopology (H.map GammaTwoEffective.subtype) :=
      DiscreteTopology.of_subset (inferInstance : DiscreteTopology GammaTwoEffective)
        (effectiveSubgroupPSLImage_le H)
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1
      (gammaTwoSubgroupCoverMap (effectiveSubgroupPSLImage_le H)) := fun z ↦ by
  let hf := mdifferentiable_gammaTwoEffectiveSubgroupPSLImageCoverMap H
  apply (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff_isLocalDiffeomorphAt
    (.of_forall fun y ↦ hf y)).1
  apply (TauCeti.RiemannSurface.localMultiplicity_eq_one_iff
    (.of_forall fun y ↦ hf y)).2
  let hloc := (isCoveringMap_gammaTwoEffectiveSubgroupPSLImageCoverMap H).isLocalHomeomorph
  exact ⟨(hloc.localInverseAt z).target,
    (hloc.localInverseAt z).open_target.mem_nhds hloc.self_mem_localInverseAt_target,
    hloc.injOn_localInverseAt_target⟩
/-- Native lambda bundled as a continuous map, for the universal lifting API. -/
def modularLambdaContinuousMap : C(ℍ, LambdaPuncturedPlane) :=
  ⟨modularLambdaToPuncturedPlane,
    isCoveringMap_modularLambdaToPuncturedPlane.continuous⟩
/-! ### The canonical normalizer-quotient deck action -/
/-- The canonical action of `N(H) / H` on the standard effective-subgroup cover. -/
def gammaTwoEffectiveSubgroupDeckPermHom (H : Subgroup GammaTwoEffective) :
    H.normalizerQuotient →* Equiv.Perm (orbitRel.Quotient H ℍ) :=
  MulAction.normalizerQuotientOrbitRelQuotientPermHom (X := ℍ) H
@[simp]
theorem gammaTwoEffectiveSubgroupDeckPermHom_mk_apply
    (H : Subgroup GammaTwoEffective)
    (g : Subgroup.normalizer (H : Set GammaTwoEffective)) (τ : ℍ) :
    gammaTwoEffectiveSubgroupDeckPermHom H (g : H.normalizerQuotient)
        (Quotient.mk'' τ) =
      Quotient.mk'' ((g : GammaTwoEffective) • τ) :=
  MulAction.normalizerQuotientOrbitRelQuotientPermHom_mk_apply H g τ
/-- Every element of the canonical normalizer-quotient action lies over the identity of the
lambda line. -/
theorem gammaTwoEffectiveSubgroupDeckPermHom_over
    (H : Subgroup GammaTwoEffective) (a : H.normalizerQuotient) :
    gammaTwoEffectiveSubgroupCoverMap H ∘
        gammaTwoEffectiveSubgroupDeckPermHom H a =
      gammaTwoEffectiveSubgroupCoverMap H := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  funext z
  refine Quotient.inductionOn z ?_
  intro τ
  simp only [Function.comp_apply]
  rw [gammaTwoEffectiveSubgroupDeckPermHom_mk_apply]
  rw [gammaTwoEffectiveSubgroupCoverMap_mk, gammaTwoEffectiveSubgroupCoverMap_mk]
  exact modularLambdaToPuncturedPlane_smul (g : GammaTwoEffective) τ
/-- The canonical normalizer-quotient permutations are continuous. -/
theorem continuous_gammaTwoEffectiveSubgroupDeckPermHom
    (H : Subgroup GammaTwoEffective) (a : H.normalizerQuotient) :
    Continuous (gammaTwoEffectiveSubgroupDeckPermHom H a) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  have hg : Continuous (fun x : ℍ ↦ (g : GammaTwoEffective) • x) :=
    continuous_const_smul (g : GammaTwoEffective)
  convert continuous_quotient_mk'.comp hg using 1
  funext x
  exact gammaTwoEffectiveSubgroupDeckPermHom_mk_apply H g x
/-- The normalizer quotient acts faithfully on the standard cover.  This is the injective half
of the deck-group identification; surjectivity onto all deck automorphisms is proved separately
from monodromy fullness. -/
theorem gammaTwoEffectiveSubgroupDeckPermHom_injective
    (H : Subgroup GammaTwoEffective) :
    Function.Injective (gammaTwoEffectiveSubgroupDeckPermHom H) := by
  intro a b hab
  letI := MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := ℍ) H
  let τ₀ : ℍ := lambdaUpperHalfPlaneBasePoint
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective b
  have hsmul : (g : H.normalizerQuotient) •
        (Quotient.mk'' τ₀ : orbitRel.Quotient H ℍ) =
      (k : H.normalizerQuotient) • (Quotient.mk'' τ₀ : orbitRel.Quotient H ℍ) := by
    calc
      (g : H.normalizerQuotient) • (Quotient.mk'' τ₀ : orbitRel.Quotient H ℍ) =
          gammaTwoEffectiveSubgroupDeckPermHom H (g : H.normalizerQuotient)
            (Quotient.mk'' τ₀) := by
              rw [MulAction.normalizerQuotientOrbitRelQuotient_smul_mk,
                gammaTwoEffectiveSubgroupDeckPermHom_mk_apply]
      _ = gammaTwoEffectiveSubgroupDeckPermHom H (k : H.normalizerQuotient)
            (Quotient.mk'' τ₀) :=
              congrFun (congrArg Equiv.toFun hab) (Quotient.mk'' τ₀)
      _ = (k : H.normalizerQuotient) •
          (Quotient.mk'' τ₀ : orbitRel.Quotient H ℍ) := by
              rw [MulAction.normalizerQuotientOrbitRelQuotient_smul_mk,
                gammaTwoEffectiveSubgroupDeckPermHom_mk_apply]
  exact (MulAction.normalizerQuotientOrbitRelQuotient_smul_eq_smul_iff H
    (g : H.normalizerQuotient) (k : H.normalizerQuotient)
    (Quotient.mk'' τ₀)).mp hsmul
/-- The actual deck-transformation group of the standard effective-subgroup cover: its elements
are precisely the bicontinuous permutations lying over the identity of the lambda line. -/
def gammaTwoEffectiveSubgroupDeckGroup (H : Subgroup GammaTwoEffective) :
    Subgroup (Equiv.Perm (orbitRel.Quotient H ℍ)) where
  carrier := { f : Equiv.Perm (orbitRel.Quotient H ℍ) |
    Continuous (f : orbitRel.Quotient H ℍ → orbitRel.Quotient H ℍ) ∧
    Continuous (f.symm : orbitRel.Quotient H ℍ → orbitRel.Quotient H ℍ) ∧
      gammaTwoEffectiveSubgroupCoverMap H ∘ f = gammaTwoEffectiveSubgroupCoverMap H }
  one_mem' := ⟨continuous_id, continuous_id, rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, hfi, hfover⟩ ⟨hg, hgi, hgover⟩
    refine ⟨hf.comp hg, hgi.comp hfi, ?_⟩
    funext z
    exact (congrFun hfover (g z)).trans (congrFun hgover z)
  inv_mem' := by
    rintro f ⟨hf, hfi, hfover⟩
    refine ⟨hfi, hf, ?_⟩
    funext z
    have h := congrFun hfover (f.symm z)
    simpa using h.symm
theorem continuous_gammaTwoEffectiveSubgroupDeckPermHom_symm
    (H : Subgroup GammaTwoEffective) (a : H.normalizerQuotient) :
    Continuous (gammaTwoEffectiveSubgroupDeckPermHom H a).symm := by
  have h := continuous_gammaTwoEffectiveSubgroupDeckPermHom H a⁻¹
  have heq : (gammaTwoEffectiveSubgroupDeckPermHom H a).symm =
      gammaTwoEffectiveSubgroupDeckPermHom H a⁻¹ := by
    exact ((gammaTwoEffectiveSubgroupDeckPermHom H).map_inv a).symm
  rw [heq]
  exact h
/-- The canonical normalizer action as a homomorphism into the actual deck-transformation
group. -/
def gammaTwoEffectiveSubgroupDeckGroupHom (H : Subgroup GammaTwoEffective) :
    H.normalizerQuotient →* gammaTwoEffectiveSubgroupDeckGroup H where
  toFun a := ⟨gammaTwoEffectiveSubgroupDeckPermHom H a, ⟨
    continuous_gammaTwoEffectiveSubgroupDeckPermHom H a,
    continuous_gammaTwoEffectiveSubgroupDeckPermHom_symm H a,
    gammaTwoEffectiveSubgroupDeckPermHom_over H a⟩⟩
  map_one' := by
    apply Subtype.ext
    exact (gammaTwoEffectiveSubgroupDeckPermHom H).map_one
  map_mul' a b := by
    apply Subtype.ext
    exact (gammaTwoEffectiveSubgroupDeckPermHom H).map_mul a b
theorem gammaTwoEffectiveSubgroupDeckGroupHom_injective
    (H : Subgroup GammaTwoEffective) :
    Function.Injective (gammaTwoEffectiveSubgroupDeckGroupHom H) := by
  intro a b hab
  apply gammaTwoEffectiveSubgroupDeckPermHom_injective H
  exact congrArg Subtype.val hab
/-- Every actual deck transformation of the standard subgroup cover is induced by a normalizer
element.  The proof lifts the transformation to the universal lambda cover, identifies that lift
with translation by its value at `i`, and then uses bijectivity to obtain both normalizer
inclusions. -/
theorem gammaTwoEffectiveSubgroupDeckGroupHom_surjective
    (H : Subgroup GammaTwoEffective) :
    Function.Surjective (gammaTwoEffectiveSubgroupDeckGroupHom H) := by
  intro f
  let τ₀ : ℍ := lambdaUpperHalfPlaneBasePoint
  let z₀ : orbitRel.Quotient H ℍ := Quotient.mk'' τ₀
  let y : ℍ := Quotient.out (f.1 z₀)
  have hy : (Quotient.mk'' y : orbitRel.Quotient H ℍ) = f.1 z₀ :=
    Quotient.out_eq (f.1 z₀)
  have hbase : modularLambdaToPuncturedPlane τ₀ = modularLambdaToPuncturedPlane y := by
    calc
      modularLambdaToPuncturedPlane τ₀ = gammaTwoEffectiveSubgroupCoverMap H z₀ :=
        (gammaTwoEffectiveSubgroupCoverMap_mk H τ₀).symm
      _ = gammaTwoEffectiveSubgroupCoverMap H (f.1 z₀) :=
        (congrFun f.property.2.2 z₀).symm
      _ = gammaTwoEffectiveSubgroupCoverMap H (Quotient.mk'' y) := congrArg _ hy.symm
      _ = modularLambdaToPuncturedPlane y := gammaTwoEffectiveSubgroupCoverMap_mk H y
  obtain ⟨g, hg⟩ := modularLambda_eq_iff_gammaTwoEffective_orbit.mp
    (by simpa only [modularLambdaToPuncturedPlane_coe] using congrArg Subtype.val hbase)
  let F : C(ℍ, orbitRel.Quotient H ℍ) :=
    ⟨fun τ ↦ f.1 (Quotient.mk'' τ), f.property.1.comp continuous_quotient_mk'⟩
  let G : C(ℍ, orbitRel.Quotient H ℍ) :=
    ⟨fun τ ↦ Quotient.mk'' (g • τ),
      continuous_quotient_mk'.comp (continuous_const_smul g)⟩
  have hFbase : F τ₀ = G τ₀ := by
    change f.1 z₀ = Quotient.mk'' (g • τ₀)
    rw [← hy, hg]
  have hFcomp : gammaTwoEffectiveSubgroupCoverMap H ∘ F =
      modularLambdaToPuncturedPlane := by
    funext τ
    change gammaTwoEffectiveSubgroupCoverMap H (f.1 (Quotient.mk'' τ)) =
      modularLambdaToPuncturedPlane τ
    exact (congrFun f.property.2.2 (Quotient.mk'' τ)).trans
      (gammaTwoEffectiveSubgroupCoverMap_mk H τ)
  have hGcomp : gammaTwoEffectiveSubgroupCoverMap H ∘ G =
      modularLambdaToPuncturedPlane := by
    funext τ
    change gammaTwoEffectiveSubgroupCoverMap H (Quotient.mk'' (g • τ)) =
      modularLambdaToPuncturedPlane τ
    exact (gammaTwoEffectiveSubgroupCoverMap_mk H (g • τ)).trans
      (modularLambdaToPuncturedPlane_smul g τ)
  have hFG : F = G := by
    have hstart : gammaTwoEffectiveSubgroupCoverMap H (F τ₀) =
        modularLambdaContinuousMap τ₀ := by
      simpa [modularLambdaContinuousMap] using congrFun hFcomp τ₀
    exact (isCoveringMap_gammaTwoEffectiveSubgroupCoverMap H
      |>.existsUnique_continuousMap_lifts modularLambdaContinuousMap τ₀ (F τ₀) hstart).unique
        ⟨rfl, by simpa [modularLambdaContinuousMap] using hFcomp⟩
        ⟨hFbase.symm, by simpa [modularLambdaContinuousMap] using hGcomp⟩
  have hformula (τ : ℍ) :
      f.1 (Quotient.mk'' τ : orbitRel.Quotient H ℍ) = Quotient.mk'' (g • τ) :=
    congrArg (fun K : C(ℍ, orbitRel.Quotient H ℍ) ↦ K τ) hFG
  have hforward (h : GammaTwoEffective) (hh : h ∈ H) : g * h * g⁻¹ ∈ H := by
    have horbit :
        (Quotient.mk'' (h • (g⁻¹ • τ₀)) : orbitRel.Quotient H ℍ) =
          Quotient.mk'' (g⁻¹ • τ₀) :=
      (MulAction.orbitRelQuotient_smul_eq_base_iff H h (g⁻¹ • τ₀)).mpr hh
    have happ := congrArg f.1 horbit
    rw [hformula, hformula] at happ
    have hquot :
        (Quotient.mk'' ((g * h * g⁻¹) • τ₀) : orbitRel.Quotient H ℍ) =
          Quotient.mk'' τ₀ := by
      simpa [mul_smul] using happ
    exact (MulAction.orbitRelQuotient_smul_eq_base_iff H (g * h * g⁻¹) τ₀).mp hquot
  have hbackward (h : GammaTwoEffective) (hh : h ∈ H) : g⁻¹ * h * g ∈ H := by
    have horbit :
        (Quotient.mk'' (h • (g • τ₀)) : orbitRel.Quotient H ℍ) =
          Quotient.mk'' (g • τ₀) :=
      (MulAction.orbitRelQuotient_smul_eq_base_iff H h (g • τ₀)).mpr hh
    have happ :
        f.1 (Quotient.mk'' ((g⁻¹ * h * g) • τ₀) : orbitRel.Quotient H ℍ) =
          f.1 (Quotient.mk'' τ₀) := by
      rw [hformula, hformula]
      simpa [mul_smul] using horbit
    have hquot := f.1.injective happ
    exact (MulAction.orbitRelQuotient_smul_eq_base_iff H (g⁻¹ * h * g) τ₀).mp hquot
  have hgnorm : g ∈ Subgroup.normalizer (H : Set GammaTwoEffective) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · exact hforward h
    · intro hh
      have := hbackward (g * h * g⁻¹) hh
      simpa [mul_assoc] using this
  let ng : Subgroup.normalizer (H : Set GammaTwoEffective) := ⟨g, hgnorm⟩
  refine ⟨(ng : H.normalizerQuotient), ?_⟩
  apply Subtype.ext
  ext z
  refine Quotient.inductionOn z ?_
  intro τ
  change gammaTwoEffectiveSubgroupDeckPermHom H (ng : H.normalizerQuotient)
      (Quotient.mk'' τ) = f.1 (Quotient.mk'' τ)
  rw [gammaTwoEffectiveSubgroupDeckPermHom_mk_apply]
  exact (hformula τ).symm
/-- The exact deck group of the standard connected subgroup cover is its normalizer quotient. -/
def gammaTwoEffectiveSubgroupDeckGroupEquiv (H : Subgroup GammaTwoEffective) :
    H.normalizerQuotient ≃* gammaTwoEffectiveSubgroupDeckGroup H :=
  MulEquiv.ofBijective (gammaTwoEffectiveSubgroupDeckGroupHom H)
    ⟨gammaTwoEffectiveSubgroupDeckGroupHom_injective H,
      gammaTwoEffectiveSubgroupDeckGroupHom_surjective H⟩
/-- The actual deck-transformation group of the index-one cover is trivial, not only its
normalizer-quotient presentation. -/
theorem gammaTwoEffectiveSubgroupDeckGroup_top_subsingleton :
    Subsingleton
      (gammaTwoEffectiveSubgroupDeckGroup (⊤ : Subgroup GammaTwoEffective)) := by
  constructor
  intro a b
  apply (gammaTwoEffectiveSubgroupDeckGroupEquiv
    (⊤ : Subgroup GammaTwoEffective)).symm.injective
  induction ((gammaTwoEffectiveSubgroupDeckGroupEquiv
    (⊤ : Subgroup GammaTwoEffective)).symm a) using QuotientGroup.induction_on with
  | _ a =>
      induction ((gammaTwoEffectiveSubgroupDeckGroupEquiv
        (⊤ : Subgroup GammaTwoEffective)).symm b) using QuotientGroup.induction_on with
      | _ b =>
          apply QuotientGroup.eq_iff_div_mem.mpr
          simp
section LambdaCover
variable {E : Type*} [TopologicalSpace E]
  {q : E → LambdaPuncturedPlane}
/-- The actual effective level-two subgroup recovered from a based connected cover of the lambda
line. -/
def lambdaCoverEffectiveSubgroup (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) : Subgroup GammaTwoEffective :=
  (recoveredFundamentalSubgroup hq e).map modularLambdaFundamentalGroupEquivEffective
/-- The same recovered subgroup, embedded in `PSL(2, ℝ)` so that it can act on the upper
half-plane through the native Fuchsian-group quotient API. -/
def lambdaCoverPSLSubgroup (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) : Subgroup PSL(2, ℝ) :=
  (lambdaCoverEffectiveSubgroup hq e).map GammaTwoEffective.subtype
theorem lambdaCoverPSLSubgroup_le (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    lambdaCoverPSLSubgroup hq e ≤ GammaTwoEffective := by
  rintro g ⟨γ, hγ, rfl⟩
  exact γ.property
/-- The untransported subgroup has exact index equal to the sheet number.  This is kept alongside
the transported subgroup so that the later `MulEquiv` index invariance proof is transparent. -/
theorem natCard_lambdaCoverFiber_eq_index_recovered
    [PathConnectedSpace E] (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Nat.card (q ⁻¹' {lambdaPuncturedBasePoint}) =
      (recoveredFundamentalSubgroup hq e).index :=
  natCard_coveringFiber_eq_index_recoveredFundamentalSubgroup hq e
/-- The actual sheet number is also the index of the transported effective level-two subgroup. -/
theorem natCard_lambdaCoverFiber_eq_index_effective
    [PathConnectedSpace E] (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Nat.card (q ⁻¹' {lambdaPuncturedBasePoint}) =
      (lambdaCoverEffectiveSubgroup hq e).index := by
  rw [natCard_lambdaCoverFiber_eq_index_recovered hq e,
    lambdaCoverEffectiveSubgroup]
  exact (Subgroup.index_map_equiv _ modularLambdaFundamentalGroupEquivEffective).symm
/-- Changing the chosen point above `λ(i)` changes the recovered fundamental subgroup only by
conjugacy.  Transporting this equality gives the corresponding unpointed conjugacy statement in
`GammaTwoEffective`. -/
theorem exists_recoveredLambdaFundamentalSubgroup_eq_map_conj
    [PathConnectedSpace E] (hq : IsCoveringMap q)
    (e e' : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃ γ : FundamentalGroup LambdaPuncturedPlane lambdaPuncturedBasePoint,
      recoveredFundamentalSubgroup hq e' =
        (recoveredFundamentalSubgroup hq e).map (MulAut.conj γ).toMonoidHom :=
  exists_recoveredFundamentalSubgroup_eq_map_conj hq e e'
/-- After transport across the explicit opposite/inversion equivalence, changing the chosen point
over `λ(i)` conjugates the effective level-two subgroup.  This is the precise unpointed-cover
ambiguity on the `GammaTwoEffective` side. -/
theorem exists_lambdaCoverEffectiveSubgroup_eq_map_conj
    [PathConnectedSpace E] (hq : IsCoveringMap q)
    (e e' : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃ g : GammaTwoEffective,
      lambdaCoverEffectiveSubgroup hq e' =
        (lambdaCoverEffectiveSubgroup hq e).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨γ, hγ⟩ := exists_recoveredLambdaFundamentalSubgroup_eq_map_conj hq e e'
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
    (fun φ ↦ (recoveredFundamentalSubgroup hq e).map φ) hcomm
/-- The lambda universal cover lifts uniquely through every cover once a point over `λ(i)` is
chosen.  This is the map `ℍ → E` used to compare the given cover with the subgroup quotient. -/
theorem existsUnique_modularLambdaLift
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃! F : C(ℍ, E),
      F lambdaUpperHalfPlaneBasePoint = e ∧ q ∘ F = modularLambdaToPuncturedPlane := by
  have he : q e = modularLambdaContinuousMap lambdaUpperHalfPlaneBasePoint := by
    have he₀ : q e = lambdaPuncturedBasePoint := Set.mem_singleton_iff.mp e.property
    change q e = modularLambdaToPuncturedPlane _
    rw [he₀]
  simpa [modularLambdaContinuousMap] using
    hq.existsUnique_continuousMap_lifts modularLambdaContinuousMap
      lambdaUpperHalfPlaneBasePoint e he
/-- The distinguished lift of native lambda through a based cover. -/
def modularLambdaLift (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) : C(ℍ, E) :=
  Classical.choose (existsUnique_modularLambdaLift hq e).exists
@[simp]
theorem modularLambdaLift_I (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    modularLambdaLift hq e lambdaUpperHalfPlaneBasePoint = e :=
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
    (γ : FundamentalGroup LambdaPuncturedPlane lambdaPuncturedBasePoint) :
    modularLambdaLift hq e
        ((modularLambdaFundamentalGroupEquivEffective γ)⁻¹ • lambdaUpperHalfPlaneBasePoint) =
      hq.monodromy γ.toPath e := by
  let F : C(ℍ, E) := modularLambdaLift hq e
  let hp : IsCoveringMap modularLambdaToPuncturedPlane :=
    isCoveringMap_modularLambdaToPuncturedPlane
  let i : modularLambdaToPuncturedPlane ⁻¹' {lambdaPuncturedBasePoint} :=
    ⟨lambdaUpperHalfPlaneBasePoint, rfl⟩
  have hF : q ∘ F = modularLambdaToPuncturedPlane := modularLambdaLift_comp hq e
  have hmono := hp.fiberMap_monodromy hq F hF γ.toPath i
  have hi : Function.fiberMap F hF lambdaPuncturedBasePoint i = e := by
    apply Subtype.ext
    simpa only [Function.fiberMap_apply_coe] using modularLambdaLift_I hq e
  rw [hi] at hmono
  have hend := modularLambdaFundamentalGroupEquivEffective_inv_smul_I γ
  change F ((modularLambdaFundamentalGroupEquivEffective γ)⁻¹ •
      lambdaUpperHalfPlaneBasePoint) = (hq.monodromy γ.toPath e : E)
  rw [hend]
  simpa only [Function.fiberMap_apply_coe] using congrArg Subtype.val hmono
/-- The distinguished lift onto a connected cover is surjective.  Starting over the same base
point as `y`, monodromy transitivity in the connected cover supplies a loop carrying the image of
the chosen universal-cover point to `y`; functoriality of monodromy carries the lifted endpoint to
exactly `y`. -/
theorem modularLambdaLift_surjective [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Function.Surjective (modularLambdaLift hq e) := by
  intro y
  let F : C(ℍ, E) := modularLambdaLift hq e
  let hp : IsCoveringMap modularLambdaToPuncturedPlane :=
    isCoveringMap_modularLambdaToPuncturedPlane
  have hF : q ∘ F = modularLambdaToPuncturedPlane := modularLambdaLift_comp hq e
  obtain ⟨u, hu⟩ := modularLambdaToPuncturedPlane_surjective (q y)
  let eu : modularLambdaToPuncturedPlane ⁻¹' {q y} := ⟨u, by simpa using hu⟩
  let Fu : q ⁻¹' {q y} := ⟨F u, by
    have := congrFun hF u
    simpa [hu] using this⟩
  let ey : q ⁻¹' {q y} := ⟨y, rfl⟩
  obtain ⟨γ, hγ⟩ := hq.exists_monodromy_eq Fu ey
  let u' := hp.monodromy γ.toPath eu
  refine ⟨u', ?_⟩
  have hmono := hp.fiberMap_monodromy hq F hF γ.toPath eu
  have hFu : Function.fiberMap F hF (q y) eu = Fu := by
    apply Subtype.ext
    exact Function.fiberMap_apply_coe F hF (q y) eu
  rw [hFu, hγ] at hmono
  simpa only [Function.fiberMap_apply_coe] using congrArg Subtype.val hmono
/-- The action of an effective deck transformation, bundled as a continuous self-map of the
upper half-plane. -/
def gammaTwoActionContinuousMap (g : GammaTwoEffective) : C(ℍ, ℍ) :=
  ⟨fun τ ↦ g • τ, continuous_const_smul g⟩
/-- The geometric subgroup fixing the distinguished lift.  Membership is global invariance, not
an assumed classification field. -/
def modularLambdaLiftStabilizer (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) : Subgroup GammaTwoEffective where
  carrier := {g | ∀ τ, modularLambdaLift hq e (g • τ) = modularLambdaLift hq e τ}
  one_mem' τ := by simp
  mul_mem' {g h} hg hh τ := by
    rw [mul_smul, hg, hh]
  inv_mem' {g} hg τ := by
    have h := hg (g⁻¹ • τ)
    simpa using h.symm
/-- A deck transformation fixes the distinguished lift globally exactly when it fixes its value
at `i`; uniqueness of lifts promotes the one-point equality to global equality. -/
theorem mem_modularLambdaLiftStabilizer_iff_I (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) (g : GammaTwoEffective) :
    g ∈ modularLambdaLiftStabilizer hq e ↔
      modularLambdaLift hq e (g • lambdaUpperHalfPlaneBasePoint) =
        modularLambdaLift hq e lambdaUpperHalfPlaneBasePoint := by
  constructor
  · exact fun hg ↦ hg lambdaUpperHalfPlaneBasePoint
  · intro hg τ
    let F : C(ℍ, E) := modularLambdaLift hq e
    let Fg : C(ℍ, E) := F.comp (gammaTwoActionContinuousMap g)
    have hcomp : q ∘ Fg = modularLambdaToPuncturedPlane := by
      funext z
      change q (F (g • z)) = modularLambdaToPuncturedPlane z
      exact (congrFun (modularLambdaLift_comp hq e) (g • z)).trans
        (modularLambdaToPuncturedPlane_smul g z)
    have heq : Fg = F :=
      (hq.existsUnique_continuousMap_lifts modularLambdaContinuousMap
        lambdaUpperHalfPlaneBasePoint (F lambdaUpperHalfPlaneBasePoint) (by
          simpa [F, modularLambdaContinuousMap] using
            congrFun (modularLambdaLift_comp hq e) lambdaUpperHalfPlaneBasePoint)).unique
        ⟨hg, by simpa [modularLambdaContinuousMap] using hcomp⟩
        ⟨rfl, by simpa [F, modularLambdaContinuousMap] using modularLambdaLift_comp hq e⟩
    exact congrArg (fun K : C(ℍ, E) ↦ K τ) heq
/-- The subgroup transported from native monodromy is exactly the geometric stabilizer of the
distinguished universal lift. -/
theorem lambdaCoverEffectiveSubgroup_eq_modularLambdaLiftStabilizer
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    lambdaCoverEffectiveSubgroup hq e = modularLambdaLiftStabilizer hq e := by
  ext g
  change (∃ γ, γ ∈ recoveredFundamentalSubgroup hq e ∧
    modularLambdaFundamentalGroupEquivEffective γ = g) ↔ _
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [← inv_mem_iff, mem_modularLambdaLiftStabilizer_iff_I]
    rw [← monodromyStabilizer_eq_recoveredFundamentalSubgroup hq e] at hγ
    change hq.monodromy γ.toPath e = e at hγ
    exact (modularLambdaLift_fundamentalGroupEquivEffective_inv_smul_I hq e γ).trans
      ((congrArg Subtype.val hγ).trans (modularLambdaLift_I hq e).symm)
  · intro hg
    let γ := modularLambdaFundamentalGroupEquivEffective.symm g
    refine ⟨γ, ?_, by simp [γ]⟩
    rw [← monodromyStabilizer_eq_recoveredFundamentalSubgroup hq e]
    apply Subtype.ext
    have := (mem_modularLambdaLiftStabilizer_iff_I hq e g⁻¹).mp
      ((modularLambdaLiftStabilizer hq e).inv_mem hg)
    exact (modularLambdaLift_fundamentalGroupEquivEffective_inv_smul_I hq e γ).symm.trans
      (by simpa [γ] using this.trans (modularLambdaLift_I hq e))
/-- Changing the chosen point above `λ(i)` conjugates the geometric subgroup used by the
reverse construction. -/
theorem exists_modularLambdaLiftStabilizer_eq_map_conj [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e e' : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃ g : GammaTwoEffective, modularLambdaLiftStabilizer hq e' =
      (modularLambdaLiftStabilizer hq e).map (MulAut.conj g).toMonoidHom := by
  simpa only [← lambdaCoverEffectiveSubgroup_eq_modularLambdaLiftStabilizer] using
    exists_lambdaCoverEffectiveSubgroup_eq_map_conj hq e e'
/-- Equality in a fibre of the distinguished lift is exactly orbit equivalence for its geometric
stabilizer.  The nontrivial direction first obtains a `GammaTwoEffective` element from the native
lambda fibre theorem, then promotes equality at one point to global invariance by uniqueness of
lifts. -/
theorem modularLambdaLift_eq_iff_stabilizer_orbit
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) {u v : ℍ} :
    modularLambdaLift hq e u = modularLambdaLift hq e v ↔
      ∃ g : modularLambdaLiftStabilizer hq e, g • u = v := by
  let F : C(ℍ, E) := modularLambdaLift hq e
  have hF : q ∘ F = modularLambdaToPuncturedPlane := modularLambdaLift_comp hq e
  constructor
  · intro huv
    have hp : modularLambdaToPuncturedPlane u = modularLambdaToPuncturedPlane v := by
      calc
        modularLambdaToPuncturedPlane u = q (F u) := (congrFun hF u).symm
        _ = q (F v) := congrArg q huv
        _ = modularLambdaToPuncturedPlane v := congrFun hF v
    obtain ⟨g, hguv⟩ := modularLambda_eq_iff_gammaTwoEffective_orbit.mp
      (by simpa only [modularLambdaToPuncturedPlane_coe] using congrArg Subtype.val hp)
    let a : C(ℍ, ℍ) := gammaTwoActionContinuousMap g
    let Fg : C(ℍ, E) := F.comp a
    have hFgbase : Fg u = F u := by
      change F (g • u) = F u
      exact (congrArg F hguv).trans huv.symm
    have hFgcomp : q ∘ Fg = modularLambdaToPuncturedPlane := by
      funext τ
      change q (F (g • τ)) = modularLambdaToPuncturedPlane τ
      exact (congrFun hF (g • τ)).trans
        (modularLambdaToPuncturedPlane_smul g τ)
    have heq : Fg = F := by
      have hbase : q (F u) = modularLambdaContinuousMap u := by
        simpa [modularLambdaContinuousMap] using congrFun hF u
      exact (hq.existsUnique_continuousMap_lifts modularLambdaContinuousMap u (F u) hbase).unique
        ⟨hFgbase, by simpa [modularLambdaContinuousMap] using hFgcomp⟩
        ⟨rfl, by simpa [modularLambdaContinuousMap] using hF⟩
    have hgmem : g ∈ modularLambdaLiftStabilizer hq e := fun τ ↦
      congrArg (fun K : C(ℍ, E) ↦ K τ) heq
    exact ⟨⟨g, hgmem⟩, hguv⟩
  · rintro ⟨g, hguv⟩
    rw [← hguv]
    exact (g.property u).symm
/-- The distinguished lift descended to the quotient by its full geometric stabilizer. -/
def modularLambdaLiftOnStabilizerQuotient (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    orbitRel.Quotient (modularLambdaLiftStabilizer hq e) ℍ → E :=
  MulAction.orbitRelQuotientLift (modularLambdaLift hq e) fun g u ↦ g.property u
@[simp]
theorem modularLambdaLiftOnStabilizerQuotient_mk (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) (u : ℍ) :
    modularLambdaLiftOnStabilizerQuotient hq e
        (Quotient.mk (orbitRel (modularLambdaLiftStabilizer hq e) ℍ) u) =
      modularLambdaLift hq e u := by
  exact MulAction.orbitRelQuotientLift_mk u
/-- The descended lift is continuous by the quotient universal property. -/
theorem continuous_modularLambdaLiftOnStabilizerQuotient (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Continuous (modularLambdaLiftOnStabilizerQuotient hq e) := by
  apply continuous_coinduced_dom.2
  convert (modularLambdaLift hq e).continuous using 1
  funext u
  exact modularLambdaLiftOnStabilizerQuotient_mk hq e u
/-- The descended lift is a bijection whenever the target cover is connected.  Surjectivity is
path lifting and monodromy transitivity; injectivity is precisely the stabilizer-orbit criterion
above. -/
theorem modularLambdaLiftOnStabilizerQuotient_bijective [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    Function.Bijective (modularLambdaLiftOnStabilizerQuotient hq e) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v huv
    apply Quotient.sound
    apply orbitRel_apply.mpr
    obtain ⟨g, hguv⟩ :=
      (modularLambdaLift_eq_iff_stabilizer_orbit hq e).mp (by simpa using huv)
    refine ⟨g⁻¹, ?_⟩
    rw [← hguv]
    change (g⁻¹ : GammaTwoEffective) • ((g : GammaTwoEffective) • u) = u
    exact inv_smul_smul (g : GammaTwoEffective) u
  · intro y
    obtain ⟨u, hu⟩ := modularLambdaLift_surjective hq e y
    refine ⟨Quotient.mk (orbitRel (modularLambdaLiftStabilizer hq e) ℍ) u, ?_⟩
    simpa using hu
/-- The set-level equivalence underlying the reverse finite-cover construction.  Its later
topological and analytic upgrades use covering charts rather than an assumed classification
equivalence. -/
def modularLambdaStabilizerQuotientEquiv [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    orbitRel.Quotient (modularLambdaLiftStabilizer hq e) ℍ ≃ E :=
  Equiv.ofBijective (modularLambdaLiftOnStabilizerQuotient hq e)
    (modularLambdaLiftOnStabilizerQuotient_bijective hq e)
/-- The projection from the stabilizer quotient to the punctured lambda line, obtained by
transporting the given covering projection across the descended lift. -/
def modularLambdaLiftStabilizerProjection (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    orbitRel.Quotient (modularLambdaLiftStabilizer hq e) ℍ → LambdaPuncturedPlane :=
  q ∘ modularLambdaLiftOnStabilizerQuotient hq e
@[simp]
theorem modularLambdaLiftStabilizerProjection_mk (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) (u : ℍ) :
    modularLambdaLiftStabilizerProjection hq e
        (Quotient.mk (orbitRel (modularLambdaLiftStabilizer hq e) ℍ) u) =
      modularLambdaToPuncturedPlane u := by
  calc
    modularLambdaLiftStabilizerProjection hq e
        (Quotient.mk (orbitRel (modularLambdaLiftStabilizer hq e) ℍ) u) =
      q (modularLambdaLift hq e u) := congrArg q
        (modularLambdaLiftOnStabilizerQuotient_mk hq e u)
    _ = modularLambdaToPuncturedPlane u := congrFun (modularLambdaLift_comp hq e) u
/-- The quotient projection composed with the orbit map is exactly native lambda. -/
theorem modularLambdaLiftStabilizerProjection_comp_quotientMk
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    modularLambdaLiftStabilizerProjection hq e ∘
        Quotient.mk (orbitRel (modularLambdaLiftStabilizer hq e) ℍ) =
      modularLambdaToPuncturedPlane :=
  funext (modularLambdaLiftStabilizerProjection_mk hq e)
/-- The projection recovered from the given cover is the standard quotient cover attached to its
geometric stabilizer. -/
theorem modularLambdaLiftStabilizerProjection_eq_effectiveSubgroupCoverMap
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    modularLambdaLiftStabilizerProjection hq e =
      gammaTwoEffectiveSubgroupCoverMap (modularLambdaLiftStabilizer hq e) := by
  funext z
  refine Quotient.inductionOn z ?_
  intro u
  rw [modularLambdaLiftStabilizerProjection_mk,
    gammaTwoEffectiveSubgroupCoverMap_mk]
/-- The projection recovered from an arbitrary connected cover is itself the native intermediate
quotient covering. -/
theorem isCoveringMap_modularLambdaLiftStabilizerProjection
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    IsCoveringMap (modularLambdaLiftStabilizerProjection hq e) := by
  apply isQuotientCoveringMap_modularLambdaToPuncturedPlane.isCoveringMap_of_comp
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := modularLambdaLiftStabilizer hq e) (E := ℍ))
  exact modularLambdaLiftStabilizerProjection_comp_quotientMk hq e
/-- The descended lift is a local homeomorphism: both it followed by `q` and `q` itself are local
homeomorphisms. -/
theorem isLocalHomeomorph_modularLambdaLiftOnStabilizerQuotient
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    IsLocalHomeomorph (modularLambdaLiftOnStabilizerQuotient hq e) := by
  have hcomp : IsLocalHomeomorph
      (q ∘ modularLambdaLiftOnStabilizerQuotient hq e) := by
    simpa [modularLambdaLiftStabilizerProjection] using
      (isCoveringMap_modularLambdaLiftStabilizerProjection hq e).isLocalHomeomorph
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  exact hcomp.isLocalHomeomorphOn.of_comp_left
    hq.isLocalHomeomorph.isLocalHomeomorphOn
    (fun _ _ ↦ (continuous_modularLambdaLiftOnStabilizerQuotient hq e).continuousAt)
/-- The reverse construction is an actual homeomorphism of total spaces, not only a bijection of
underlying sets. -/
def modularLambdaStabilizerQuotientHomeomorph [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    orbitRel.Quotient (modularLambdaLiftStabilizer hq e) ℍ ≃ₜ E :=
  (modularLambdaStabilizerQuotientEquiv hq e).toHomeomorphOfContinuousOpen
    (continuous_modularLambdaLiftOnStabilizerQuotient hq e)
    (isLocalHomeomorph_modularLambdaLiftOnStabilizerQuotient hq e).isOpenMap
/-- The recovered equivalence is an equivalence over the punctured lambda line. -/
theorem modularLambdaStabilizerQuotientEquiv_over [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint})
    (z : orbitRel.Quotient (modularLambdaLiftStabilizer hq e) ℍ) :
    q (modularLambdaStabilizerQuotientEquiv hq e z) =
      modularLambdaLiftStabilizerProjection hq e z :=
  by simp [modularLambdaStabilizerQuotientEquiv,
    modularLambdaLiftStabilizerProjection]
/-- The homeomorphism constructed above is an isomorphism over the punctured lambda line. -/
theorem modularLambdaStabilizerQuotientHomeomorph_over [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint})
    (z : orbitRel.Quotient (modularLambdaLiftStabilizer hq e) ℍ) :
    q (modularLambdaStabilizerQuotientHomeomorph hq e z) =
      modularLambdaLiftStabilizerProjection hq e z :=
  by
    have happ := congrFun (Equiv.toHomeomorphOfContinuousOpen_apply
      (modularLambdaStabilizerQuotientEquiv hq e)
      (continuous_modularLambdaLiftOnStabilizerQuotient hq e)
      (isLocalHomeomorph_modularLambdaLiftOnStabilizerQuotient hq e).isOpenMap) z
    change q (((modularLambdaStabilizerQuotientEquiv hq e).toHomeomorphOfContinuousOpen
      _ _) z) = _
    rw [happ]
    exact modularLambdaStabilizerQuotientEquiv_over hq e z
/-- Equivalently, the homeomorphism identifies the given cover with the standard effective
subgroup quotient cover. -/
theorem modularLambdaStabilizerQuotientHomeomorph_over_effectiveSubgroupCover
    [PathConnectedSpace E] (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint})
    (z : orbitRel.Quotient (modularLambdaLiftStabilizer hq e) ℍ) :
    q (modularLambdaStabilizerQuotientHomeomorph hq e z) =
      gammaTwoEffectiveSubgroupCoverMap (modularLambdaLiftStabilizer hq e) z := by
  rw [modularLambdaStabilizerQuotientHomeomorph_over hq e z,
    modularLambdaLiftStabilizerProjection_eq_effectiveSubgroupCoverMap hq e]
/-- The reverse homeomorphism, expressed on the native analytic `PSL(2, ℝ)` quotient. -/
def modularLambdaPSLStabilizerQuotientHomeomorph [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    orbitRel.Quotient
        ((modularLambdaLiftStabilizer hq e).map GammaTwoEffective.subtype) ℍ ≃ₜ E :=
  (effectiveSubgroupOrbitHomeomorphPSLImage
    (modularLambdaLiftStabilizer hq e)).symm.trans
      (modularLambdaStabilizerQuotientHomeomorph hq e)
theorem modularLambdaPSLStabilizerQuotientHomeomorph_over [PathConnectedSpace E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint}) (z) :
    q (modularLambdaPSLStabilizerQuotientHomeomorph hq e z) =
      gammaTwoSubgroupCoverMap
        (effectiveSubgroupPSLImage_le (modularLambdaLiftStabilizer hq e)) z := by
  let H := modularLambdaLiftStabilizer hq e
  calc
    q (modularLambdaPSLStabilizerQuotientHomeomorph hq e z) =
        gammaTwoEffectiveSubgroupCoverMap H
          ((effectiveSubgroupOrbitHomeomorphPSLImage H).symm z) :=
      modularLambdaStabilizerQuotientHomeomorph_over_effectiveSubgroupCover hq e _
    _ = gammaTwoSubgroupCoverMap (effectiveSubgroupPSLImage_le H) z := by
      rw [gammaTwoEffectiveSubgroupCoverMap_eq_PSLImageCoverMap]
      simp [Function.comp_def]
/-- An analytic unramified cover is biholomorphic to the standard subgroup cover. -/
def modularLambdaPSLStabilizerQuotientBiholomorph [PathConnectedSpace E]
    [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) 1 E]
    (hq : IsCoveringMap q) (e : q ⁻¹' {lambdaPuncturedBasePoint})
    (hqAnalytic : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 q) :
    letI : DiscreteTopology
        ((modularLambdaLiftStabilizer hq e).map GammaTwoEffective.subtype) :=
      DiscreteTopology.of_subset (inferInstance : DiscreteTopology GammaTwoEffective)
        (effectiveSubgroupPSLImage_le (modularLambdaLiftStabilizer hq e))
    orbitRel.Quotient
        ((modularLambdaLiftStabilizer hq e).map GammaTwoEffective.subtype) ℍ
      ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ E := by
  let Φ := modularLambdaPSLStabilizerQuotientHomeomorph hq e
  have hΦloc : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 Φ := fun z ↦ by
    apply IsLocalDiffeomorphAt.of_comp_left (I := 𝓘(ℂ)) (J := 𝓘(ℂ))
      (K := 𝓘(ℂ)) (f := q)
    · rw [show q ∘ Φ = gammaTwoSubgroupCoverMap
          (effectiveSubgroupPSLImage_le (modularLambdaLiftStabilizer hq e)) from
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
    (fun g ↦ ⟨modularLambdaLift hq e (g • lambdaUpperHalfPlaneBasePoint), by
      have hcomp := congrFun (modularLambdaLift_comp hq e) (g • lambdaUpperHalfPlaneBasePoint)
      simpa [lambdaPuncturedBasePoint, modularLambdaToPuncturedPlane_smul] using hcomp⟩)
    (fun a b hab ↦ by
      apply Subtype.ext
      have habmem : b * a⁻¹ ∈ modularLambdaLiftStabilizer hq e :=
        QuotientGroup.rightRel_apply.mp hab
      have hinv := habmem (a • lambdaUpperHalfPlaneBasePoint)
      simpa [mul_smul] using hinv.symm)
@[simp]
theorem modularLambdaLiftStabilizerCosetToFiber_mk (hq : IsCoveringMap q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) (g : GammaTwoEffective) :
    modularLambdaLiftStabilizerCosetToFiber hq e (Quotient.mk'' g) =
      ⟨modularLambdaLift hq e (g • lambdaUpperHalfPlaneBasePoint), by
        have hcomp := congrFun (modularLambdaLift_comp hq e) (g • lambdaUpperHalfPlaneBasePoint)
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
        modularLambdaLift hq e (a • lambdaUpperHalfPlaneBasePoint) =
          modularLambdaLift hq e (b • lambdaUpperHalfPlaneBasePoint) := by
      exact congrArg Subtype.val hab
    obtain ⟨g, hg⟩ :=
      (modularLambdaLift_eq_iff_stabilizer_orbit hq e).mp habF
    have hact :
        (b * a⁻¹) • (a • lambdaUpperHalfPlaneBasePoint) =
          g • (a • lambdaUpperHalfPlaneBasePoint) := by
      rw [hg]
      simp [mul_smul]
    have hgroup : b * a⁻¹ = (g : GammaTwoEffective) :=
      IsCancelSMul.right_cancel _ _ _ hact
    rw [hgroup]
    exact g.property
  · intro y
    obtain ⟨u, hu⟩ := modularLambdaLift_surjective hq e y
    have hlambda : modularLambda u = modularLambda lambdaUpperHalfPlaneBasePoint := by
      have hcomp := modularLambdaLift_comp hq e
      have huq : q (modularLambdaLift hq e u) = q y := congrArg q hu
      have hyq : q y = lambdaPuncturedBasePoint := Set.mem_singleton_iff.mp y.property
      have hvalue : modularLambdaToPuncturedPlane u = lambdaPuncturedBasePoint := by
        exact (congrFun hcomp u).symm.trans (huq.trans hyq)
      simpa only [modularLambdaToPuncturedPlane_coe] using congrArg Subtype.val hvalue
    obtain ⟨g, hg⟩ := modularLambda_eq_iff_gammaTwoEffective_orbit.mp hlambda.symm
    refine ⟨Quotient.mk'' g, ?_⟩
    apply Subtype.ext
    change modularLambdaLift hq e (g • lambdaUpperHalfPlaneBasePoint) = y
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
    Finite (GammaTwoEffective ⧸ modularLambdaLiftStabilizer hq.isCoveringMap e) :=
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
the effective level-two group, and its subgroup index is the exact number of sheets. -/
theorem finiteConnectedCover_exists_effectiveSubgroup_homeomorph_over
    [PathConnectedSpace E] (hq : IsFiniteCover q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃ H : Subgroup GammaTwoEffective,
      Finite (GammaTwoEffective ⧸ H) ∧
      H.index = Nat.card (q ⁻¹' {lambdaPuncturedBasePoint}) ∧
      ∃ Φ : orbitRel.Quotient H ℍ ≃ₜ E,
        ∀ z, q (Φ z) = gammaTwoEffectiveSubgroupCoverMap H z := by
  let H := modularLambdaLiftStabilizer hq.isCoveringMap e
  refine ⟨H, finite_quotient_modularLambdaLiftStabilizer hq e,
    index_modularLambdaLiftStabilizer_eq_natCard_fiber hq.isCoveringMap e,
    modularLambdaStabilizerQuotientHomeomorph hq.isCoveringMap e, ?_⟩
  exact modularLambdaStabilizerQuotientHomeomorph_over_effectiveSubgroupCover
    hq.isCoveringMap e

/-- The connected, locally path-connected form used for finite analytic covers.  A complex
manifold is locally path connected, so connectedness supplies the `PathConnectedSpace` instance
used internally by monodromy; it is not an extra classification hypothesis. -/
theorem finiteConnectedLocallyPathConnectedCover_exists_effectiveSubgroup_homeomorph_over
    [ConnectedSpace E] [LocallyPathConnectedSpace E] (hq : IsFiniteCover q)
    (e : q ⁻¹' {lambdaPuncturedBasePoint}) :
    ∃ H : Subgroup GammaTwoEffective,
      Finite (GammaTwoEffective ⧸ H) ∧
      H.index = Nat.card (q ⁻¹' {lambdaPuncturedBasePoint}) ∧
      ∃ Φ : orbitRel.Quotient H ℍ ≃ₜ E,
        ∀ z, q (Φ z) = gammaTwoEffectiveSubgroupCoverMap H z := by
  letI : PathConnectedSpace E := PathConnectedSpace.of_locallyPathConnectedSpace
  exact finiteConnectedCover_exists_effectiveSubgroup_homeomorph_over hq e

/-- **Reverse finite analytic-cover classification.** Every connected finite analytic unramified
cover is biholomorphic over the lambda line to the quotient by its recovered finite-index
effective level-two subgroup. -/
theorem finiteConnectedAnalyticCover_exists_effectiveSubgroup_biholomorph_over
    [ConnectedSpace E] [ChartedSpace ℂ E] [IsManifold 𝓘(ℂ) 1 E]
    (hq : IsFiniteCover q)
    (hqAnalytic : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 q) :
    ∃ H : Subgroup GammaTwoEffective, Finite (GammaTwoEffective ⧸ H) ∧
      H.index = Nat.card (q ⁻¹' {lambdaPuncturedBasePoint}) ∧
      letI : DiscreteTopology (H.map GammaTwoEffective.subtype) :=
        DiscreteTopology.of_subset (inferInstance : DiscreteTopology GammaTwoEffective)
          (effectiveSubgroupPSLImage_le H)
      ∃ Φ : orbitRel.Quotient (H.map GammaTwoEffective.subtype) ℍ
          ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ E,
        ∀ z, q (Φ z) =
          gammaTwoSubgroupCoverMap (effectiveSubgroupPSLImage_le H) z := by
  letI : LocallyPathConnectedSpace E :=
    ChartedSpace.locallyPathConnectedSpace (H := ℂ) (M := E)
  letI : PathConnectedSpace E := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := hq.surjective lambdaPuncturedBasePoint
  let e : q ⁻¹' {lambdaPuncturedBasePoint} := ⟨e₀, by simpa using he₀⟩
  let H := modularLambdaLiftStabilizer hq.isCoveringMap e
  exact ⟨H, finite_quotient_modularLambdaLiftStabilizer hq e,
    index_modularLambdaLiftStabilizer_eq_natCard_fiber hq.isCoveringMap e,
    modularLambdaPSLStabilizerQuotientBiholomorph hq.isCoveringMap e hqAnalytic,
    modularLambdaPSLStabilizerQuotientHomeomorph_over hq.isCoveringMap e⟩

end LambdaCover

end TauCeti.ModularForm

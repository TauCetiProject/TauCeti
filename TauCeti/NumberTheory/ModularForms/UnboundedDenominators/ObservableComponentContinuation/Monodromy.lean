/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Analysis.Complex.Fuchsian.CoarseQuotient
public import TauCeti.Topology.Covering.Quotient.Lift
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.ObservableComponentContinuation.Germs
public import TauCeti.Topology.Covering.AssociatedBundle

/-!
# Component continuation on quotient coverings

A local homeomorphism gives scalar components and germs in its inverse charts. A covering
map gives a lifted-path description of their gluing. For quotient coverings, the observable
bundle core has explicit coordinate transitions and loop formulas. For the left action upstairs,
loop concatenation corresponds to
multiplication in the opposite deck group. We specialize the differentiability statements
to free, properly discontinuous Fuchsian actions. The effective level-two subgroup gives
such an action via `TauCeti.UpperHalfPlane.isCancelSMul_gammaTwoPSL`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), arXiv:2109.09040v4, §7.3, pp. 52–53 (preprint).

At weight zero, Definition 7.3.1 gives equivariance for the left action on the upper half-plane.
The paragraph preceding Theorem 7.3.3 restricts the multiplier to the effective level-two group.
The loop formulas below express this action on scalar components using the inverse dual action
at the deck element of the lifted endpoint.
-/

public section

open Filter Function Topology unitInterval
open MulAction UpperHalfPlane
open scoped MatrixGroups Manifold

open Representation TauCeti

local notation "liftPath(" hp ", " γ ", " τ ")" =>
  (IsCoveringMap.liftPath hp (Path.toContinuousMap γ) (Subtype.val τ)
    (Eq.trans (Path.source γ) (Eq.symm (Subtype.property τ))))

namespace IsLocalHomeomorph

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
  {p : E → B} (hp : IsLocalHomeomorph p)

/-- The scalar branch in the quotient neighbourhood selected by the lift `τ₀`.  Outside the
domain of that local inverse its value is irrelevant. Under neighborhood holomorphy
upstairs, its germ at the orbit of `τ₀` is the actual local holomorphic component germ. -/
noncomputable def localComponent {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (τ₀ : E) (ell : Module.Dual k V) (F : E → V) : B → k :=
  fun y ↦ ell (F (hp.localInverseAt τ₀ y))

/-- Evaluate the scalar chart representative at a point of the base. -/
@[simp]
theorem localComponent_apply {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (τ₀ : E) (ell : Module.Dual k V) (F : E → V) (y : B) :
    localComponent hp τ₀ ell F y =
      ell (F (hp.localInverseAt τ₀ y)) :=
  (rfl)

/-- The scalar component is evaluation after the chosen local inverse. -/
theorem localComponent_def {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (τ₀ : E) (ell : Module.Dual k V) (F : E → V) :
    localComponent hp τ₀ ell F = fun y ↦ ell (F (hp.localInverseAt τ₀ y)) :=
  funext (localComponent_apply hp τ₀ ell F)

/-- The fixed chart selected by `τ₀` recovers the scalar component near every point of its
upstairs domain, rather than selecting a new chart at that point. -/
theorem localComponent_comp_projection_eventuallyEq_of_mem_target
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (τ₀ : E) (ell : Module.Dual k V) (F : E → V) {τ : E}
    (hτ : τ ∈ (hp.localInverseAt τ₀).target) :
    localComponent hp τ₀ ell F ∘ p =ᶠ[𝓝 τ]
      fun z ↦ ell (F z) := by
  filter_upwards [hp.localInverseAt_comp_eventuallyEq continuousAt_id hτ
    (Eventually.of_forall fun _ ↦ rfl)] with z hz
  rw [Function.comp_apply, localComponent_apply]
  exact congrArg (fun w ↦ ell (F w)) hz

/-- Pulling the quotient-chart branch selected by `τ₀` back to `E` recovers the original
scalar component near `τ₀`. -/
theorem localComponent_comp_projection_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (τ₀ : E) (ell : Module.Dual k V) (F : E → V) :
    localComponent hp τ₀ ell F ∘ p =ᶠ[𝓝 τ₀]
      fun τ ↦ ell (F τ) :=
  localComponent_comp_projection_eventuallyEq_of_mem_target hp τ₀ ell F
    hp.self_mem_localInverseAt_target

/-- The scalar quotient germ is independent of the local quotient chart.  Any continuous local
section through the chosen lift that is a right inverse to the quotient projection gives the
same germ as the native `localInverseAt` chart. -/
theorem eventuallyEq_localComponent_of_localSection
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {τ : E} {y : B}
    (s : B → E) (hs : ContinuousAt s y) (hsy : s y = τ)
    (hsection : p ∘ s =ᶠ[𝓝 y] id)
    (ell : Module.Dual k V) (F : E → V) :
    (fun z ↦ ell (F (s z))) =ᶠ[𝓝 y] localComponent hp τ ell F := by
  have hleft : ∀ᶠ z in 𝓝 τ, hp.localInverseAt τ (p z) = z := by
    simpa only [Filter.EventuallyEq, Function.comp_apply, id_eq] using
      hp.localInverseAt_comp_eventuallyEq (e := τ) continuousAt_id
        hp.self_mem_localInverseAt_target (Eventually.of_forall fun _ ↦ rfl)
  have htendsto : Tendsto s (𝓝 y) (𝓝 τ) := hsy ▸ hs
  rw [localComponent_def]
  exact (Filter.eventuallyEq_of_left_inv_of_right_inv hleft hsection htendsto).symm.fun_comp
    (fun w ↦ ell (F w))

/-- The scalar germ at a base point determined by a lift and a dual vector. -/
noncomputable def localGerm {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {y : B} (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (F : E → V) :
    Filter.Germ (𝓝 y) k :=
  localComponent hp τ ell F

/-- The local germ is represented by the scalar component in the chosen chart. -/
theorem localGerm_def
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {y : B} (τ : p ⁻¹' {y})
    (ell : Module.Dual k V) (F : E → V) :
    localGerm hp τ ell F = (localComponent hp τ ell F : Filter.Germ (𝓝 y) k) :=
  (rfl)

/-- Pulling the chart germ back along the local homeomorphism recovers the original component. -/
theorem localGerm_compTendsto {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {y : B} (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (F : E → V) :
    (localGerm hp τ ell F).compTendsto p (hp.continuous.tendsto' _ _ τ.property) =
      componentGermMap (τ : E) F ell := by
  rw [localGerm_def, Filter.Germ.coe_compTendsto, componentGermMap_apply]
  exact Filter.Germ.coe_eq.mpr (hp.localComponent_comp_projection_eventuallyEq τ ell F)

end IsLocalHomeomorph

namespace IsCoveringMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
  {p : E → B} (hp : IsCoveringMap p)

open IsLocalHomeomorph

/-- The endpoint chart representative selected by lifting `γ` from `τ`.
For arbitrary `F` this is a representative identity; neighborhood holomorphy and the
local gluing theorem below give the analytic-continuation interpretation. The chart is selected
by the endpoint of the uniquely lifted path. -/
noncomputable def endpointComponent {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) : B → k :=
  localComponent hp.isLocalHomeomorph (hp.monodromy γ τ) ell F

/-- The endpoint component uses the chart of the lift selected by monodromy. -/
theorem endpointComponent_def
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path.Homotopic.Quotient x y) (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) :
    endpointComponent hp γ τ ell F =
      localComponent hp.isLocalHomeomorph (hp.monodromy γ τ) ell F :=
  (rfl)

/-- The germ of the endpoint-chart component at the endpoint of the original path. -/
noncomputable def endpointGerm {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path.Homotopic.Quotient x y) (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) : Filter.Germ (𝓝 y) k :=
  endpointComponent hp γ τ ell F

/-- The endpoint germ is represented by the endpoint component. -/
theorem endpointGerm_def
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path.Homotopic.Quotient x y) (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) :
    endpointGerm hp γ τ ell F =
      (endpointComponent hp γ τ ell F : Filter.Germ (𝓝 y) k) :=
  (rfl)

/-- Continuation along the constant path uses the initial chart. -/
@[simp]
theorem endpointComponent_refl {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x : B} (τ : p ⁻¹' {x}) (ell : Module.Dual k V) (F : E → V) :
    endpointComponent hp (.refl x) τ ell F = localComponent hp.isLocalHomeomorph τ ell F := by
  rw [endpointComponent_def, hp.monodromy_refl, id_eq]

/-- Continuation along a concatenation starts the second leg at the first lifted endpoint. -/
theorem endpointComponent_trans {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y z : B} (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z)
    (τ : p ⁻¹' {x}) (ell : Module.Dual k V) (F : E → V) :
    endpointComponent hp (γ.trans δ) τ ell F = endpointComponent hp δ (hp.monodromy γ τ) ell F := by
  rw [endpointComponent_def, endpointComponent_def, hp.monodromy_trans_apply]

/-- The endpoint germ of the constant path is the initial chart germ. -/
@[simp]
theorem endpointGerm_refl {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x : B} (τ : p ⁻¹' {x}) (ell : Module.Dual k V) (F : E → V) :
    endpointGerm hp (.refl x) τ ell F = localGerm hp.isLocalHomeomorph τ ell F := by
  rw [endpointGerm_def, localGerm_def, endpointComponent_refl]

/-- The endpoint germ of a concatenation uses the first lifted endpoint on the second leg. -/
theorem endpointGerm_trans {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y z : B} (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z)
    (τ : p ⁻¹' {x}) (ell : Module.Dual k V) (F : E → V) :
    endpointGerm hp (γ.trans δ) τ ell F = endpointGerm hp δ (hp.monodromy γ τ) ell F := by
  rw [endpointGerm_def, endpointGerm_def, endpointComponent_trans]

/-- Homotopic paths relative to their endpoints give exactly the same endpoint
representative. Under neighborhood holomorphy along the lift this represents a continued germ. -/
theorem endpointComponent_eq_of_homotopic
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} {γ δ : Path x y} (h : γ.Homotopic δ)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) :
    endpointComponent hp (.mk γ) τ ell F =
      endpointComponent hp (.mk δ) τ ell F := by
  exact congrArg (fun η ↦ endpointComponent hp η τ ell F) (Quotient.sound h)

/-- The path-indexed family of scalar quotient representatives obtained from the native lifted
path.  At parameter `t`, its quotient chart is centred at the actual lift of `γ t`. -/
noncomputable def pathLocalComponent
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) (t : I) : B → k :=
  localComponent hp.isLocalHomeomorph (liftPath(hp, γ, τ) t) ell F

/-- The component at a path parameter is evaluated in the chart of the lifted point. -/
theorem pathLocalComponent_def
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path x y) (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) (t : I) :
    pathLocalComponent hp γ τ ell F t =
      localComponent hp.isLocalHomeomorph (liftPath(hp, γ, τ) t) ell F :=
  (rfl)

/-- The lifted-path family starts in the chart of the initial lift. -/
@[simp]
theorem pathLocalComponent_zero {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path x y) (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) :
    pathLocalComponent hp γ τ ell F 0 = localComponent hp.isLocalHomeomorph τ ell F := by
  rw [pathLocalComponent_def, hp.liftPath_zero]

/-- The scalar component germ at a point of the path, in the chart of its actual lift. -/
noncomputable def pathLocalGerm
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) (t : I) : Filter.Germ (𝓝 (γ t)) k :=
  pathLocalComponent hp γ τ ell F t

/-- The germ at a path parameter is represented by its local component. -/
theorem pathLocalGerm_def
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path x y) (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) (t : I) :
    pathLocalGerm hp γ τ ell F t =
      (pathLocalComponent hp γ τ ell F t : Filter.Germ (𝓝 (γ t)) k) :=
  (rfl)

/-- Near any fixed parameter, its fixed representative and the representative selected
at a nearby parameter agree as germs at that nearby base-path point. -/
theorem eventually_coe_pathLocalComponent_eq_pathLocalGerm
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) (t : I) :
    ∀ᶠ u in 𝓝 t,
      (pathLocalComponent hp γ τ ell F t : Filter.Germ (𝓝 (γ u)) k) =
        pathLocalGerm hp γ τ ell F u := by
  let e := hp.isLocalHomeomorph.localInverseAt
    (liftPath(hp, γ, τ) t)
  have hpoint := hp.project_liftPath γ τ t
  have ht : γ t ∈ e.source := by
    rw [← hpoint]
    exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hsource : ∀ᶠ u in 𝓝 t, γ u ∈ e.source :=
    γ.continuous.continuousAt.eventually (e.open_source.mem_nhds ht)
  filter_upwards [hsource, hp.localInverseAt_comp_path_eventuallyEq_liftPath γ τ t]
    with u hu hvalue
  rw [pathLocalGerm_def]
  apply Filter.Germ.coe_eq.mpr
  rw [pathLocalComponent_def, localComponent_def]
  apply eventuallyEq_localComponent_of_localSection hp.isLocalHomeomorph e
    (e.continuousAt hu) hvalue
  filter_upwards [e.open_source.mem_nhds hu] with z hz
  exact hp.isLocalHomeomorph.apply_localInverseAt_of_mem hz

/-- At parameter `1`, the path-local component is the endpoint component. -/
@[simp]
theorem pathLocalComponent_one
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) :
    pathLocalComponent hp γ τ ell F 1 =
      endpointComponent hp (.mk γ) τ ell F := by
  unfold pathLocalComponent endpointComponent
  rw [hp.coe_monodromy_mk γ τ]

end IsCoveringMap

namespace IsQuotientCoveringMap

open IsLocalHomeomorph IsCoveringMap

section QuotientCovering

variable {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
  {p : E → B} (hp : IsQuotientCoveringMap p G)

/-- Changing the chosen lift by `g` changes the quotient-chart scalar germ by the
contragredient action of `g⁻¹`. This is an equivariant representative identity; neighborhood
holomorphy supplies its analytic interpretation. -/
theorem localComponent_smul_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (τ₀ : E) (ell : Module.Dual k V) (g : G) :
    localComponent hp.isLocalHomeomorph (g • τ₀) ell F =ᶠ[𝓝 (p τ₀)]
      localComponent hp.isLocalHomeomorph τ₀ (rho.dual g⁻¹ ell) F := by
  have hτ : p τ₀ ∈
      (hp.isLocalHomeomorph.localInverseAt τ₀).source :=
    hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hgτ : p τ₀ ∈
      (hp.isLocalHomeomorph.localInverseAt (g • τ₀)).source := by
    have := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
      (x := g • τ₀)
    rwa [hp.map_smul] at this
  filter_upwards [
    (hp.isLocalHomeomorph.localInverseAt τ₀).open_source.mem_nhds hτ,
    (hp.isLocalHomeomorph.localInverseAt (g • τ₀)).open_source.mem_nhds hgτ,
    hp.eventually_deckChange_eq ⟨hτ, hgτ⟩]
      with y hy hy' hdeck
  have hlift := hp.deckChange_smul_localInverseAt ⟨hy, hy'⟩
  rw [hp.deckChange_self_smul] at hdeck
  rw [hdeck] at hlift
  rw [localComponent_apply, localComponent_apply, ← hlift, hF]
  simp [Representation.dual_apply, Module.Dual.transpose_apply]

/-- Changing the initial lift commutes with continuation along every path.  The native covering
monodromy changes the endpoint lift by the same deck element. The germ for `ell` at the
translated lift equals the germ for `rho.dual g⁻¹ ell` at the original lift. -/
theorem endpointComponent_toPermFiber_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (g : G) :
    endpointComponent hp.isCoveringMap γ
        (hp.toPermFiber x g τ) ell F =ᶠ[𝓝 y]
      endpointComponent hp.isCoveringMap γ τ (rho.dual g⁻¹ ell) F := by
  have hend :
      (hp.isCoveringMap.monodromy γ
          (hp.toPermFiber x g τ) : E) =
        g • (hp.isCoveringMap.monodromy γ τ : E) := by
    exact congrArg Subtype.val
      (hp.monodromy_toPermFiber (e := τ) (g := g) (γ := γ))
  unfold endpointComponent
  rw [hend]
  have hpoint : p (hp.isCoveringMap.monodromy γ τ : E) = y :=
    (hp.isCoveringMap.monodromy γ τ).property
  simpa only [hpoint] using
    localComponent_smul_eventuallyEq hp rho F hF
      (hp.isCoveringMap.monodromy γ τ : E) ell g

/-- Changing the initial lift transforms the endpoint germ by the contragredient action. -/
theorem endpointGerm_toPermFiber
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x}) (ell : Module.Dual k V) (g : G) :
    endpointGerm hp.isCoveringMap γ (hp.toPermFiber x g τ) ell F =
      endpointGerm hp.isCoveringMap γ τ (rho.dual g⁻¹ ell) F :=
  Filter.Germ.coe_eq.mpr (endpointComponent_toPermFiber_eventuallyEq hp rho F hF γ τ ell g)

section ObservableCore

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- The associated bundle core of the observable quotient in coordinates. Its chart transitions
are the coordinate representation of the deck transformations. -/
noncomputable def observableCore
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V)
    (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) :
    VectorBundleCore 𝕜 B
      (Fin (Module.finrank 𝕜
        (ObservableQuotient rho ell F)) → 𝕜) E :=
  let coordinates := observableQuotientCoordinateRepresentation rho ell F hF
  hp.associatedCore coordinates.toContRepresentation.toMonoidHom.toHomUnits

/-- The observable quotient bundle is the associated core of its coordinate representation. -/
theorem observableCore_eq_associatedCore
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V) (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) :
    observableCore hp rho ell F hF =
      hp.associatedCore (observableQuotientCoordinateRepresentation rho ell F hF
        ).toContRepresentation.toMonoidHom.toHomUnits :=
  (rfl)

/-- The observable quotient chart has the domain of the underlying quotient chart. -/
@[simp]
theorem observableCore_baseSet
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V) (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) (e : E) :
    (observableCore hp rho ell F hF).baseSet e =
      (hp.isLocalHomeomorph.localInverseAt e).source := by
  rw [observableCore_eq_associatedCore, hp.associatedCore_baseSet]

/-- The transition of the observable quotient bundle applies the coordinate representation
to the deck change. -/
@[simp]
theorem observableCore_coordChange_apply
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V)
    (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (e e' : E) (x : B)
    (v : Fin (Module.finrank 𝕜
      (ObservableQuotient rho ell F)) → 𝕜) :
    (observableCore hp rho ell F hF).coordChange e e' x v =
      observableQuotientCoordinateRepresentation rho ell F hF
        (hp.deckChange e e' x) v := by
  rw [observableCore,
    hp.associatedCore_coordChange,
    MonoidHom.coe_toHomUnits, ContRepresentation.toMonoidHom_apply,
    Representation.toContRepresentation_apply]

/-- Every coordinate transition of the observable quotient equals the coordinate action
of the inverse deck element detected by some based loop. -/
theorem exists_observableCore_coordChange_eq_coordinateRepresentation [PathConnectedSpace E]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (rho : Representation 𝕜 G V) (ell : Module.Dual 𝕜 V)
    (F : E → V)
    [FiniteDimensional 𝕜 (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (e e' : E) (x : B)
    (τ : p ⁻¹' {x}) :
    ∃ γ : FundamentalGroup B x,
      ∀ v : Fin (Module.finrank 𝕜
        (ObservableQuotient rho ell F)) → 𝕜,
      (observableCore hp rho ell F hF).coordChange e e' x v =
        observableQuotientCoordinateRepresentation rho ell F hF
          ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ v := by
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective
    τ (MulOpposite.op (hp.deckChange e e' x)⁻¹)
  have hγ' := congrArg MulOpposite.unop hγ
  refine ⟨γ, fun v ↦ ?_⟩
  rw [observableCore_coordChange_apply, hγ', MulOpposite.unop_op, inv_inv]

end ObservableCore

/-- The endpoint representative around a loop is the germ indexed
by the contragredient action of the inverse detected deck element.  This fixes both the
left-action convention upstairs and the opposite multiplication convention on loops. -/
theorem endpointComponent_loop_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {y : B}
    (τ : p ⁻¹' {y})
    (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    endpointComponent hp.isCoveringMap γ.asHom τ ell F =ᶠ[𝓝 y]
      localComponent hp.isLocalHomeomorph τ (rho.dual
        ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) F := by
  have hend : (hp.isCoveringMap.monodromy γ.asHom τ : E) =
      (hp.fundamentalGroupToMulOpposite τ γ).unop • (τ : E) := by
    exact (hp.unop_fundamentalGroupToMulOpposite_smul (e := τ) (γ := γ)).symm
  unfold endpointComponent
  rw [hend]
  have hpoint : p (τ : E) = y := τ.property
  simpa only [hpoint] using
    localComponent_smul_eventuallyEq hp rho F hF (τ : E) ell
      ((hp.fundamentalGroupToMulOpposite τ γ).unop)

/-- After a based loop, the endpoint germ is the initial-chart germ of the dual translate. -/
theorem endpointGerm_loop
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    {y : B} (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    endpointGerm hp.isCoveringMap γ.asHom τ ell F =
      localGerm hp.isLocalHomeomorph τ
        (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) F :=
  Filter.Germ.coe_eq.mpr (endpointComponent_loop_eventuallyEq hp rho F hF τ ell γ)

/-- Pulling the loop endpoint representative back through the original quotient chart gives
exactly the upstairs scalar germ indexed by the corresponding dual-orbit element. Neighborhood
holomorphy along the lift and the gluing theorem give its analytic-continuation interpretation. -/
theorem endpointComponent_loop_comp_projection_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {y : B}
    (τ : p ⁻¹' {y})
    (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    endpointComponent hp.isCoveringMap γ.asHom τ ell F ∘
        p =ᶠ[𝓝 (τ : E)]
      fun z ↦ (rho.dual
        ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) (F z) := by
  have hcont : Filter.Tendsto p
      (𝓝 (τ : E)) (𝓝 y) :=
    hp.continuous.tendsto' _ _ (τ.property)
  exact ((endpointComponent_loop_eventuallyEq hp rho F hF τ ell γ).comp_tendsto hcont).trans
    (localComponent_comp_projection_eventuallyEq hp.isLocalHomeomorph (τ : E)
      (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) F)

/-- The germ of a loop endpoint pulls back to the component germ of the dual translate. -/
theorem endpointGerm_loop_compTendsto
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    (endpointGerm hp.isCoveringMap γ.asHom τ ell F).compTendsto p
      (hp.continuous.tendsto' _ _ τ.property) =
      componentGermMap (τ : E) F
        (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) := by
  rw [endpointGerm_loop hp rho F hF τ ell γ, localGerm_compTendsto]

/-- Pulling back the endpoint germ of a based loop gives an element of the cyclic germ range. -/
theorem endpointGerm_loop_compTendsto_mem_cyclicGermRange
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    (endpointGerm hp.isCoveringMap γ.asHom τ ell F).compTendsto p
      (hp.continuous.tendsto' _ _ τ.property) ∈ cyclicGermRange rho ell (τ : E) F := by
  rw [endpointGerm_loop_compTendsto hp rho F hF τ ell γ]
  let g := ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹
  have hg : rho.dual g ell ∈ rho.dual.cyclicSubrepresentation ell :=
    Representation.mem_cyclicSubrepresentation_iff.mpr (Submodule.subset_span ⟨g, rfl⟩)
  simpa only [cyclicGermMap_apply] using
    cyclicGermMap_mem_range rho ell (τ : E) F ⟨rho.dual g ell, hg⟩

end QuotientCovering

/-! ### Holomorphic components for a free Fuchsian action -/

section Fuchsian

variable {Γ : Subgroup PSL(2, ℝ)} [ProperlyDiscontinuousSMul Γ ℍ] [IsCancelSMul Γ ℍ]

local notation "orbitCover" =>
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ))

/-- Neighborhood holomorphy upstairs descends to neighborhood holomorphy of the one fixed
quotient-chart representative selected by `τ₀`. -/
theorem eventually_mdifferentiableAt_localComponent
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : ℍ) (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : ∀ᶠ τ in 𝓝 τ₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ ell (F z)) τ) :
    ∀ᶠ y in 𝓝 (Quotient.mk (orbitRel Γ ℍ) τ₀),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (localComponent (orbitCover).isLocalHomeomorph τ₀ ell F) y := by
  let e := (orbitCover).isLocalHomeomorph.localInverseAt τ₀
  have hy : Quotient.mk (orbitRel Γ ℍ) τ₀ ∈ e.source :=
    (orbitCover).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hnear : ∀ᶠ y in 𝓝 (Quotient.mk (orbitRel Γ ℍ) τ₀),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ ell (F z)) (e y) := by
    apply (e.continuousAt hy).eventually
    simpa only [e, (orbitCover).isLocalHomeomorph.localInverseAt_apply_self]
      using hF
  filter_upwards [e.open_source.mem_nhds hy, hnear] with y hy hFy
  have hproj := (orbitCover).isLocalHomeomorph.apply_localInverseAt_of_mem hy
  rw [← hproj]
  apply Subgroup.mdifferentiableAt_of_comp_quotientMk (IsCancelSMul.stabilizer_eq_bot (e y))
  exact hFy.congr_of_eventuallyEq
    (localComponent_comp_projection_eventuallyEq_of_mem_target (orbitCover).isLocalHomeomorph
      τ₀ ell F (e.map_source hy))

/-- If the scalar component is holomorphic near the lifted endpoint, the endpoint chart
representative is holomorphic near the endpoint downstairs. -/
theorem eventually_mdifferentiableAt_endpointComponent
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : ∀ᶠ z in 𝓝 ((orbitCover).isCoveringMap.monodromy γ τ : ℍ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ ell (F w)) z) :
    ∀ᶠ z in 𝓝 y,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (endpointComponent (orbitCover).isCoveringMap γ τ ell F) z := by
  have hend : Quotient.mk (orbitRel Γ ℍ) ((orbitCover).isCoveringMap.monodromy γ τ : ℍ) = y :=
    ((orbitCover).isCoveringMap.monodromy γ τ).property
  simpa only [endpointComponent, hend] using
    eventually_mdifferentiableAt_localComponent (Γ := Γ)
      ((orbitCover).isCoveringMap.monodromy γ τ) ell F hF

/-- For each fixed path parameter, its fixed quotient-chart representative is holomorphic
on a neighborhood of the corresponding base-path point. -/
theorem eventually_mdifferentiableAt_pathLocalComponent
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (t : I)
    (hF : ∀ᶠ z in 𝓝 (liftPath((orbitCover).isCoveringMap, γ, τ) t),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ ell (F w)) z) :
    ∀ᶠ z in 𝓝 (γ t),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (pathLocalComponent (orbitCover).isCoveringMap γ τ ell F t) z := by
  have hpoint := (orbitCover).isCoveringMap.project_liftPath γ τ t
  simpa only [pathLocalComponent, hpoint] using
    eventually_mdifferentiableAt_localComponent (Γ := Γ)
      (liftPath((orbitCover).isCoveringMap, γ, τ) t) ell F hF

end Fuchsian

end IsQuotientCoveringMap

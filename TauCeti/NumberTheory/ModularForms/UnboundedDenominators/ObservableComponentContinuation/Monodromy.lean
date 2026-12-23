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

A quotient covering gives local scalar components and germs, a lifted-path description
of their gluing, and an observable local system with explicit coordinate transitions and
loop formulas. For the left action upstairs, loop concatenation corresponds to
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

namespace IsQuotientCoveringMap

open Representation

local notation "liftPath(" hp ", " γ ", " τ ")" =>
  (IsCoveringMap.liftPath (IsQuotientCoveringMap.isCoveringMap _ _ hp)
    (Path.toContinuousMap γ) (Subtype.val τ)
    (Eq.trans (Path.source γ) (Eq.symm (Subtype.property τ))))

/-! ### Actual local component germs on the quotient -/

section QuotientCovering

variable {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
  {p : E → B} (hp : IsQuotientCoveringMap p G)

private theorem project_liftPath
    {x y : B} (γ : Path x y) (τ : p ⁻¹' {x}) (t : I) :
    p (liftPath(hp, γ, τ) t) = γ t :=
  congrFun (hp.isCoveringMap.liftPath_lifts
    γ.toContinuousMap τ (γ.source.trans τ.property.symm)) t

/-- The scalar branch in the quotient neighbourhood selected by the lift `τ₀`.  Outside the
domain of that local inverse its value is irrelevant. Under neighborhood holomorphy
upstairs, its germ at the orbit of `τ₀` is the actual local holomorphic component germ. -/
noncomputable def localComponent {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (τ₀ : E) (ell : Module.Dual k V) (F : E → V) : B → k :=
  fun y ↦ ell (F (hp.isLocalHomeomorph.localInverseAt τ₀ y))

/-- Evaluate the scalar chart representative at a point of the base. -/
@[simp]
theorem localComponent_apply {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (τ₀ : E) (ell : Module.Dual k V) (F : E → V) (y : B) :
    localComponent hp τ₀ ell F y =
      ell (F (hp.isLocalHomeomorph.localInverseAt τ₀ y)) :=
  (rfl)

/-- The fixed chart selected by `τ₀` recovers the scalar component near every point of its
upstairs domain, rather than selecting a new chart at that point. -/
theorem localComponent_comp_projection_eventuallyEq_of_mem_target
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (τ₀ : E) (ell : Module.Dual k V) (F : E → V) {τ : E}
    (hτ : τ ∈ (hp.isLocalHomeomorph.localInverseAt τ₀).target) :
    localComponent hp τ₀ ell F ∘ p =ᶠ[𝓝 τ]
      fun z ↦ ell (F z) := by
  filter_upwards [localInverseAt_comp_projection_eventuallyEq hp hτ] with z hz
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
    hp.isLocalHomeomorph.self_mem_localInverseAt_target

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
  have hleft : ∀ᶠ z in 𝓝 τ, hp.isLocalHomeomorph.localInverseAt τ (p z) = z := by
    simpa only [Filter.EventuallyEq, Function.comp_apply, id_eq] using
      hp.localInverseAt_comp_projection_eventuallyEq (e := τ)
        hp.isLocalHomeomorph.self_mem_localInverseAt_target
  have htendsto : Tendsto s (𝓝 y) (𝓝 τ) := hsy ▸ hs
  exact (Filter.eventuallyEq_of_left_inv_of_right_inv hleft hsection htendsto).symm.fun_comp
    (fun w ↦ ell (F w))

/-- The endpoint chart representative selected by lifting `γ` from `τ`.
For arbitrary `F` this is a representative identity; neighborhood holomorphy and the
local gluing theorem below give the analytic-continuation interpretation. The chart is selected
by the endpoint of the uniquely lifted
path, rather than an independently postulated transport. -/
noncomputable def endpointComponent {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) : B → k :=
  localComponent hp (hp.isCoveringMap.monodromy γ τ) ell F

/-- The endpoint component uses the chart of the lift selected by monodromy. -/
theorem endpointComponent_def
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path.Homotopic.Quotient x y) (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) :
    endpointComponent hp γ τ ell F =
      localComponent hp (hp.isCoveringMap.monodromy γ τ) ell F :=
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
  localComponent hp (liftPath(hp, γ, τ) t) ell F

/-- The component at a path parameter is evaluated in the chart of the lifted point. -/
theorem pathLocalComponent_def
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path x y) (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) (t : I) :
    pathLocalComponent hp γ τ ell F t =
      localComponent hp (liftPath(hp, γ, τ) t) ell F :=
  (rfl)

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
at a nearby parameter agree as germs at that nearby base-path point. This is a germ
comparison, rather than only an equality of inverse-chart values along the lift. -/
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
  have hpoint := project_liftPath hp γ τ t
  have ht : γ t ∈ e.source := by
    rw [← hpoint]
    exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hsource : ∀ᶠ u in 𝓝 t, γ u ∈ e.source :=
    γ.continuous.continuousAt.eventually (e.open_source.mem_nhds ht)
  filter_upwards [hsource, hp.localInverseAt_comp_path_eventuallyEq_liftPath γ τ t]
    with u hu hvalue
  rw [pathLocalGerm_def]
  apply Filter.Germ.coe_eq.mpr
  -- The fixed representative is the scalar component composed with the chart inverse.
  change (fun z ↦ ell (F (e z))) =ᶠ[𝓝 (γ u)] pathLocalComponent hp γ τ ell F u
  apply eventuallyEq_localComponent_of_localSection hp e (e.continuousAt hu) hvalue
  filter_upwards [e.open_source.mem_nhds hu] with z hz
  exact hp.isLocalHomeomorph.apply_localInverseAt_of_mem hz

/-- The terminal member of the overlap-compatible lifted-path germ family is the continuation
assigned to the original representative path. -/
theorem pathLocalComponent_one
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (F : E → V) :
    pathLocalComponent hp γ τ ell F 1 =
      endpointComponent hp (.mk γ) τ ell F := by
  unfold pathLocalComponent endpointComponent
  rw [hp.isCoveringMap.coe_monodromy_mk γ τ]

/-- Changing the chosen lift by `g` changes the quotient-chart scalar germ by the
contragredient action of `g⁻¹`. This is an equivariant representative identity; neighborhood
holomorphy supplies its analytic interpretation. -/
theorem localComponent_change_lift_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (τ₀ : E) (ell : Module.Dual k V) (g : G) :
    localComponent hp (g • τ₀) ell F =ᶠ[𝓝 (p τ₀)]
      localComponent hp τ₀ (rho.dual g⁻¹ ell) F := by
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
theorem endpointComponent_change_lift_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (g : G) :
    endpointComponent hp γ
        (hp.toPermFiber x g τ) ell F =ᶠ[𝓝 y]
      endpointComponent hp γ τ (rho.dual g⁻¹ ell) F := by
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
    localComponent_change_lift_eventuallyEq hp rho F hF
      (hp.isCoveringMap.monodromy γ τ : E) ell g

/-- Changing the initial lift transforms the endpoint germ by the contragredient action. -/
theorem endpointGerm_change_lift
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x}) (ell : Module.Dual k V) (g : G) :
    endpointGerm hp γ (hp.toPermFiber x g τ) ell F =
      endpointGerm hp γ τ (rho.dual g⁻¹ ell) F :=
  Filter.Germ.coe_eq.mpr (endpointComponent_change_lift_eventuallyEq hp rho F hF γ τ ell g)

/-- The associated bundle core of the observable quotient in coordinates. Its chart transitions
are the coordinate representation of the deck transformations. -/
noncomputable def observableLocalSystem
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (F : E → V)
    [FiniteDimensional ℂ (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) :
    VectorBundleCore ℂ B
      (Fin (Module.finrank ℂ
        (ObservableQuotient rho ell F)) → ℂ) E :=
  let coordinates := observableQuotientCoordinateRepresentation rho ell F hF
  hp.associatedCore coordinates.toContRepresentation.toMonoidHom.toHomUnits

/-- The observable quotient bundle is the associated core of its coordinate representation. -/
theorem observableLocalSystem_eq_associatedCore
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V) (F : E → V)
    [FiniteDimensional ℂ (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) :
    observableLocalSystem hp rho ell F hF =
      hp.associatedCore (observableQuotientCoordinateRepresentation rho ell F hF
        ).toContRepresentation.toMonoidHom.toHomUnits :=
  (rfl)

/-- The observable quotient chart has the domain of the underlying quotient chart. -/
@[simp]
theorem observableLocalSystem_baseSet
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V) (F : E → V)
    [FiniteDimensional ℂ (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z)) (e : E) :
    (observableLocalSystem hp rho ell F hF).baseSet e =
      (hp.isLocalHomeomorph.localInverseAt e).source := by
  rw [observableLocalSystem_eq_associatedCore, hp.associatedCore_baseSet]

section AssociatedLocalSystems

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- The rank-`dim V` local system on the base associated with the ambient representation.  Its
carrier is independent of the component chosen for `observableLocalSystem`. -/
noncomputable def ambientLocalSystem (rho : Representation ℂ G V) :
    VectorBundleCore ℂ B V E :=
  hp.associatedCore
    rho.toContRepresentation.toMonoidHom.toHomUnits

/-- The ambient bundle is the associated core of the ambient representation. -/
theorem ambientLocalSystem_eq_associatedCore (rho : Representation ℂ G V) :
    ambientLocalSystem hp rho =
      hp.associatedCore rho.toContRepresentation.toMonoidHom.toHomUnits :=
  (rfl)

/-- The ambient bundle chart has the domain of the underlying quotient chart. -/
@[simp]
theorem ambientLocalSystem_baseSet (rho : Representation ℂ G V) (e : E) :
    (ambientLocalSystem hp rho).baseSet e =
      (hp.isLocalHomeomorph.localInverseAt e).source := by
  rw [ambientLocalSystem_eq_associatedCore, hp.associatedCore_baseSet]

/-- The transition of the ambient local system is the original representation evaluated on the
deck change between the two quotient charts. -/
@[simp]
theorem ambientLocalSystem_coordChange_apply
    (rho : Representation ℂ G V) (e e' : E) (x : B) (v : V) :
    (ambientLocalSystem hp rho).coordChange e e' x v =
      rho (hp.deckChange e e' x) v := by
  rw [ambientLocalSystem,
    hp.associatedCore_coordChange,
    MonoidHom.coe_toHomUnits, ContRepresentation.toMonoidHom_apply,
    Representation.toContRepresentation_apply]

section Product

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- The ambient local system of a product representation has coordinatewise transition maps.
This is an ambient direct-sum statement only; it does not assert additivity of detected branch
ranks for an observable of the product. -/
theorem ambientLocalSystem_prod_coordChange_apply
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (e e' : E) (x : B) (v : V) (w : W) :
    (ambientLocalSystem hp (rho.prod sigma)).coordChange e e' x (v, w) =
      ((ambientLocalSystem hp rho).coordChange e e' x v,
        (ambientLocalSystem hp sigma).coordChange e e' x w) := by
  simp [Representation.prod_apply]

end Product

end AssociatedLocalSystems

/-- The transition of the observable quotient bundle applies the coordinate representation
to the deck change. -/
@[simp]
theorem observableLocalSystem_coordChange_apply
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (F : E → V)
    [FiniteDimensional ℂ (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (e e' : E) (x : B)
    (v : Fin (Module.finrank ℂ
      (ObservableQuotient rho ell F)) → ℂ) :
    (observableLocalSystem hp rho ell F hF).coordChange e e' x v =
      observableQuotientCoordinateRepresentation rho ell F hF
        (hp.deckChange e e' x) v := by
  rw [observableLocalSystem,
    hp.associatedCore_coordChange,
    MonoidHom.coe_toHomUnits, ContRepresentation.toMonoidHom_apply,
    Representation.toContRepresentation_apply]

/-- Every coordinate transition of the observable quotient equals the coordinate action
of the inverse deck element detected by some based loop. -/
theorem exists_observableLocalSystem_coordChange_eq_loopAction [PathConnectedSpace E]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (F : E → V)
    [FiniteDimensional ℂ (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (e e' : E) (x : B)
    (τ : p ⁻¹' {x}) :
    ∃ γ : FundamentalGroup B x,
      ∀ v : Fin (Module.finrank ℂ
        (ObservableQuotient rho ell F)) → ℂ,
      (observableLocalSystem hp rho ell F hF).coordChange e e' x v =
        observableQuotientCoordinateRepresentation rho ell F hF
          ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ v := by
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective
    τ (MulOpposite.op (hp.deckChange e e' x)⁻¹)
  have hγ' := congrArg MulOpposite.unop hγ
  refine ⟨γ, fun v ↦ ?_⟩
  rw [observableLocalSystem_coordChange_apply, hγ', MulOpposite.unop_op, inv_inv]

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
    endpointComponent hp γ.asHom τ ell F =ᶠ[𝓝 y]
      localComponent hp τ (rho.dual
        ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) F := by
  have hend : (hp.isCoveringMap.monodromy γ.asHom τ : E) =
      (hp.fundamentalGroupToMulOpposite τ γ).unop • (τ : E) := by
    exact (hp.unop_fundamentalGroupToMulOpposite_smul (e := τ) (γ := γ)).symm
  unfold endpointComponent
  rw [hend]
  have hpoint : p (τ : E) = y := τ.property
  simpa only [hpoint] using
    localComponent_change_lift_eventuallyEq hp rho F hF (τ : E) ell
      ((hp.fundamentalGroupToMulOpposite τ γ).unop)

/-- After a based loop, the endpoint germ is the initial-chart germ of the dual translate. -/
theorem endpointGerm_loop
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    {y : B} (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    endpointGerm hp γ.asHom τ ell F =
      localGerm hp τ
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
    endpointComponent hp γ.asHom τ ell F ∘
        p =ᶠ[𝓝 (τ : E)]
      fun z ↦ (rho.dual
        ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) (F z) := by
  have hcont : Filter.Tendsto p
      (𝓝 (τ : E)) (𝓝 y) :=
    hp.continuous.tendsto' _ _ (τ.property)
  exact ((endpointComponent_loop_eventuallyEq hp rho F hF τ ell γ).comp_tendsto hcont).trans
    (localComponent_comp_projection_eventuallyEq hp (τ : E)
      (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) F)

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
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (localComponent orbitCover τ₀ ell F) y := by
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
    (localComponent_comp_projection_eventuallyEq_of_mem_target orbitCover τ₀ ell F
      (e.map_source hy))

/-- The fixed endpoint representative of analytic continuation is holomorphic on a
neighborhood of the endpoint; the representative does not vary with the nearby base point. -/
theorem eventually_mdifferentiableAt_endpointComponent
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : ∀ᶠ z in 𝓝 ((orbitCover).isCoveringMap.monodromy γ τ : ℍ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ ell (F w)) z) :
    ∀ᶠ z in 𝓝 y,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (endpointComponent orbitCover γ τ ell F) z := by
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
    (hF : ∀ᶠ z in 𝓝 (liftPath(orbitCover, γ, τ) t),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ ell (F w)) z) :
    ∀ᶠ z in 𝓝 (γ t),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (pathLocalComponent orbitCover γ τ ell F t) z := by
  have hpoint := project_liftPath (orbitCover) γ τ t
  simpa only [pathLocalComponent, hpoint] using
    eventually_mdifferentiableAt_localComponent (Γ := Γ)
      (liftPath(orbitCover, γ, τ) t) ell F hF

end Fuchsian

end IsQuotientCoveringMap

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Lifting.Basic
public import TauCeti.Analysis.Complex.Fuchsian.CoarseQuotient
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.NumberTheory.ModularForms.UnboundedDenominators.ObservableComponentContinuation.Germs
public import TauCeti.Topology.Covering.AssociatedBundle

/-!
# Component continuation on quotient coverings

A local homeomorphism gives functions and germs in its inverse charts. A covering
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
The loop formulas below express this action on functions using the inverse dual action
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

/-- The representative in the inverse chart selected by `τ₀` at `p τ₀`. Only its
values on the source of the local inverse enter the local results. -/
noncomputable def localComponent {α : Type*}
    (τ₀ : E) (f : E → α) : B → α :=
  f ∘ hp.localInverseAt τ₀

/-- Evaluate the chart representative at a point of the base. -/
@[simp]
theorem localComponent_apply {α : Type*}
    (τ₀ : E) (f : E → α) (y : B) :
    localComponent hp τ₀ f y =
      f (hp.localInverseAt τ₀ y) :=
  (rfl)

/-- The function is evaluation after the chosen local inverse. -/
theorem localComponent_def {α : Type*}
    (τ₀ : E) (f : E → α) :
    localComponent hp τ₀ f = f ∘ hp.localInverseAt τ₀ :=
  (rfl)

/-- On pulling the chart representative back to the total space, it agrees locally with
the original function near each point of the inverse chart target. -/
theorem localComponent_comp_projection_eventuallyEq_of_mem_target
    {α : Type*}
    (τ₀ : E) (f : E → α) {τ : E}
    (hτ : τ ∈ (hp.localInverseAt τ₀).target) :
    localComponent hp τ₀ f ∘ p =ᶠ[𝓝 τ]
      f := by
  filter_upwards [hp.localInverseAt_comp_eventuallyEq continuousAt_id hτ
    (Eventually.of_forall fun _ ↦ rfl)] with z hz
  exact congrArg f hz

/-- Pulling the chart component selected by `τ₀` back to `E` recovers the original
function near `τ₀`. -/
theorem localComponent_comp_projection_eventuallyEq
    {α : Type*}
    (τ₀ : E) (f : E → α) :
    localComponent hp τ₀ f ∘ p =ᶠ[𝓝 τ₀]
      f :=
  localComponent_comp_projection_eventuallyEq_of_mem_target hp τ₀ f
    hp.self_mem_localInverseAt_target

/-- A continuous local right inverse to `p` through the chosen lift gives the same germ
as the local inverse chart. -/
theorem eventuallyEq_localComponent_of_localSection
    {α : Type*}
    {τ : E} {y : B}
    (s : B → E) (hs : ContinuousAt s y) (hsy : s y = τ)
    (hsection : p ∘ s =ᶠ[𝓝 y] id)
    (f : E → α) :
    f ∘ s =ᶠ[𝓝 y] localComponent hp τ f := by
  have hleft : ∀ᶠ z in 𝓝 τ, hp.localInverseAt τ (p z) = z := by
    simpa only [Filter.EventuallyEq, Function.comp_apply, id_eq] using
      hp.localInverseAt_comp_eventuallyEq (e := τ) continuousAt_id
        hp.self_mem_localInverseAt_target (Eventually.of_forall fun _ ↦ rfl)
  have htendsto : Tendsto s (𝓝 y) (𝓝 τ) := hsy ▸ hs
  rw [localComponent_def]
  exact (Filter.eventuallyEq_of_left_inv_of_right_inv hleft hsection htendsto).symm.fun_comp
    f

/-- The germ of a function in the inverse chart determined by a lift. -/
noncomputable def localGerm {α : Type*}
    {y : B} (τ : p ⁻¹' {y}) (f : E → α) :
    Filter.Germ (𝓝 y) α :=
  localComponent hp τ f

/-- The local germ is represented by the function in the chosen chart. -/
theorem localGerm_def
    {α : Type*}
    {y : B} (τ : p ⁻¹' {y})
    (f : E → α) :
    localGerm hp τ f = (localComponent hp τ f : Filter.Germ (𝓝 y) α) :=
  (rfl)

/-- Pulling the chart germ back along the local homeomorphism recovers the original component. -/
theorem localGerm_compTendsto {α : Type*}
    {y : B} (τ : p ⁻¹' {y}) (f : E → α) :
    (localGerm hp τ f).compTendsto p (hp.continuous.tendsto' _ _ τ.property) =
      (f : Filter.Germ (𝓝 (τ : E)) α) := by
  rw [localGerm_def, Filter.Germ.coe_compTendsto]
  exact Filter.Germ.coe_eq.mpr (hp.localComponent_comp_projection_eventuallyEq τ f)

end IsLocalHomeomorph

namespace IsCoveringMap

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
  {p : E → B} (hp : IsCoveringMap p)

open IsLocalHomeomorph

/-- The function in the chart selected by the endpoint of the lift of `γ` from `τ`. -/
noncomputable def endpointComponent {α : Type*}
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x})
    (f : E → α) : B → α :=
  localComponent hp.isLocalHomeomorph (hp.monodromy γ τ) f

/-- The endpoint component uses the chart of the lift selected by monodromy. -/
theorem endpointComponent_def
    {α : Type*}
    {x y : B} (γ : Path.Homotopic.Quotient x y) (τ : p ⁻¹' {x})
    (f : E → α) :
    endpointComponent hp γ τ f =
      localComponent hp.isLocalHomeomorph (hp.monodromy γ τ) f :=
  (rfl)

/-- The germ of the endpoint-chart component at the endpoint of the original path. -/
noncomputable def endpointGerm {α : Type*}
    {x y : B} (γ : Path.Homotopic.Quotient x y) (τ : p ⁻¹' {x})
    (f : E → α) : Filter.Germ (𝓝 y) α :=
  endpointComponent hp γ τ f

/-- The endpoint germ is represented by the endpoint component. -/
theorem endpointGerm_def
    {α : Type*}
    {x y : B} (γ : Path.Homotopic.Quotient x y) (τ : p ⁻¹' {x})
    (f : E → α) :
    endpointGerm hp γ τ f =
      (endpointComponent hp γ τ f : Filter.Germ (𝓝 y) α) :=
  (rfl)

/-- The endpoint of the lifted constant path uses the initial chart. -/
@[simp]
theorem endpointComponent_refl {α : Type*}
    {x : B} (τ : p ⁻¹' {x}) (f : E → α) :
    endpointComponent hp (.refl x) τ f = localComponent hp.isLocalHomeomorph τ f := by
  rw [endpointComponent_def, hp.monodromy_refl, id_eq]

/-- Lifting a concatenation starts the second leg at the first lifted endpoint. -/
theorem endpointComponent_trans {α : Type*}
    {x y z : B} (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z)
    (τ : p ⁻¹' {x}) (f : E → α) :
    endpointComponent hp (γ.trans δ) τ f = endpointComponent hp δ (hp.monodromy γ τ) f := by
  rw [endpointComponent_def, endpointComponent_def, hp.monodromy_trans_apply]

/-- The endpoint germ of the constant path is the initial chart germ. -/
@[simp]
theorem endpointGerm_refl {α : Type*}
    {x : B} (τ : p ⁻¹' {x}) (f : E → α) :
    endpointGerm hp (.refl x) τ f = localGerm hp.isLocalHomeomorph τ f := by
  rw [endpointGerm_def, localGerm_def, endpointComponent_refl]

/-- The endpoint germ of a concatenation uses the first lifted endpoint on the second leg. -/
theorem endpointGerm_trans {α : Type*}
    {x y z : B} (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z)
    (τ : p ⁻¹' {x}) (f : E → α) :
    endpointGerm hp (γ.trans δ) τ f = endpointGerm hp δ (hp.monodromy γ τ) f := by
  rw [endpointGerm_def, endpointGerm_def, endpointComponent_trans]

/-- Paths homotopic relative to their endpoints give the same endpoint chart representative. -/
theorem endpointComponent_eq_of_homotopic
    {α : Type*}
    {x y : B} {γ δ : Path x y} (h : γ.Homotopic δ)
    (τ : p ⁻¹' {x})
    (f : E → α) :
    endpointComponent hp (.mk γ) τ f =
      endpointComponent hp (.mk δ) τ f := by
  exact congrArg (fun η ↦ endpointComponent hp η τ f) (Path.Homotopic.Quotient.eq.mpr h)

/-- At each parameter `t`, compose the function with the local inverse chart selected by
the lifted point over `γ t`. -/
noncomputable def pathLocalComponent
    {α : Type*}
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (f : E → α) (t : I) : B → α :=
  localComponent hp.isLocalHomeomorph (liftPath(hp, γ, τ) t) f

/-- The component at a path parameter is evaluated in the chart of the lifted point. -/
theorem pathLocalComponent_def
    {α : Type*}
    {x y : B} (γ : Path x y) (τ : p ⁻¹' {x})
    (f : E → α) (t : I) :
    pathLocalComponent hp γ τ f t =
      localComponent hp.isLocalHomeomorph (liftPath(hp, γ, τ) t) f :=
  (rfl)

/-- The lifted-path family starts in the chart of the initial lift. -/
@[simp]
theorem pathLocalComponent_zero {α : Type*}
    {x y : B} (γ : Path x y) (τ : p ⁻¹' {x})
    (f : E → α) :
    pathLocalComponent hp γ τ f 0 = localComponent hp.isLocalHomeomorph τ f := by
  rw [pathLocalComponent_def, hp.liftPath_zero]

/-- The function germ at a point of the path, in the chart of its actual lift. -/
noncomputable def pathLocalGerm
    {α : Type*}
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (f : E → α) (t : I) : Filter.Germ (𝓝 (γ t)) α :=
  pathLocalComponent hp γ τ f t

/-- The germ at a path parameter is represented by its local component. -/
theorem pathLocalGerm_def
    {α : Type*}
    {x y : B} (γ : Path x y) (τ : p ⁻¹' {x})
    (f : E → α) (t : I) :
    pathLocalGerm hp γ τ f t =
      (pathLocalComponent hp γ τ f t : Filter.Germ (𝓝 (γ t)) α) :=
  (rfl)

/-- Near any fixed parameter, its fixed representative and the representative selected
at a nearby parameter agree as germs at that nearby base-path point. -/
theorem eventually_coe_pathLocalComponent_eq_pathLocalGerm
    {α : Type*}
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (f : E → α) (t : I) :
    ∀ᶠ u in 𝓝 t,
      (pathLocalComponent hp γ τ f t : Filter.Germ (𝓝 (γ u)) α) =
        pathLocalGerm hp γ τ f u := by
  let e := hp.isLocalHomeomorph.localInverseAt
    (liftPath(hp, γ, τ) t)
  have hpoint := hp.apply_liftPath γ τ t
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
    {α : Type*}
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (f : E → α) :
    pathLocalComponent hp γ τ f 1 =
      endpointComponent hp (.mk γ) τ f := by
  unfold pathLocalComponent endpointComponent
  rw [hp.coe_monodromy_mk γ τ]

end IsCoveringMap

namespace IsQuotientCoveringMap

open IsLocalHomeomorph IsCoveringMap

section QuotientCovering

variable {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
  {p : E → B} (hp : IsQuotientCoveringMap p G)

/-- Changing the chosen lift by `g` changes the quotient-chart scalar germ by the
contragredient action of `g⁻¹`. The equality of representatives holds near `p τ₀`. -/
theorem localComponent_smul_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (τ₀ : E) (ell : Module.Dual k V) (g : G) :
    localComponent hp.isLocalHomeomorph (g • τ₀) (fun z ↦ ell (F z)) =ᶠ[𝓝 (p τ₀)]
      localComponent hp.isLocalHomeomorph τ₀ (fun z ↦ (rho.dual g⁻¹ ell) (F z)) := by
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

/-- Moving the initial lift by `g` moves the monodromy endpoint by the same deck element, so near
`y` the endpoint chart component for `ell` at the translated lift equals the one for
`rho.dual g⁻¹ ell` at the original lift. -/
theorem endpointComponent_toPermFiber_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual k V) (g : G) :
    endpointComponent hp.isCoveringMap γ
        (hp.toPermFiber x g τ) (fun z ↦ ell (F z)) =ᶠ[𝓝 y]
      endpointComponent hp.isCoveringMap γ τ (fun z ↦ (rho.dual g⁻¹ ell) (F z)) := by
  have hend :
      (hp.isCoveringMap.monodromy γ
          (hp.toPermFiber x g τ) : E) =
        g • (hp.isCoveringMap.monodromy γ τ : E) := by
    rw [hp.monodromy_toPermFiber, hp.toPermFiber_apply_apply_coe]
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
    endpointGerm hp.isCoveringMap γ (hp.toPermFiber x g τ) (fun z ↦ ell (F z)) =
      endpointGerm hp.isCoveringMap γ τ (fun z ↦ (rho.dual g⁻¹ ell) (F z)) := by
  rw [endpointGerm_def, endpointGerm_def]
  exact Filter.Germ.coe_eq.mpr (endpointComponent_toPermFiber_eventuallyEq hp rho F hF γ τ ell g)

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

/-- The endpoint representative around a loop agrees locally with the representative indexed
by the contragredient action of the inverse detected deck element.  This fixes both the
left-action convention upstairs and the opposite multiplication convention on loops. -/
theorem endpointComponent_loop_eventuallyEq
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {y : B}
    (τ : p ⁻¹' {y})
    (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    endpointComponent hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z)) =ᶠ[𝓝 y]
      localComponent hp.isLocalHomeomorph τ
        (fun z ↦ (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) (F z)) := by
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
    endpointGerm hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z)) =
      localGerm hp.isLocalHomeomorph τ
        (fun z ↦ (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) (F z)) := by
  rw [endpointGerm_def, localGerm_def]
  exact Filter.Germ.coe_eq.mpr (endpointComponent_loop_eventuallyEq hp rho F hF τ ell γ)

/-- The germ of a loop endpoint pulls back to the component germ of the dual translate. -/
theorem endpointGerm_loop_compTendsto
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    (endpointGerm hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z))).compTendsto p
      (hp.continuous.tendsto' _ _ τ.property) =
      componentGermMap (τ : E) F
        (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) := by
  rw [endpointGerm_loop hp rho F hF τ ell γ, localGerm_compTendsto, componentGermMap_apply]

/-- Pulling back the endpoint germ of a based loop gives an element of the cyclic germ range. -/
theorem endpointGerm_loop_compTendsto_mem_cyclicGermRange
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) (γ : FundamentalGroup B y) :
    (endpointGerm hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z))).compTendsto p
      (hp.continuous.tendsto' _ _ τ.property) ∈ cyclicGermRange rho ell (τ : E) F := by
  rw [endpointGerm_loop_compTendsto hp rho F hF τ ell γ]
  rw [cyclicGermRange_eq_span_dualOrbitGermSet]
  exact Submodule.subset_span ((mem_dualOrbitGermSet_iff rho ell _ F).2 ⟨_, rfl⟩)

/-- In a path-connected total space, the pullbacks of based-loop endpoint germs are exactly
the component germs indexed by the dual orbit. -/
theorem range_endpointGerm_loop_compTendsto [PathConnectedSpace E]
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) :
    Set.range (fun γ : FundamentalGroup B y ↦
      (endpointGerm hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z))).compTendsto p
        (hp.continuous.tendsto' _ _ τ.property)) = dualOrbitGermSet rho ell (τ : E) F := by
  apply Set.Subset.antisymm
  · rintro germ ⟨γ, hγ⟩
    exact (mem_dualOrbitGermSet_iff rho ell _ F).2
      ⟨_, (endpointGerm_loop_compTendsto hp rho F hF τ ell γ).symm.trans hγ⟩
  · intro germ hgerm
    obtain ⟨g, hg⟩ := (mem_dualOrbitGermSet_iff rho ell _ F).1 hgerm
    obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective τ (MulOpposite.op g⁻¹)
    have hdeck : ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ = g := by
      rw [hγ, MulOpposite.unop_op, inv_inv]
    refine ⟨γ, (endpointGerm_loop_compTendsto hp rho F hF τ ell γ).trans ?_⟩
    rwa [hdeck]

/-- In a path-connected total space, the cyclic germ range is spanned by the pullbacks of
the endpoint germs of all based loops. This is the algebraic span of the chart germs. -/
theorem cyclicGermRange_eq_span_range_endpointGerm_loop_compTendsto [PathConnectedSpace E]
    {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (rho : Representation k G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z)) {y : B}
    (τ : p ⁻¹' {y}) (ell : Module.Dual k V) :
    cyclicGermRange rho ell (τ : E) F =
      Submodule.span k (Set.range (fun γ : FundamentalGroup B y ↦
        (endpointGerm hp.isCoveringMap γ.asHom τ (fun z ↦ ell (F z))).compTendsto p
          (hp.continuous.tendsto' _ _ τ.property))) := by
  rw [range_endpointGerm_loop_compTendsto hp rho F hF τ ell,
    cyclicGermRange_eq_span_dualOrbitGermSet]

end QuotientCovering

end IsQuotientCoveringMap

/-! ### Holomorphic components for a free Fuchsian action -/

namespace TauCeti.UpperHalfPlane

open IsLocalHomeomorph IsCoveringMap

section Fuchsian

variable {Γ : Subgroup PSL(2, ℝ)} [ProperlyDiscontinuousSMul Γ ℍ] [IsCancelSMul Γ ℍ]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℂ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

local notation "orbitCover" =>
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ))

/-- Neighborhood holomorphy upstairs descends to neighborhood holomorphy of the one fixed
quotient-chart representative selected by `τ₀`. -/
theorem eventually_mdifferentiableAt_localComponent
    (τ₀ : ℍ) (f : ℍ → M')
    (hF : ∀ᶠ τ in 𝓝 τ₀, MDifferentiableAt 𝓘(ℂ) I' f τ) :
    ∀ᶠ y in 𝓝 (Quotient.mk (orbitRel Γ ℍ) τ₀),
      MDifferentiableAt 𝓘(ℂ) I' (localComponent (orbitCover).isLocalHomeomorph τ₀ f) y := by
  let e := (orbitCover).isLocalHomeomorph.localInverseAt τ₀
  have hy : Quotient.mk (orbitRel Γ ℍ) τ₀ ∈ e.source :=
    (orbitCover).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hnear : ∀ᶠ y in 𝓝 (Quotient.mk (orbitRel Γ ℍ) τ₀),
      MDifferentiableAt 𝓘(ℂ) I' f (e y) := by
    apply (e.continuousAt hy).eventually
    simpa only [e, (orbitCover).isLocalHomeomorph.localInverseAt_apply_self]
      using hF
  filter_upwards [e.open_source.mem_nhds hy, hnear] with y hy hFy
  have hproj := (orbitCover).isLocalHomeomorph.apply_localInverseAt_of_mem hy
  rw [← hproj]
  apply Subgroup.mdifferentiableAt_of_comp_quotientMk (IsCancelSMul.stabilizer_eq_bot (e y))
  exact hFy.congr_of_eventuallyEq
    (localComponent_comp_projection_eventuallyEq_of_mem_target (orbitCover).isLocalHomeomorph
      τ₀ f (e.map_source hy))

/-- If the function is holomorphic near the lifted endpoint, the endpoint chart
representative is holomorphic near the endpoint downstairs. -/
theorem eventually_mdifferentiableAt_endpointComponent
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (f : ℍ → M')
    (hF : ∀ᶠ z in 𝓝 ((orbitCover).isCoveringMap.monodromy γ τ : ℍ),
      MDifferentiableAt 𝓘(ℂ) I' f z) :
    ∀ᶠ z in 𝓝 y,
      MDifferentiableAt 𝓘(ℂ) I' (endpointComponent (orbitCover).isCoveringMap γ τ f) z := by
  have hend : Quotient.mk (orbitRel Γ ℍ) ((orbitCover).isCoveringMap.monodromy γ τ : ℍ) = y :=
    ((orbitCover).isCoveringMap.monodromy γ τ).property
  simpa only [endpointComponent, hend] using
    eventually_mdifferentiableAt_localComponent (Γ := Γ)
      ((orbitCover).isCoveringMap.monodromy γ τ) f hF

/-- For each fixed path parameter, its fixed quotient-chart representative is holomorphic
on a neighborhood of the corresponding base-path point. -/
theorem eventually_mdifferentiableAt_pathLocalComponent
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (f : ℍ → M')
    (t : I)
    (hF : ∀ᶠ z in 𝓝 (liftPath((orbitCover).isCoveringMap, γ, τ) t),
      MDifferentiableAt 𝓘(ℂ) I' f z) :
    ∀ᶠ z in 𝓝 (γ t),
      MDifferentiableAt 𝓘(ℂ) I'
        (pathLocalComponent (orbitCover).isCoveringMap γ τ f t) z := by
  have hpoint := (orbitCover).isCoveringMap.apply_liftPath γ τ t
  simpa only [pathLocalComponent, hpoint] using
    eventually_mdifferentiableAt_localComponent (Γ := Γ)
      (liftPath((orbitCover).isCoveringMap, γ, τ) t) f hF

end Fuchsian

end TauCeti.UpperHalfPlane

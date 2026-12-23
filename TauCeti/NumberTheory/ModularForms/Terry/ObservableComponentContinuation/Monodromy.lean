/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Analysis.Complex.Fuchsian.LevelTwo.Basic
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.NumberTheory.ModularForms.Terry.ObservableComponentContinuation.Germs
public import TauCeti.Topology.Covering.AssociatedBundle

/-!
# Component continuation on the level-two modular curve

A quotient covering gives local scalar components and germs, a lifted-path description
of their gluing, and an observable local system with explicit coordinate transitions and
loop formulas. For the left action upstairs, loop concatenation corresponds to
multiplication in the opposite deck group. We specialize the differentiability statements
to free, properly discontinuous Fuchsian actions, including the effective level-two action.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*,
  J. Amer. Math. Soc. 38 (2025), arXiv:2109.09040v4, §7.3, pp. 52–53 (preprint).

At weight zero, Definition 7.3.1 gives equivariance for the left action on the upper half-plane.
The paragraph preceding Theorem 7.3.3 restricts the multiplier to the effective level-two group.
The loop formulas below express this action on scalar components using the inverse dual action
at the deck element of the lifted endpoint.
-/

public section

open Function Topology unitInterval
open MulAction UpperHalfPlane
open scoped MatrixGroups Manifold

namespace TauCeti.ObservableComponentContinuation

/-! ### Actual local component germs on the quotient -/

section QuotientCovering

variable {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
  {p : E → B} (hp : IsQuotientCoveringMap p G)

omit [TopologicalSpace E] [TopologicalSpace B] in
private theorem projection_fiber {y : B}
    (τ : p ⁻¹' {y}) :
    p (τ : E) = y :=
  τ.property

/-- The scalar branch in the quotient neighbourhood selected by the lift `τ₀`.  Outside the
domain of that local inverse its value is irrelevant. Under neighborhood holomorphy
upstairs, its germ at the orbit of `τ₀` is the actual local holomorphic component germ. -/
noncomputable def coveringLocalComponent {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : E) (ell : Module.Dual ℂ V) (F : E → V) : B → ℂ :=
  fun y ↦ ell (F (hp.isLocalHomeomorph.localInverseAt τ₀ y))

/-- Evaluate the scalar chart representative at a point of the base. -/
@[simp]
theorem coveringLocalComponent_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : E) (ell : Module.Dual ℂ V) (F : E → V) (y : B) :
    coveringLocalComponent hp τ₀ ell F y =
      ell (F (hp.isLocalHomeomorph.localInverseAt τ₀ y)) :=
  (rfl)

/-- The fixed chart selected by `τ₀` recovers the scalar component near every point of its
upstairs domain, rather than selecting a new chart at that point. -/
theorem coveringLocalComponent_comp_projection_eventuallyEq_of_mem_target
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : E) (ell : Module.Dual ℂ V) (F : E → V) {τ : E}
    (hτ : τ ∈ (hp.isLocalHomeomorph.localInverseAt τ₀).target) :
    coveringLocalComponent hp τ₀ ell F ∘ p =ᶠ[𝓝 τ]
      fun z ↦ ell (F z) := by
  have hinv := hp.isLocalHomeomorph.localInverseAt_comp_eventuallyEq
    (e := τ₀) (z := τ) (Continuous.continuousAt continuous_id) hτ
    (Filter.EventuallyEq.rfl :
      p ∘ id =ᶠ[𝓝 τ]
        p)
  filter_upwards [hinv] with z hz
  simp only [Function.comp_apply, id_eq] at hz ⊢
  rw [coveringLocalComponent, hz]

/-- Pulling the quotient-chart branch selected by `τ₀` back to `E` recovers the original
scalar component near `τ₀`. -/
theorem coveringLocalComponent_comp_projection_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : E) (ell : Module.Dual ℂ V) (F : E → V) :
    coveringLocalComponent hp τ₀ ell F ∘ p =ᶠ[𝓝 τ₀]
      fun τ ↦ ell (F τ) :=
  coveringLocalComponent_comp_projection_eventuallyEq_of_mem_target hp τ₀ ell F
    hp.isLocalHomeomorph.self_mem_localInverseAt_target

/-- The scalar quotient germ is independent of the local quotient chart.  Any continuous local
section through the chosen lift that is a right inverse to the quotient projection gives the
same germ as the native `localInverseAt` chart. -/
theorem coveringLocalComponent_eq_of_localSection
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {τ : E} {y : B}
    (s : B → E) (hs : ContinuousAt s y) (hsy : s y = τ)
    (hsection : p ∘ s =ᶠ[𝓝 y] id)
    (ell : Module.Dual ℂ V) (F : E → V) :
    (fun z ↦ ell (F (s z))) =ᶠ[𝓝 y] coveringLocalComponent hp τ ell F := by
  have hy : p τ = y := by
    simpa only [Function.comp_apply, id_eq, hsy] using hsection.eq_of_nhds
  let e := hp.isLocalHomeomorph.localInverseAt τ
  have hySource : y ∈ e.source := by
    rw [← hy]
    exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hsTarget : ∀ᶠ z in 𝓝 y, s z ∈ e.target := by
    apply hs.eventually
    rw [hsy]
    exact e.open_target.mem_nhds
      hp.isLocalHomeomorph.self_mem_localInverseAt_target
  filter_upwards [hsTarget, e.open_source.mem_nhds hySource, hsection]
      with z hsz hzSource hzSection
  simp only [Function.comp_apply, id_eq] at hzSection
  apply congrArg (fun w ↦ ell (F w))
  apply hp.isLocalHomeomorph.injOn_localInverseAt_target
  · exact hsz
  · exact e.map_source hzSource
  · exact hzSection.trans
      (hp.isLocalHomeomorph.apply_localInverseAt_of_mem hzSource).symm

/-- The endpoint lift selected by a homotopy class of paths in the base space. The native
covering monodromy ensures homotopy invariance. -/
noncomputable def coveringPathEndpointLift {x y : B}
    (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x}) :
    p ⁻¹' {y} :=
  hp.isCoveringMap.monodromy γ τ

/-- The endpoint chart representative selected by lifting `γ` from `τ`.
For arbitrary `F` this is a representative identity; neighborhood holomorphy and the
local gluing theorem below give the analytic-continuation interpretation. The chart is selected
by the endpoint of the uniquely lifted
path, rather than an independently postulated transport. -/
noncomputable def coveringEndpointComponent {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : E → V) : B → ℂ :=
  coveringLocalComponent hp (coveringPathEndpointLift hp γ τ) ell F

/-- The germ of the endpoint-chart component at the endpoint of the original path. -/
noncomputable def coveringEndpointGerm {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : B} (γ : Path.Homotopic.Quotient x y) (τ : p ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : E → V) : Filter.Germ (𝓝 y) ℂ :=
  coveringEndpointComponent hp γ τ ell F

/-- The scalar germ at a base point determined by a lift and a dual vector. -/
noncomputable def coveringLocalGerm {V : Type*} [AddCommGroup V] [Module ℂ V]
    {y : B} (τ : p ⁻¹' {y}) (ell : Module.Dual ℂ V) (F : E → V) :
    Filter.Germ (𝓝 y) ℂ :=
  coveringLocalComponent hp τ ell F

/-- Homotopic paths relative to their endpoints give exactly the same endpoint
representative. Under neighborhood holomorphy along the lift this represents a continued germ. -/
theorem coveringPathEndpointComponent_eq_of_homotopicRel
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : B} {γ δ : Path x y} (h : γ.Homotopic δ)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : E → V) :
    coveringEndpointComponent hp (.mk γ) τ ell F =
      coveringEndpointComponent hp (.mk δ) τ ell F := by
  exact congrArg (fun η ↦ coveringEndpointComponent hp η τ ell F) (Quotient.sound h)

/-- The native lift of a representative path, starting at the chosen point of the fibre.  This
is the path whose endpoint is used in `coveringEndpointComponent`; exposing it makes the
whole lifted path available. The holomorphic gluing theorem below supplies the analytic
continuation data under neighborhood holomorphy. -/
noncomputable def coveringLiftedPathAlongPath {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x}) : C(I, E) :=
  hp.isCoveringMap.liftPath γ.toContinuousMap τ (by
    simpa using τ.property.symm)

/-- The native lifted path projects to the original path at every parameter. -/
theorem coveringLiftedPathAlongPath_lifts {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x}) :
    p ∘ coveringLiftedPathAlongPath hp γ τ = γ := by
  exact hp.isCoveringMap.liftPath_lifts
    γ.toContinuousMap (τ : E) (by simpa using τ.property.symm)

/-- The native lift starts at the selected point of the initial fibre. -/
@[simp]
theorem coveringLiftedPathAlongPath_zero {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x}) :
    coveringLiftedPathAlongPath hp γ τ 0 = τ := by
  exact hp.isCoveringMap.liftPath_zero
    γ.toContinuousMap (τ : E) (by simpa using τ.property.symm)

/-- The endpoint of the native lift is definitionally the endpoint used by monodromy. -/
@[simp]
theorem coveringLiftedPathAlongPath_one {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x}) :
    coveringLiftedPathAlongPath hp γ τ 1 = coveringPathEndpointLift hp (.mk γ) τ := (rfl)

/-- The path-indexed family of scalar quotient representatives obtained from the native lifted
path.  At parameter `t`, its quotient chart is centred at the actual lift of `γ t`. -/
noncomputable def coveringPathLocalComponent
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : E → V) (t : I) : B → ℂ :=
  coveringLocalComponent hp (coveringLiftedPathAlongPath hp γ τ t) ell F

/-- At every parameter, one fixed native quotient chart represents the lifted path on a whole
parameter neighbourhood. Together with `coveringPathLocalGerm_gluing` and neighborhood holomorphy,
this yields locally
compatible analytic branches. The present statement alone is an inverse-chart identity. -/
theorem coveringPathLocalInverse_comp_eventuallyEq_lift
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x}) (t : I) :
    (hp.isLocalHomeomorph.localInverseAt
        (coveringLiftedPathAlongPath hp γ τ t)) ∘ γ =ᶠ[𝓝 t]
      coveringLiftedPathAlongPath hp γ τ := by
  have hinv :=
    hp.isLocalHomeomorph.localInverseAt_comp_eventuallyEq
      (e := coveringLiftedPathAlongPath hp γ τ t)
      (z := coveringLiftedPathAlongPath hp γ τ t) (φ := id)
      continuousAt_id
      hp.isLocalHomeomorph.self_mem_localInverseAt_target
      (Filter.EventuallyEq.rfl :
        p ∘ id =ᶠ[
          𝓝 (coveringLiftedPathAlongPath hp γ τ t)]
            p)
  have hpath := hinv.comp_tendsto
    (coveringLiftedPathAlongPath hp γ τ).continuous.continuousAt
  filter_upwards [hpath] with u hu
  simp only [Function.comp_apply, id_eq] at hu ⊢
  rw [← congrFun (coveringLiftedPathAlongPath_lifts hp γ τ) u]
  exact hu

/-- The scalar component germ at a point of the path, in the chart of its actual lift. -/
noncomputable def coveringPathLocalGerm
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : E → V) (t : I) : Filter.Germ (𝓝 (γ t)) ℂ :=
  coveringPathLocalComponent hp γ τ ell F t

/-- The path component germ is represented by the corresponding local chart component. -/
@[simp]
theorem coveringPathLocalGerm_eq_coe
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : E → V) (t : I) :
    coveringPathLocalGerm hp γ τ ell F t =
      (coveringPathLocalComponent hp γ τ ell F t : Filter.Germ (𝓝 (γ t)) ℂ) :=
  (rfl)

/-- Near any fixed parameter, its fixed representative and the representative selected
at a nearby parameter agree as germs at that nearby base-path point. This is a germ
comparison, rather than only an equality of inverse-chart values along the lift. -/
theorem coveringPathLocalGerm_gluing
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : E → V) (t : I) :
    ∀ᶠ u in 𝓝 t,
      (coveringPathLocalComponent hp γ τ ell F t : Filter.Germ (𝓝 (γ u)) ℂ) =
        coveringPathLocalGerm hp γ τ ell F u := by
  let e := hp.isLocalHomeomorph.localInverseAt
    (coveringLiftedPathAlongPath hp γ τ t)
  have ht : γ t ∈ e.source := by
    rw [← congrFun (coveringLiftedPathAlongPath_lifts hp γ τ) t]
    exact hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hsource : ∀ᶠ u in 𝓝 t, γ u ∈ e.source :=
    γ.continuous.continuousAt.eventually (e.open_source.mem_nhds ht)
  filter_upwards [hsource, coveringPathLocalInverse_comp_eventuallyEq_lift hp γ τ t]
    with u hu hvalue
  rw [coveringPathLocalGerm_eq_coe]
  apply Filter.Germ.coe_eq.mpr
  -- The fixed representative is the scalar component composed with the chart inverse.
  change (fun z ↦ ell (F (e z))) =ᶠ[𝓝 (γ u)] coveringPathLocalComponent hp γ τ ell F u
  apply coveringLocalComponent_eq_of_localSection hp e (e.continuousAt hu) hvalue
  filter_upwards [e.open_source.mem_nhds hu] with z hz
  exact hp.isLocalHomeomorph.apply_localInverseAt_of_mem hz

/-- The terminal member of the overlap-compatible lifted-path germ family is the continuation
assigned to the original representative path. -/
theorem coveringPathLocalComponent_one
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : B} (γ : Path x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : E → V) :
    coveringPathLocalComponent hp γ τ ell F 1 =
      coveringEndpointComponent hp (.mk γ) τ ell F := by
  simp only [coveringPathLocalComponent, coveringEndpointComponent, coveringLiftedPathAlongPath_one]

/-- Changing the chosen lift by `g` changes the quotient-chart scalar germ by the
contragredient action of `g⁻¹`. This is an equivariant representative identity; neighborhood
holomorphy supplies its analytic interpretation. -/
theorem coveringLocalComponent_change_lift_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (τ₀ : E) (ell : Module.Dual ℂ V) (g : G) :
    coveringLocalComponent hp (g • τ₀) ell F =ᶠ[𝓝 (p τ₀)]
      coveringLocalComponent hp τ₀ (rho.dual g⁻¹ ell) F := by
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
  -- Evaluate both fixed chart representatives at the same point of the quotient.
  change ell (F (hp.isLocalHomeomorph.localInverseAt (g • τ₀) y)) =
    (rho.dual g⁻¹ ell) (F (hp.isLocalHomeomorph.localInverseAt τ₀ y))
  rw [← hlift, hF]
  simp [Representation.dual_apply, Module.Dual.transpose_apply]

/-- Changing the initial lift commutes with continuation along every path.  The native covering
monodromy changes the endpoint lift by the same deck element, and the resulting quotient-chart
germ is conjugated by the explicit contragredient transport. -/
theorem coveringEndpointComponent_change_lift_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x})
    (ell : Module.Dual ℂ V) (g : G) :
    coveringEndpointComponent hp γ
        (hp.toPermFiber x g τ) ell F =ᶠ[𝓝 y]
      coveringEndpointComponent hp γ τ (rho.dual g⁻¹ ell) F := by
  have hend :
      (coveringPathEndpointLift hp γ
          (hp.toPermFiber x g τ) : E) =
        g • (coveringPathEndpointLift hp γ τ : E) := by
    exact congrArg Subtype.val
      (hp.monodromy_toPermFiber (e := τ) (g := g) (γ := γ))
  unfold coveringEndpointComponent
  rw [hend]
  simpa only [projection_fiber (coveringPathEndpointLift hp γ τ)] using
    coveringLocalComponent_change_lift_eventuallyEq hp rho F hF
      (coveringPathEndpointLift hp γ τ : E) ell g

/-- Changing the initial lift transforms the endpoint germ by the contragredient action. -/
theorem coveringEndpointGerm_change_lift
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (F : E → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    {x y : B} (γ : Path.Homotopic.Quotient x y)
    (τ : p ⁻¹' {x}) (ell : Module.Dual ℂ V) (g : G) :
    coveringEndpointGerm hp γ (hp.toPermFiber x g τ) ell F =
      coveringEndpointGerm hp γ τ (rho.dual g⁻¹ ell) F :=
  Filter.Germ.coe_eq.mpr (coveringEndpointComponent_change_lift_eventuallyEq hp rho F hF γ τ ell g)

/-- The algebraic local system of the observable quotient. Its standard model fibre
has exactly the finrank of `C_ell / (C_ell ∩ N_F)`. Covering-action equivariance and scalar
holomorphy identify its transport with continuation of component germs. -/
noncomputable def coveringObservableLocalSystem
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

section AssociatedLocalSystems

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- The rank-`dim V` local system on the base associated with the ambient representation.  Its
carrier is independent of any observable component; in particular it is not identified with the
possibly smaller detected branch local system below. -/
noncomputable def coveringAmbientLocalSystem (rho : Representation ℂ G V) :
    VectorBundleCore ℂ B V E :=
  hp.associatedCore
    rho.toContRepresentation.toMonoidHom.toHomUnits

/-- The transition of the ambient local system is the original representation evaluated on the
deck change between the two quotient charts. -/
@[simp]
theorem coveringAmbientLocalSystem_coordChange_apply
    (rho : Representation ℂ G V) (e e' : E) (x : B) (v : V) :
    (coveringAmbientLocalSystem hp rho).coordChange e e' x v =
      rho (hp.deckChange e e' x) v := by
  rw [coveringAmbientLocalSystem,
    hp.associatedCore_coordChange,
    MonoidHom.coe_toHomUnits, ContRepresentation.toMonoidHom_apply,
    Representation.toContRepresentation_apply]

section Product

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- The ambient local system of a product representation has coordinatewise transition maps.
This is an ambient direct-sum statement only; it does not assert additivity of detected branch
ranks for an observable of the product. -/
theorem coveringAmbientLocalSystem_prod_coordChange_apply
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (e e' : E) (x : B) (v : V) (w : W) :
    (coveringAmbientLocalSystem hp (rho.prod sigma)).coordChange e e' x (v, w) =
      ((coveringAmbientLocalSystem hp rho).coordChange e e' x v,
        (coveringAmbientLocalSystem hp sigma).coordChange e e' x w) := by
  simp [Representation.prod_apply]

end Product

end AssociatedLocalSystems

/-- The transition of the observable continuation local system is precisely its detected-rank
quotient representation evaluated on the same deck change. -/
@[simp]
theorem coveringObservableLocalSystem_coordChange_apply
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (F : E → V)
    [FiniteDimensional ℂ (ObservableQuotient rho ell F)]
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (e e' : E) (x : B)
    (v : Fin (Module.finrank ℂ
      (ObservableQuotient rho ell F)) → ℂ) :
    (coveringObservableLocalSystem hp rho ell F hF).coordChange e e' x v =
      observableQuotientCoordinateRepresentation rho ell F hF
        (hp.deckChange e e' x) v := by
  rw [coveringObservableLocalSystem,
    hp.associatedCore_coordChange,
    MonoidHom.coe_toHomUnits, ContRepresentation.toMonoidHom_apply,
    Representation.toContRepresentation_apply]

/-- Every coordinate transition of the observable quotient equals the coordinate action
of the inverse deck element detected by some based loop. -/
theorem exists_coveringObservableLocalSystem_coordChange_eq_loopAction [PathConnectedSpace E]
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
      (coveringObservableLocalSystem hp rho ell F hF).coordChange e e' x v =
        observableQuotientCoordinateRepresentation rho ell F hF
          ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ v := by
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective
    τ (MulOpposite.op (hp.deckChange e e' x)⁻¹)
  have hγ' := congrArg MulOpposite.unop hγ
  refine ⟨γ, fun v ↦ ?_⟩
  rw [coveringObservableLocalSystem_coordChange_apply, hγ', MulOpposite.unop_op, inv_inv]

/-- The endpoint representative around a loop is the germ indexed
by the contragredient action of the inverse detected deck element.  This fixes both the
left-action convention upstairs and the opposite multiplication convention on loops. -/
theorem coveringEndpointComponent_loop_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {y : B}
    (τ : p ⁻¹' {y})
    (ell : Module.Dual ℂ V) (γ : FundamentalGroup B y) :
    coveringEndpointComponent hp γ.asHom τ ell F =ᶠ[𝓝 y]
      coveringLocalComponent hp τ (rho.dual
        ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) F := by
  have hend : (coveringPathEndpointLift hp γ.asHom τ : E) =
      (hp.fundamentalGroupToMulOpposite τ γ).unop • (τ : E) := by
    exact (hp.unop_fundamentalGroupToMulOpposite_smul (e := τ) (γ := γ)).symm
  unfold coveringEndpointComponent
  rw [hend]
  simpa only [projection_fiber τ] using
    coveringLocalComponent_change_lift_eventuallyEq hp rho F hF (τ : E) ell
      ((hp.fundamentalGroupToMulOpposite τ γ).unop)

/-- After a based loop, the endpoint germ is the initial-chart germ of the dual translate. -/
theorem coveringEndpointGerm_loop
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (F : E → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    {y : B} (τ : p ⁻¹' {y}) (ell : Module.Dual ℂ V) (γ : FundamentalGroup B y) :
    coveringEndpointGerm hp γ.asHom τ ell F =
      coveringLocalGerm hp τ
        (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) F :=
  Filter.Germ.coe_eq.mpr (coveringEndpointComponent_loop_eventuallyEq hp rho F hF τ ell γ)

/-- Pulling the loop endpoint representative back through the original quotient chart gives
exactly the upstairs scalar germ indexed by the corresponding dual-orbit element. Neighborhood
holomorphy along the lift and the gluing theorem give its analytic-continuation interpretation. -/
theorem coveringEndpointComponent_loop_comp_projection_eventuallyEq
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (rho : Representation ℂ G V) (F : E → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    {y : B}
    (τ : p ⁻¹' {y})
    (ell : Module.Dual ℂ V) (γ : FundamentalGroup B y) :
    coveringEndpointComponent hp γ.asHom τ ell F ∘
        p =ᶠ[𝓝 (τ : E)]
      fun z ↦ (rho.dual
        ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) (F z) := by
  have hcont : Filter.Tendsto p
      (𝓝 (τ : E)) (𝓝 y) :=
    hp.continuous.tendsto' _ _ (projection_fiber τ)
  exact ((coveringEndpointComponent_loop_eventuallyEq hp rho F hF τ ell γ).comp_tendsto hcont).trans
    (coveringLocalComponent_comp_projection_eventuallyEq hp (τ : E)
      (rho.dual ((hp.fundamentalGroupToMulOpposite τ γ).unop)⁻¹ ell) F)

end QuotientCovering

/-! ### Holomorphic components for a free Fuchsian action -/

section Fuchsian

variable {Γ : Subgroup PSL(2, ℝ)} [ProperlyDiscontinuousSMul Γ ℍ] [IsCancelSMul Γ ℍ]

local notation "orbitCover" =>
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ))

omit [ProperlyDiscontinuousSMul Γ ℍ] in
private theorem orbit_stabilizer_eq_bot (τ : ℍ) : stabilizer Γ τ = ⊥ :=
  (isCancelSMul_iff_stabilizer_eq_bot.mp ‹IsCancelSMul Γ ℍ›) τ

/-- Neighborhood holomorphy upstairs descends to neighborhood holomorphy of the one fixed
quotient-chart representative selected by `τ₀`. -/
theorem coveringLocalComponent_mdifferentiableAt_eventually
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : ℍ) (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : ∀ᶠ τ in 𝓝 τ₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ ell (F z)) τ) :
    ∀ᶠ y in 𝓝 (Quotient.mk (orbitRel Γ ℍ) τ₀),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coveringLocalComponent orbitCover τ₀ ell F) y := by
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
  apply Subgroup.mdifferentiableAt_of_comp_quotientMk (orbit_stabilizer_eq_bot (e y))
  exact hFy.congr_of_eventuallyEq
    (coveringLocalComponent_comp_projection_eventuallyEq_of_mem_target orbitCover τ₀ ell F
      (e.map_source hy))

/-- Pointwise differentiability of the selected quotient branch at its base orbit. For a
holomorphic germ on a neighborhood, use `coveringLocalComponent_mdifferentiableAt_eventually`. -/
theorem coveringLocalComponent_mdifferentiableAt
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ₀ : ℍ) (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ ell (F τ)) τ₀) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coveringLocalComponent orbitCover τ₀ ell F)
      (Quotient.mk (orbitRel Γ ℍ) τ₀) := by
  apply Subgroup.mdifferentiableAt_of_comp_quotientMk (orbit_stabilizer_eq_bot τ₀)
  exact hF.congr_of_eventuallyEq
    (coveringLocalComponent_comp_projection_eventuallyEq orbitCover τ₀ ell F)

/-- The endpoint representative is differentiable at its center. Its neighborhood holomorphy
is recorded by `coveringEndpointComponent_mdifferentiableAt_eventually`. -/
theorem coveringEndpointComponent_mdifferentiableAt
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ ell (F z))
      (coveringPathEndpointLift orbitCover γ τ : ℍ)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coveringEndpointComponent orbitCover γ τ ell F) y := by
  let e : ℍ := coveringPathEndpointLift orbitCover γ τ
  have hend : Quotient.mk (orbitRel Γ ℍ) e = y :=
    projection_fiber (coveringPathEndpointLift orbitCover γ τ)
  have he := coveringLocalComponent_mdifferentiableAt (Γ := Γ) e ell F hF
  have hey : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coveringLocalComponent orbitCover e ell F) y := by
    simpa only [hend] using he
  simpa only [coveringEndpointComponent, e] using hey

/-- The fixed endpoint representative of analytic continuation is holomorphic on a
neighborhood of the endpoint; the representative does not vary with the nearby base point. -/
theorem coveringEndpointComponent_mdifferentiableAt_eventually
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (hF : ∀ᶠ z in 𝓝 (coveringPathEndpointLift orbitCover γ τ : ℍ),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ ell (F w)) z) :
    ∀ᶠ z in 𝓝 y,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coveringEndpointComponent orbitCover γ τ ell F) z := by
  have hend : Quotient.mk (orbitRel Γ ℍ) (coveringPathEndpointLift orbitCover γ τ : ℍ) = y :=
    (coveringPathEndpointLift orbitCover γ τ).property
  simpa only [coveringEndpointComponent, hend] using
    coveringLocalComponent_mdifferentiableAt_eventually (Γ := Γ)
      (coveringPathEndpointLift orbitCover γ τ) ell F hF

/-- Each path-indexed representative is differentiable at its center. Its neighborhood
holomorphy is recorded by `coveringPathLocalComponent_mdifferentiableAt_eventually`. -/
theorem coveringPathLocalComponent_mdifferentiableAt
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (t : I)
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ ell (F z))
      (coveringLiftedPathAlongPath orbitCover γ τ t)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coveringPathLocalComponent orbitCover γ τ ell F t) (γ t) := by
  have hpoint : Quotient.mk (orbitRel Γ ℍ)
      (coveringLiftedPathAlongPath orbitCover γ τ t) = γ t := by
    exact congrFun (coveringLiftedPathAlongPath_lifts orbitCover γ τ) t
  simpa only [coveringPathLocalComponent, hpoint] using
    coveringLocalComponent_mdifferentiableAt (Γ := Γ)
      (coveringLiftedPathAlongPath orbitCover γ τ t) ell F hF

/-- For each fixed path parameter, its fixed quotient-chart representative is holomorphic
on a neighborhood of the corresponding base-path point. -/
theorem coveringPathLocalComponent_mdifferentiableAt_eventually
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : orbitRel.Quotient Γ ℍ} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ V) (F : ℍ → V)
    (t : I)
    (hF : ∀ᶠ z in 𝓝 (coveringLiftedPathAlongPath orbitCover γ τ t),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ ell (F w)) z) :
    ∀ᶠ z in 𝓝 (γ t),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coveringPathLocalComponent orbitCover γ τ ell F t) z := by
  have hpoint : Quotient.mk (orbitRel Γ ℍ)
      (coveringLiftedPathAlongPath orbitCover γ τ t) = γ t :=
    congrFun (coveringLiftedPathAlongPath_lifts orbitCover γ τ) t
  simpa only [coveringPathLocalComponent, hpoint] using
    coveringLocalComponent_mdifferentiableAt_eventually (Γ := Γ)
      (coveringLiftedPathAlongPath orbitCover γ τ t) ell F hF

end Fuchsian

end TauCeti.ObservableComponentContinuation

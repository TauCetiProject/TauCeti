/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.ObservableComponentContinuation.CyclicDual
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Perfect

/-!
# Germ relations and global component relations

The branch sets below are algebraic dual orbits of component germs. Interpreting their
members as analytic continuation requires equivariance for the covering action and
neighborhood holomorphy of the scalar components, as supplied in `Monodromy`.

The identity theorem is the analytic step converting a relation between component germs into a
global relation on a connected lift domain.
-/

@[expose] public section

open Filter Set
open scoped Manifold Topology UpperHalfPlane

namespace TauCeti.ObservableComponentContinuation

variable {X : Type*} [TopologicalSpace X]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Send a dual vector to the germ of its scalar component at `z₀`. -/
noncomputable def componentGermMap (z₀ : X) (F : X → V) :
    Module.Dual ℂ V →ₗ[ℂ] Filter.Germ (𝓝 z₀) ℂ where
  toFun a := (fun z ↦ a (F z) : Filter.Germ (𝓝 z₀) ℂ)
  map_add' a b := by
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z ↦ by simp
  map_smul' c a := by
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z ↦ by simp

theorem componentGermMap_eq_zero_iff (z₀ : X) (F : X → V) (a : Module.Dual ℂ V) :
    componentGermMap z₀ F a = 0 ↔
      (fun z ↦ a (F z)) =ᶠ[𝓝 z₀] (0 : X → ℂ) := by
  change ((fun z ↦ a (F z)) : Filter.Germ (𝓝 z₀) ℂ) =
      ((0 : X → ℂ) : Filter.Germ (𝓝 z₀) ℂ) ↔ _
  exact Filter.Germ.coe_eq

/-! ### Germs of actual functions on the upper half-plane -/

/-- For a holomorphic scalar component on the connected upper half-plane, a zero germ is
equivalent to global vanishing. -/
theorem upperHalfPlaneComponentGermMap_eq_zero_iff (τ₀ : ℍ) (F : ℍ → V)
    (a : Module.Dual ℂ V) (ha : MDiff fun τ ↦ a (F τ)) :
    componentGermMap τ₀ F a = 0 ↔
      (fun τ ↦ a (F τ)) = 0 := by
  constructor
  · intro h
    have hev : (fun τ ↦ a (F τ)) =ᶠ[𝓝 τ₀] (0 : ℍ → ℂ) := by
      change ((fun τ ↦ a (F τ)) : Filter.Germ (𝓝 τ₀) ℂ) =
        ((0 : ℍ → ℂ) : Filter.Germ (𝓝 τ₀) ℂ) at h
      exact Filter.Germ.coe_eq.mp h
    apply UpperHalfPlane.eq_zero_of_frequently ha (τ := τ₀)
    let : NeBot (𝓝[≠] τ₀) := PerfectSpace.not_isolated τ₀
    have hp : ∀ᶠ τ in 𝓝[≠] τ₀, a (F τ) = 0 := by
      filter_upwards [hev.filter_mono inf_le_left] with τ hτ
      simpa using hτ
    exact hp.frequently
  · intro h
    apply Filter.Germ.coe_eq.mpr
    filter_upwards with τ
    simpa using congrFun h τ

section BasisChange

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A scalar component germ is unchanged when the vector-valued function and its functional are
transported through the same constant basis equivalence. -/
@[simp]
theorem componentGermMap_transport (e : V ≃ₗ[ℂ] W) (z₀ : X)
    (F : X → V) (a : Module.Dual ℂ V) :
    componentGermMap z₀ (fun z ↦ e (F z)) (e.symm.dualMap a) =
      componentGermMap z₀ F a := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun z ↦ by simp

end BasisChange

section Product

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Taking the germ of an observable component commutes with a product of vector-valued
functions. -/
@[simp]
theorem componentGermMap_prod (z₀ : X) (F : X → V) (H : X → W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W) :
    componentGermMap z₀ (fun z ↦ (F z, H z)) ((a.coprod b)) =
      componentGermMap z₀ F a + componentGermMap z₀ H b := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun z ↦ by simp [LinearMap.coprod_apply]

end Product

/-- A scalar component which vanishes as a germ vanishes on the whole connected analytic domain.
This is the precise identity-theorem bridge used to identify the germ-map kernel with N_F. -/
theorem component_eventuallyEq_zero_iff_mem_vanishingSubmodule
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (F : ℂ → V) (a : Module.Dual ℂ V)
    (ha : AnalyticOnNhd ℂ (fun z ↦ a (F z)) U) :
    (fun z ↦ a (F z)) =ᶠ[𝓝 z₀] (0 : ℂ → ℂ) ↔
      a ∈ vanishingSubmodule (fun z : U ↦ F z) := by
  constructor
  · intro h
    rw [mem_vanishingSubmodule_iff]
    have hglobal : EqOn (fun z ↦ a (F z)) (0 : ℂ → ℂ) U :=
      ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUconn hz₀ h
    intro z
    simpa using hglobal z.property
  · intro h
    rw [mem_vanishingSubmodule_iff] at h
    filter_upwards [hUopen.mem_nhds hz₀] with z hz
    simpa using h ⟨z, hz⟩

/-- Equality of two analytic component germs is exactly global vanishing of their difference. -/
theorem component_eventuallyEq_iff_sub_mem_vanishingSubmodule
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (F : ℂ → V) (a b : Module.Dual ℂ V)
    (hab : AnalyticOnNhd ℂ (fun z ↦ (a - b) (F z)) U) :
    (fun z ↦ a (F z)) =ᶠ[𝓝 z₀] (fun z ↦ b (F z)) ↔
      a - b ∈ vanishingSubmodule (fun z : U ↦ F z) := by
  rw [← component_eventuallyEq_zero_iff_mem_vanishingSubmodule
    hUopen hUconn hz₀ F (a - b) hab]
  constructor
  · intro h
    filter_upwards [h] with z hz
    simp only [LinearMap.sub_apply, Pi.zero_apply, sub_eq_zero, hz]
  · intro h
    filter_upwards [h] with z hz
    simpa only [LinearMap.sub_apply, Pi.zero_apply, sub_eq_zero] using hz

section CyclicGerms

variable {G : Type*} [Group G]

/-- The germ map restricted to the cyclic dual generated by `ell`. -/
noncomputable def cyclicGermMap (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : X) (F : X → V) :
    ((rho.dual.cyclicSubrepresentation ell)).toSubmodule →ₗ[ℂ] Filter.Germ (𝓝 z₀) ℂ :=
  (componentGermMap z₀ F).domRestrict ((rho.dual.cyclicSubrepresentation ell)).toSubmodule

/-- The concrete space of component germs detected by the cyclic dual. -/
noncomputable def continuationGermSpace (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : X) (F : X → V) : Submodule ℂ (Filter.Germ (𝓝 z₀) ℂ) :=
  LinearMap.range (cyclicGermMap rho ell z₀ F)

/-- The algebraic dual orbit of component germs before taking its linear span.  A point of this set is
one branch indexed by a group element; an arbitrary element of its span need not itself be a
single branch. -/
noncomputable def continuationBranchSet (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (z₀ : X) (F : X → V) :
    Set (Filter.Germ (𝓝 z₀) ℂ) :=
  Set.range fun g ↦ componentGermMap z₀ F (rho.dual g ell)


/-- An abstract zero-germ criterion identifies the restricted germ-map kernel with
an annihilator. Analytic identity theorems instantiate the hypothesis below. -/
theorem ker_cyclicGermMap_of_eq_zero_iff {Y : Type*}
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (x₀ : X) (F : X → V) (H : Y → V)
    (hzero : ∀ a : (rho.dual.cyclicSubrepresentation ell).toSubmodule,
      componentGermMap x₀ F a = 0 ↔ (a : Module.Dual ℂ V) ∈ vanishingSubmodule H) :
    LinearMap.ker (cyclicGermMap rho ell x₀ F) = cyclicVanishing rho ell H := by
  ext a
  exact (LinearMap.mem_ker.trans (hzero a))

/-- The first-isomorphism equivalence with an intrinsic annihilator denominator,
under an abstract zero-germ criterion. Both analytic-domain specializations reuse this map. -/
noncomputable def cyclicVanishingQuotientEquivGerms_of_eq_zero_iff {Y : Type*}
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (x₀ : X) (F : X → V) (H : Y → V)
    (hzero : ∀ a : (rho.dual.cyclicSubrepresentation ell).toSubmodule,
      componentGermMap x₀ F a = 0 ↔ (a : Module.Dual ℂ V) ∈ vanishingSubmodule H) :
    ((rho.dual.cyclicSubrepresentation ell).toSubmodule ⧸ cyclicVanishing rho ell H) ≃ₗ[ℂ]
      continuationGermSpace rho ell x₀ F :=
  (Submodule.quotEquivOfEq _ _
    (ker_cyclicGermMap_of_eq_zero_iff rho ell x₀ F H hzero).symm).trans
      (cyclicGermMap rho ell x₀ F).quotKerEquivRange

/-- Zero germ space needs a zero-germ criterion only for the selected scalar component.
The reverse implication uses equivariance and global component vanishing alone. -/
theorem continuationGermSpace_eq_bot_iff_of_selected_component [MulAction G X]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (x₀ : X) (F : X → V) (heq : ∀ g x, F (g • x) = rho g (F x))
    (hzero : componentGermMap x₀ F ell = 0 ↔ componentMap F ell = 0) :
    continuationGermSpace rho ell x₀ F = ⊥ ↔ componentMap F ell = 0 := by
  constructor
  · intro hspace
    apply hzero.mp
    have hrange : cyclicGermMap rho ell x₀ F
        ⟨ell, rho.dual.mem_cyclicSubrepresentation_self ell⟩ ∈
        continuationGermSpace rho ell x₀ F := ⟨_, rfl⟩
    rw [hspace, Submodule.mem_bot] at hrange
    exact hrange
  · intro hell
    have hfunctions := (cyclicComponentRange_eq_bot_iff rho ell F heq).2 hell
    rw [continuationGermSpace, LinearMap.range_eq_bot]
    ext a
    have ha : cyclicComponentMap rho ell F a = 0 := by
      have hrange : cyclicComponentMap rho ell F a ∈ cyclicComponentRange rho ell F := ⟨a, rfl⟩
      rw [hfunctions, Submodule.mem_bot] at hrange
      exact hrange
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z ↦ congrFun ha z

/-- The upper-half-plane scalar germ map has precisely the global relation space
`C_ell ∩ N_F` as kernel. -/
theorem ker_upperHalfPlaneCyclicGermMap
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    LinearMap.ker (cyclicGermMap rho ell τ₀ F) =
      cyclicVanishing rho ell F := by
  apply ker_cyclicGermMap_of_eq_zero_iff
  intro a
  rw [upperHalfPlaneComponentGermMap_eq_zero_iff τ₀ F (a : Module.Dual ℂ V) (hF a)]
  rw [mem_vanishingSubmodule_iff]
  exact ⟨fun h τ ↦ congrFun h τ, fun h ↦ funext h⟩

/-- Under scalar holomorphy, the intrinsic observable quotient on the upper half-plane is
linearly equivalent to its detected germ space. -/
noncomputable def upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    (↥((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F) ≃ₗ[ℂ]
      continuationGermSpace rho ell τ₀ F :=
  cyclicVanishingQuotientEquivGerms_of_eq_zero_iff rho ell τ₀ F F fun a ↦ by
    rw [upperHalfPlaneComponentGermMap_eq_zero_iff τ₀ F (a : Module.Dual ℂ V) (hF a)]
    rw [mem_vanishingSubmodule_iff]
    exact ⟨fun h τ ↦ congrFun h τ, fun h ↦ funext h⟩

/-- On an actual quotient class, the quotient-to-germs equivalence is the concrete scalar germ
map.  This identifies each algebraic quotient class with a scalar germ. Its continuation
interpretation additionally uses covering-action equivariance and scalar holomorphy. -/
@[simp]
theorem upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms_apply_mk
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ))
    (a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule) :
    upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms rho ell τ₀ F hF ⟦a⟧ =
      ⟨cyclicGermMap rho ell τ₀ F a, ⟨a, rfl⟩⟩ := by
  rfl

/-- Under scalar holomorphy, the standard quotient coordinate model is exactly the
upper-half-plane component-germ space. Equivariance for a covering action supplies the
continuation interpretation. -/
noncomputable def upperHalfPlaneObservableFiberEquivContinuationGerms
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (F : ℍ → V)
    [FiniteDimensional ℂ (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (τ₀ : ℍ)
    (hF : ∀ a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    (Fin (Module.finrank ℂ
      (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)) → ℂ) ≃ₗ[ℂ]
      continuationGermSpace rho ell τ₀ F :=
  (Module.finBasis ℂ
    (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F)).equivFun.symm.trans
    (upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms rho ell τ₀ F hF)

/-- The rank of the algebraic component-germ space is exactly the rank of the detected
cyclic quotient.  In particular the coordinate fibre used by the local system has neither
hidden branches nor unused ambient directions. -/
theorem finrank_upperHalfPlaneContinuationGermSpace_eq_quotient
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    Module.finrank ℂ (continuationGermSpace rho ell τ₀ F) =
      Module.finrank ℂ
        (((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸ cyclicVanishing rho ell F) :=
  LinearEquiv.finrank_eq
    (upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms rho ell τ₀ F hF).symm

/-- For an equivariant function on `ℍ` with holomorphic selected scalar component, the detected germ space is zero exactly when
the actual selected scalar component is the zero function. -/
theorem upperHalfPlaneContinuationGermSpace_eq_bot_iff [MulAction G ℍ]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V) (heq : ∀ g τ, F (g • τ) = rho g (F τ))
    (hF : MDiff fun τ ↦ ell (F τ)) :
    continuationGermSpace rho ell τ₀ F = ⊥ ↔
      componentMap F ell = 0 := by
  apply continuationGermSpace_eq_bot_iff_of_selected_component rho ell τ₀ F heq
  exact upperHalfPlaneComponentGermMap_eq_zero_iff τ₀ F ell hF

section ProductBranches

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The synchronized orbit of sums of coordinate component germs. -/
noncomputable def productContinuationBranchSet
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W)
    (z₀ : X) (F : X → V) (H : X → W) :
    Set (Filter.Germ (𝓝 z₀) ℂ) :=
  Set.range fun g ↦
    componentGermMap z₀ F (rho.dual g a) + componentGermMap z₀ H (sigma.dual g b)

/-- The algebraic dual-orbit germs of a product component are exactly the synchronized sums
of coordinate branches indexed by the same group element. -/
theorem continuationBranchSet_prod
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W)
    (z₀ : X) (F : X → V) (H : X → W) :
    continuationBranchSet (rho.prod sigma) ((a.coprod b)) z₀ (fun z ↦ (F z, H z)) =
      productContinuationBranchSet rho sigma a b z₀ F H := by
  ext germ
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change componentGermMap z₀ (fun z ↦ (F z, H z))
        ((rho.prod sigma).dual g ((a.coprod b))) =
      componentGermMap z₀ F (rho.dual g a) + componentGermMap z₀ H (sigma.dual g b)
    rw [dualProd_prod_dual_apply, componentGermMap_prod]
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change componentGermMap z₀ F (rho.dual g a) + componentGermMap z₀ H (sigma.dual g b) =
      componentGermMap z₀ (fun z ↦ (F z, H z))
        ((rho.prod sigma).dual g ((a.coprod b)))
    rw [dualProd_prod_dual_apply, componentGermMap_prod]

end ProductBranches

section BasisChangeCyclicGerms

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The cyclic germ map commutes with the explicit cyclic-dual basis transport equivalence. -/
@[simp]
theorem cyclicGermMap_transport_apply (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : X) (F : X → V) (a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule) :
    cyclicGermMap ((rho.transport e)) (e.symm.dualMap ell) z₀
      (fun z ↦ e (F z)) (cyclicDualTransportEquiv e rho ell a) =
      cyclicGermMap rho ell z₀ F a := by
  change componentGermMap z₀ (fun z ↦ e (F z))
      (e.symm.dualMap (a : Module.Dual ℂ V)) = componentGermMap z₀ F a
  exact componentGermMap_transport e z₀ F a

/-- Constant basis transport leaves the algebraic orbit of algebraic component germs
unchanged, with the same group element indexing each branch. -/
theorem continuationBranchSet_transport (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : X) (F : X → V) :
    continuationBranchSet ((rho.transport e)) (e.symm.dualMap ell) z₀
      (fun z ↦ e (F z)) = continuationBranchSet rho ell z₀ F := by
  ext germ
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change componentGermMap z₀ F (rho.dual g ell) =
      componentGermMap z₀ (fun z ↦ e (F z))
        (((rho.transport e)).dual g (e.symm.dualMap ell))
    rw [← dualMap_transport_apply]
    exact (componentGermMap_transport e z₀ F (rho.dual g ell)).symm
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change componentGermMap z₀ (fun z ↦ e (F z))
        (((rho.transport e)).dual g (e.symm.dualMap ell)) =
      componentGermMap z₀ F (rho.dual g ell)
    rw [← dualMap_transport_apply]
    exact componentGermMap_transport e z₀ F (rho.dual g ell)

end BasisChangeCyclicGerms

/-- The continuation-germ space is exactly the span of the algebraic orbit branches. -/
theorem continuationGermSpace_eq_span_branches
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : X) (F : X → V) :
    continuationGermSpace rho ell z₀ F =
      Submodule.span ℂ (continuationBranchSet rho ell z₀ F) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact rho.dual.mem_of_mem_cyclicSubrepresentation
      (p := (Submodule.span ℂ (continuationBranchSet rho ell z₀ F)).comap
        (componentGermMap z₀ F))
      (fun g ↦ Submodule.subset_span ⟨g, rfl⟩) a.property
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨rho.dual g ell, (rho.dual.cyclicSubrepresentation ell).apply_mem_toSubmodule g
      (rho.dual.mem_cyclicSubrepresentation_self ell)⟩, rfl⟩

section ProductGermSpace

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The continuation-germ space of a product component is the span of synchronized branch sums;
no additivity of the two coordinate branch ranks is asserted. -/
theorem continuationGermSpace_prod_eq_span_synchronized
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W)
    (z₀ : X) (F : X → V) (H : X → W) :
    continuationGermSpace (rho.prod sigma) ((a.coprod b)) z₀ (fun z ↦ (F z, H z)) =
      Submodule.span ℂ (productContinuationBranchSet rho sigma a b z₀ F H) := by
  rw [continuationGermSpace_eq_span_branches, continuationBranchSet_prod]

end ProductGermSpace

section BasisChangeGermSpace

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The algebraic dual-orbit-germ space is independent of a constant basis choice in the ambient
representation. -/
theorem continuationGermSpace_transport (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : X) (F : X → V) :
    continuationGermSpace ((rho.transport e)) (e.symm.dualMap ell) z₀
      (fun z ↦ e (F z)) = continuationGermSpace rho ell z₀ F := by
  rw [continuationGermSpace_eq_span_branches,
    continuationGermSpace_eq_span_branches, continuationBranchSet_transport]

end BasisChangeGermSpace

/-- On a connected analytic domain, the kernel of the cyclic germ map is exactly the
intersection with the global annihilator. -/
theorem ker_cyclicGermMap
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : ℂ → V)
    (hanalytic : ∀ a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule, AnalyticOnNhd ℂ (fun z ↦ (a : Module.Dual ℂ V) (F z)) U) :
    LinearMap.ker (cyclicGermMap rho ell z₀ F) =
      cyclicVanishing rho ell (fun z : U ↦ F z) := by
  apply ker_cyclicGermMap_of_eq_zero_iff
  intro a
  rw [componentGermMap_eq_zero_iff,
    component_eventuallyEq_zero_iff_mem_vanishingSubmodule
      hUopen hUconn hz₀ F (a : Module.Dual ℂ V) (hanalytic a)]

/-- On a connected analytic domain, the first-isomorphism equivalence has the intrinsic domain
`C_ell / (C_ell ∩ N_F)`, rather than an opaque kernel of the germ map. -/
noncomputable def cyclicVanishingQuotientEquivContinuationGerms
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : ℂ → V)
    (hanalytic : ∀ a : ((rho.dual.cyclicSubrepresentation ell)).toSubmodule, AnalyticOnNhd ℂ (fun z ↦ (a : Module.Dual ℂ V) (F z)) U) :
    (↥((rho.dual.cyclicSubrepresentation ell)).toSubmodule ⧸
      cyclicVanishing rho ell (fun z : U ↦ F z)) ≃ₗ[ℂ]
      continuationGermSpace rho ell z₀ F :=
  cyclicVanishingQuotientEquivGerms_of_eq_zero_iff rho ell z₀ F
    (fun z : U ↦ F z) fun a ↦ by
      rw [componentGermMap_eq_zero_iff,
        component_eventuallyEq_zero_iff_mem_vanishingSubmodule
          hUopen hUconn hz₀ F (a : Module.Dual ℂ V) (hanalytic a)]

section ProductQuotientGerms

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The intrinsic observable quotient of a product analytic component is exactly the span of its
synchronized algebraic dual-orbit germs.  The same group element indexes both coordinate germs, so
this equivalence makes no assertion that the coordinate branch ranks add. -/
noncomputable def cyclicProductVanishingQuotientEquivSynchronizedGerms
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W)
    (F : ℂ → V) (H : ℂ → W)
    (hanalytic : ∀ c : (((rho.prod sigma).dual.cyclicSubrepresentation ((a.coprod b)))).toSubmodule,
      AnalyticOnNhd ℂ (fun z ↦ (c : Module.Dual ℂ (V × W)) (F z, H z)) U) :
    ((((rho.prod sigma).dual.cyclicSubrepresentation ((a.coprod b)))).toSubmodule ⧸
      cyclicVanishing (rho.prod sigma) ((a.coprod b))
        (fun z : U ↦ (F z, H z))) ≃ₗ[ℂ]
      Submodule.span ℂ (productContinuationBranchSet rho sigma a b z₀ F H) := by
  rw [← continuationGermSpace_prod_eq_span_synchronized rho sigma a b z₀ F H]
  exact cyclicVanishingQuotientEquivContinuationGerms hUopen hUconn hz₀
    (rho.prod sigma) ((a.coprod b)) (fun z ↦ (F z, H z)) hanalytic

end ProductQuotientGerms

/-- For an equivariant function on the connected plane with holomorphic selected scalar
component, the algebraic component-germ space
is zero exactly when the actual selected scalar component is the zero function. -/
theorem continuationGermSpace_eq_bot_iff [MulAction G ℂ]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) (hF : ∀ g z, F (g • z) = rho g (F z))
    (hanalytic : AnalyticOnNhd ℂ (fun z ↦ ell (F z)) Set.univ) :
    continuationGermSpace rho ell z₀ F = ⊥ ↔ componentMap F ell = 0 := by
  apply continuationGermSpace_eq_bot_iff_of_selected_component rho ell z₀ F hF
  constructor
  · intro ha
    have hev := (componentGermMap_eq_zero_iff z₀ F ell).mp ha
    have hglobal := hanalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z₀) hev
    ext z
    exact hglobal (Set.mem_univ z)
  · intro ha
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z ↦ congrFun ha z

/-- The detected analytic germ space has dimension at most the ambient representation. -/
theorem finrank_continuationGermSpace_le [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : X) (F : X → V) :
    Module.finrank ℂ (continuationGermSpace rho ell z₀ F) ≤ Module.finrank ℂ V := by
  calc
    Module.finrank ℂ (continuationGermSpace rho ell z₀ F) ≤
        Module.finrank ℂ ((rho.dual.cyclicSubrepresentation ell)).toSubmodule :=
      LinearMap.finrank_range_le (cyclicGermMap rho ell z₀ F)
    _ ≤ Module.finrank ℂ (Module.Dual ℂ V) := ((rho.dual.cyclicSubrepresentation ell)).toSubmodule.finrank_le
    _ = Module.finrank ℂ V := Subspace.dual_finrank_eq

end CyclicGerms

end TauCeti.ObservableComponentContinuation

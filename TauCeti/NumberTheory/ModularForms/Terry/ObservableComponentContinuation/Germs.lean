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

The identity theorem is the analytic step converting a relation between component germs into a
global relation on a connected lift domain.
-/

@[expose] public section

open Filter Set
open scoped Manifold Topology UpperHalfPlane

namespace TauCeti.ObservableComponentContinuation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Send a dual vector to the germ of its scalar component at `z₀`. -/
noncomputable def componentGermMap (z₀ : ℂ) (F : ℂ → V) :
    Module.Dual ℂ V →ₗ[ℂ] Filter.Germ (𝓝 z₀) ℂ where
  toFun a := (fun z ↦ a (F z) : Filter.Germ (𝓝 z₀) ℂ)
  map_add' a b := by
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z ↦ by simp
  map_smul' c a := by
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z ↦ by simp

theorem componentGermMap_eq_zero_iff (z₀ : ℂ) (F : ℂ → V) (a : Module.Dual ℂ V) :
    componentGermMap z₀ F a = 0 ↔
      (fun z ↦ a (F z)) =ᶠ[𝓝 z₀] (0 : ℂ → ℂ) := by
  change ((fun z ↦ a (F z)) : Filter.Germ (𝓝 z₀) ℂ) =
      ((0 : ℂ → ℂ) : Filter.Germ (𝓝 z₀) ℂ) ↔ _
  exact Filter.Germ.coe_eq

/-! ### Germs of actual functions on the upper half-plane -/

/-- Send a dual vector to the germ of its actual scalar component on `ℍ`. -/
noncomputable def upperHalfPlaneComponentGermMap (τ₀ : ℍ) (F : ℍ → V) :
    Module.Dual ℂ V →ₗ[ℂ] Filter.Germ (𝓝 τ₀) ℂ where
  toFun a := (fun τ ↦ a (F τ) : Filter.Germ (𝓝 τ₀) ℂ)
  map_add' a b := by
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun τ ↦ by simp
  map_smul' c a := by
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun τ ↦ by simp

/-- For a holomorphic scalar component on the connected upper half-plane, a zero germ is
equivalent to global vanishing. -/
theorem upperHalfPlaneComponentGermMap_eq_zero_iff (τ₀ : ℍ) (F : ℍ → V)
    (a : Module.Dual ℂ V) (ha : MDiff fun τ ↦ a (F τ)) :
    upperHalfPlaneComponentGermMap τ₀ F a = 0 ↔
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
theorem componentGermMap_transport (e : V ≃ₗ[ℂ] W) (z₀ : ℂ)
    (F : ℂ → V) (a : Module.Dual ℂ V) :
    componentGermMap z₀ (fun z ↦ e (F z)) (e.symm.dualMap a) =
      componentGermMap z₀ F a := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun z ↦ by simp

/-- The actual upper-half-plane scalar germ is likewise unchanged under a constant basis
equivalence. -/
@[simp]
theorem upperHalfPlaneComponentGermMap_transport (e : V ≃ₗ[ℂ] W) (τ₀ : ℍ)
    (F : ℍ → V) (a : Module.Dual ℂ V) :
    upperHalfPlaneComponentGermMap τ₀ (fun τ ↦ e (F τ)) (e.symm.dualMap a) =
      upperHalfPlaneComponentGermMap τ₀ F a := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun τ ↦ by simp

end BasisChange

section Product

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Taking the germ of an observable component commutes with a product of vector-valued
functions. -/
@[simp]
theorem componentGermMap_prod (z₀ : ℂ) (F : ℂ → V) (H : ℂ → W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W) :
    componentGermMap z₀ (fun z ↦ (F z, H z)) (dualProd a b) =
      componentGermMap z₀ F a + componentGermMap z₀ H b := by
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun z ↦ by simp [dualProd]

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

/-- The germ map of an actual upper-half-plane component, restricted to the cyclic dual. -/
noncomputable def upperHalfPlaneCyclicGermMap
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V) :
    (cyclicDual rho ell).toSubmodule →ₗ[ℂ] Filter.Germ (𝓝 τ₀) ℂ :=
  (upperHalfPlaneComponentGermMap τ₀ F).domRestrict (cyclicDual rho ell).toSubmodule

/-- The concrete space of actual upper-half-plane component germs detected by the cyclic dual. -/
noncomputable def upperHalfPlaneContinuationGermSpace
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V) : Submodule ℂ (Filter.Germ (𝓝 τ₀) ℂ) :=
  LinearMap.range (upperHalfPlaneCyclicGermMap rho ell τ₀ F)

/-- The genuine orbit of upper-half-plane component germs before taking its linear span.  Each
element is indexed by one deck-group element and hence by an actual continuation branch once the
covering path is fixed. -/
noncomputable def upperHalfPlaneContinuationBranchSet
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V) : Set (Filter.Germ (𝓝 τ₀) ℂ) :=
  Set.range fun g ↦ upperHalfPlaneComponentGermMap τ₀ F (rho.dual g ell)

/-- The actual upper-half-plane continuation-germ space is exactly the span of genuine
dual-orbit branches, rather than an arbitrary subspace of the same dimension. -/
theorem upperHalfPlaneContinuationGermSpace_eq_span_branches
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V) :
    upperHalfPlaneContinuationGermSpace rho ell τ₀ F =
      Submodule.span ℂ (upperHalfPlaneContinuationBranchSet rho ell τ₀ F) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact Submodule.span_induction
      (p := fun (b : Module.Dual ℂ V) _ ↦
        upperHalfPlaneComponentGermMap τ₀ F b ∈
          Submodule.span ℂ (upperHalfPlaneContinuationBranchSet rho ell τ₀ F))
      (fun _ hb ↦ by
        rcases hb with ⟨g, rfl⟩
        exact Submodule.subset_span ⟨g, rfl⟩)
      (by simp)
      (fun a b _ _ ha hb ↦ by simpa using Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by simpa using Submodule.smul_mem _ c ha)
      a.property
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨rho.dual g ell, dual_smul_mem_cyclicDual rho ell g⟩, rfl⟩

section UpperHalfPlaneBasisChange

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Constant basis transport preserves each genuine upper-half-plane continuation branch, with
the same deck-group index. -/
theorem upperHalfPlaneContinuationBranchSet_transport (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V) :
    upperHalfPlaneContinuationBranchSet (transportRepresentation e rho)
        (e.symm.dualMap ell) τ₀ (fun τ ↦ e (F τ)) =
      upperHalfPlaneContinuationBranchSet rho ell τ₀ F := by
  ext germ
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change upperHalfPlaneComponentGermMap τ₀ F (rho.dual g ell) =
      upperHalfPlaneComponentGermMap τ₀ (fun τ ↦ e (F τ))
        ((transportRepresentation e rho).dual g (e.symm.dualMap ell))
    rw [← dualMap_transportRepresentation_apply]
    exact (upperHalfPlaneComponentGermMap_transport e τ₀ F (rho.dual g ell)).symm
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change upperHalfPlaneComponentGermMap τ₀ (fun τ ↦ e (F τ))
        ((transportRepresentation e rho).dual g (e.symm.dualMap ell)) =
      upperHalfPlaneComponentGermMap τ₀ F (rho.dual g ell)
    rw [← dualMap_transportRepresentation_apply]
    exact upperHalfPlaneComponentGermMap_transport e τ₀ F (rho.dual g ell)

/-- The actual upper-half-plane continuation-germ space is independent of the constant basis in
the ambient representation. -/
theorem upperHalfPlaneContinuationGermSpace_transport (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V) :
    upperHalfPlaneContinuationGermSpace (transportRepresentation e rho)
        (e.symm.dualMap ell) τ₀ (fun τ ↦ e (F τ)) =
      upperHalfPlaneContinuationGermSpace rho ell τ₀ F := by
  rw [upperHalfPlaneContinuationGermSpace_eq_span_branches,
    upperHalfPlaneContinuationGermSpace_eq_span_branches,
    upperHalfPlaneContinuationBranchSet_transport]

end UpperHalfPlaneBasisChange

/-- The actual upper-half-plane germ map has precisely the global relation space
`C_ell ∩ N_F` as kernel. -/
theorem ker_upperHalfPlaneCyclicGermMap
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : (cyclicDual rho ell).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    LinearMap.ker (upperHalfPlaneCyclicGermMap rho ell τ₀ F) =
      cyclicVanishing rho ell F := by
  ext a
  rw [LinearMap.mem_ker]
  change upperHalfPlaneComponentGermMap τ₀ F (a : Module.Dual ℂ V) = 0 ↔
    (a : Module.Dual ℂ V) ∈ vanishingSubmodule F
  rw [upperHalfPlaneComponentGermMap_eq_zero_iff τ₀ F (a : Module.Dual ℂ V) (hF a)]
  rw [mem_vanishingSubmodule_iff]
  exact ⟨fun h τ ↦ congrFun h τ, fun h ↦ funext h⟩

/-- The intrinsic observable quotient of an actual holomorphic upper-half-plane component is
linearly equivalent to its detected germ space. -/
noncomputable def upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : (cyclicDual rho ell).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    (↥(cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F) ≃ₗ[ℂ]
      upperHalfPlaneContinuationGermSpace rho ell τ₀ F :=
  (Submodule.quotEquivOfEq _ _
    (ker_upperHalfPlaneCyclicGermMap rho ell τ₀ F hF).symm).trans
      (upperHalfPlaneCyclicGermMap rho ell τ₀ F).quotKerEquivRange

/-- On an actual quotient class, the quotient-to-germs equivalence is the concrete scalar germ
map.  This is the pointwise bridge used to identify algebraic monodromy with analytic
continuation, rather than merely comparing dimensions. -/
@[simp]
theorem upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms_apply_mk
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : (cyclicDual rho ell).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ))
    (a : (cyclicDual rho ell).toSubmodule) :
    upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms rho ell τ₀ F hF ⟦a⟧ =
      ⟨upperHalfPlaneCyclicGermMap rho ell τ₀ F a, ⟨a, rfl⟩⟩ := by
  rfl

/-- A standard coordinate model of the observable quotient is exactly the space of actual
upper-half-plane continuation germs at an ordinary point. -/
noncomputable def upperHalfPlaneObservableFiberEquivContinuationGerms
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (F : ℍ → V)
    [FiniteDimensional ℂ ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)]
    (τ₀ : ℍ)
    (hF : ∀ a : (cyclicDual rho ell).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    (Fin (Module.finrank ℂ
      ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)) → ℂ) ≃ₗ[ℂ]
      upperHalfPlaneContinuationGermSpace rho ell τ₀ F :=
  (Module.finBasis ℂ
    ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F)).equivFun.symm.trans
    (upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms rho ell τ₀ F hF)

/-- The rank of the actual analytic continuation-germ space is exactly the rank of the detected
cyclic quotient.  In particular the coordinate fibre used by the local system has neither
hidden branches nor unused ambient directions. -/
theorem finrank_upperHalfPlaneContinuationGermSpace_eq_quotient
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : (cyclicDual rho ell).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    Module.finrank ℂ (upperHalfPlaneContinuationGermSpace rho ell τ₀ F) =
      Module.finrank ℂ
        ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F) :=
  LinearEquiv.finrank_eq
    (upperHalfPlaneCyclicVanishingQuotientEquivContinuationGerms rho ell τ₀ F hF).symm

/-- For an equivariant holomorphic function on `ℍ`, the detected germ space is zero exactly when
the actual scalar component is the zero function. -/
theorem upperHalfPlaneContinuationGermSpace_eq_bot_iff [MulAction G ℍ]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V) (heq : ∀ g τ, F (g • τ) = rho g (F τ))
    (hF : ∀ a : (cyclicDual rho ell).toSubmodule, MDiff fun τ ↦ (a : Module.Dual ℂ V) (F τ)) :
    upperHalfPlaneContinuationGermSpace rho ell τ₀ F = ⊥ ↔
      componentMap F ell = 0 := by
  constructor
  · intro hspace
    let a : (cyclicDual rho ell).toSubmodule := ⟨ell, ell_mem_cyclicDual rho ell⟩
    have ha : upperHalfPlaneCyclicGermMap rho ell τ₀ F a = 0 := by
      have hrange : upperHalfPlaneCyclicGermMap rho ell τ₀ F a ∈
          upperHalfPlaneContinuationGermSpace rho ell τ₀ F := ⟨a, rfl⟩
      rw [hspace, Submodule.mem_bot] at hrange
      exact hrange
    exact upperHalfPlaneComponentGermMap_eq_zero_iff τ₀ F ell (hF ⟨ell, ell_mem_cyclicDual rho ell⟩) |>.mp ha
  · intro hell
    have hfunctions : cyclicComponentRange rho ell F = ⊥ :=
      (cyclicComponentRange_eq_bot_iff rho ell F heq).2 hell
    rw [upperHalfPlaneContinuationGermSpace, LinearMap.range_eq_bot]
    ext a
    have ha : cyclicComponentMap rho ell F a = 0 := by
      have hrange : cyclicComponentMap rho ell F a ∈ cyclicComponentRange rho ell F := ⟨a, rfl⟩
      rw [hfunctions, Submodule.mem_bot] at hrange
      exact hrange
    exact (upperHalfPlaneComponentGermMap_eq_zero_iff τ₀ F
      (a : Module.Dual ℂ V) (hF a)).2 ha

/-- The detected germ space of an actual upper-half-plane component has dimension at most the
ambient representation. -/
theorem finrank_upperHalfPlaneContinuationGermSpace_le [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (τ₀ : ℍ) (F : ℍ → V) :
    Module.finrank ℂ (upperHalfPlaneContinuationGermSpace rho ell τ₀ F) ≤
      Module.finrank ℂ V := by
  calc
    Module.finrank ℂ (upperHalfPlaneContinuationGermSpace rho ell τ₀ F) ≤
        Module.finrank ℂ (cyclicDual rho ell).toSubmodule :=
      LinearMap.finrank_range_le (upperHalfPlaneCyclicGermMap rho ell τ₀ F)
    _ ≤ Module.finrank ℂ (Module.Dual ℂ V) := (cyclicDual rho ell).toSubmodule.finrank_le
    _ = Module.finrank ℂ V := Subspace.dual_finrank_eq

/-- The germ map restricted to the cyclic dual generated by `ell`. -/
noncomputable def cyclicGermMap (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) :
    (cyclicDual rho ell).toSubmodule →ₗ[ℂ] Filter.Germ (𝓝 z₀) ℂ :=
  (componentGermMap z₀ F).domRestrict (cyclicDual rho ell).toSubmodule

/-- The concrete space of component germs detected by the cyclic dual. -/
noncomputable def continuationGermSpace (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) : Submodule ℂ (Filter.Germ (𝓝 z₀) ℂ) :=
  LinearMap.range (cyclicGermMap rho ell z₀ F)

/-- The actual orbit of component germs before taking its linear span.  A point of this set is
one branch indexed by a group element; an arbitrary element of its span need not itself be a
single branch. -/
noncomputable def continuationBranchSet (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    Set (Filter.Germ (𝓝 z₀) ℂ) :=
  Set.range fun g ↦ componentGermMap z₀ F (rho.dual g ell)

section ProductBranches

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The synchronized orbit of sums of coordinate component germs. -/
noncomputable def productContinuationBranchSet
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W)
    (z₀ : ℂ) (F : ℂ → V) (H : ℂ → W) :
    Set (Filter.Germ (𝓝 z₀) ℂ) :=
  Set.range fun g ↦
    componentGermMap z₀ F (rho.dual g a) + componentGermMap z₀ H (sigma.dual g b)

/-- The genuine continuation branches of a product component are exactly the synchronized sums
of coordinate branches indexed by the same group element. -/
theorem continuationBranchSet_prod
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W)
    (z₀ : ℂ) (F : ℂ → V) (H : ℂ → W) :
    continuationBranchSet (rho.prod sigma) (dualProd a b) z₀ (fun z ↦ (F z, H z)) =
      productContinuationBranchSet rho sigma a b z₀ F H := by
  ext germ
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change componentGermMap z₀ (fun z ↦ (F z, H z))
        ((rho.prod sigma).dual g (dualProd a b)) =
      componentGermMap z₀ F (rho.dual g a) + componentGermMap z₀ H (sigma.dual g b)
    rw [dualProd_prod_dual_apply, componentGermMap_prod]
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change componentGermMap z₀ F (rho.dual g a) + componentGermMap z₀ H (sigma.dual g b) =
      componentGermMap z₀ (fun z ↦ (F z, H z))
        ((rho.prod sigma).dual g (dualProd a b))
    rw [dualProd_prod_dual_apply, componentGermMap_prod]

end ProductBranches

section BasisChangeCyclicGerms

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The cyclic germ map commutes with the explicit cyclic-dual basis transport equivalence. -/
@[simp]
theorem cyclicGermMap_transport_apply (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) (a : (cyclicDual rho ell).toSubmodule) :
    cyclicGermMap (transportRepresentation e rho) (e.symm.dualMap ell) z₀
      (fun z ↦ e (F z)) (cyclicDualTransportEquiv e rho ell a) =
      cyclicGermMap rho ell z₀ F a := by
  change componentGermMap z₀ (fun z ↦ e (F z))
      (e.symm.dualMap (a : Module.Dual ℂ V)) = componentGermMap z₀ F a
  exact componentGermMap_transport e z₀ F a

/-- Constant basis transport leaves the genuine orbit of analytically continued component germs
unchanged, with the same group element indexing each branch. -/
theorem continuationBranchSet_transport (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) :
    continuationBranchSet (transportRepresentation e rho) (e.symm.dualMap ell) z₀
      (fun z ↦ e (F z)) = continuationBranchSet rho ell z₀ F := by
  ext germ
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change componentGermMap z₀ F (rho.dual g ell) =
      componentGermMap z₀ (fun z ↦ e (F z))
        ((transportRepresentation e rho).dual g (e.symm.dualMap ell))
    rw [← dualMap_transportRepresentation_apply]
    exact (componentGermMap_transport e z₀ F (rho.dual g ell)).symm
  · rintro ⟨g, rfl⟩
    refine ⟨g, ?_⟩
    change componentGermMap z₀ (fun z ↦ e (F z))
        ((transportRepresentation e rho).dual g (e.symm.dualMap ell)) =
      componentGermMap z₀ F (rho.dual g ell)
    rw [← dualMap_transportRepresentation_apply]
    exact componentGermMap_transport e z₀ F (rho.dual g ell)

end BasisChangeCyclicGerms

/-- The continuation-germ space is exactly the span of the genuine orbit branches. -/
theorem continuationGermSpace_eq_span_branches
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) :
    continuationGermSpace rho ell z₀ F =
      Submodule.span ℂ (continuationBranchSet rho ell z₀ F) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact Submodule.span_induction
      (p := fun (b : Module.Dual ℂ V) _ ↦
        componentGermMap z₀ F b ∈ Submodule.span ℂ (continuationBranchSet rho ell z₀ F))
      (fun _ hb ↦ by
        rcases hb with ⟨g, rfl⟩
        exact Submodule.subset_span ⟨g, rfl⟩)
      (by simp)
      (fun a b _ _ ha hb ↦ by simpa using Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by simpa using Submodule.smul_mem _ c ha)
      a.property
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨rho.dual g ell, dual_smul_mem_cyclicDual rho ell g⟩, rfl⟩

section ProductGermSpace

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The continuation-germ space of a product component is the span of synchronized branch sums;
no additivity of the two coordinate branch ranks is asserted. -/
theorem continuationGermSpace_prod_eq_span_synchronized
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W)
    (z₀ : ℂ) (F : ℂ → V) (H : ℂ → W) :
    continuationGermSpace (rho.prod sigma) (dualProd a b) z₀ (fun z ↦ (F z, H z)) =
      Submodule.span ℂ (productContinuationBranchSet rho sigma a b z₀ F H) := by
  rw [continuationGermSpace_eq_span_branches, continuationBranchSet_prod]

end ProductGermSpace

section BasisChangeGermSpace

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The actual continuation-germ space is independent of a constant basis choice in the ambient
representation. -/
theorem continuationGermSpace_transport (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) :
    continuationGermSpace (transportRepresentation e rho) (e.symm.dualMap ell) z₀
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
    (hanalytic : ∀ a : (cyclicDual rho ell).toSubmodule, AnalyticOnNhd ℂ (fun z ↦ (a : Module.Dual ℂ V) (F z)) U) :
    LinearMap.ker (cyclicGermMap rho ell z₀ F) =
      cyclicVanishing rho ell (fun z : U ↦ F z) := by
  ext a
  rw [LinearMap.mem_ker]
  change componentGermMap z₀ F (a : Module.Dual ℂ V) = 0 ↔
    (a : Module.Dual ℂ V) ∈ vanishingSubmodule (fun z : U ↦ F z)
  rw [componentGermMap_eq_zero_iff,
    component_eventuallyEq_zero_iff_mem_vanishingSubmodule
      hUopen hUconn hz₀ F (a : Module.Dual ℂ V) (hanalytic a)]

/-- First isomorphism theorem for the actual analytic component-germ space.  Together with
`ker_cyclicGermMap`, its domain is `C_ell / (C_ell ∩ N_F)`. -/
noncomputable def cyclicQuotientEquivContinuationGerms
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) :
    (↥(cyclicDual rho ell).toSubmodule ⧸ LinearMap.ker (cyclicGermMap rho ell z₀ F)) ≃ₗ[ℂ]
      continuationGermSpace rho ell z₀ F :=
  (cyclicGermMap rho ell z₀ F).quotKerEquivRange

/-- On a connected analytic domain, the first-isomorphism equivalence has the intrinsic domain
`C_ell / (C_ell ∩ N_F)`, rather than an opaque kernel of the germ map. -/
noncomputable def cyclicVanishingQuotientEquivContinuationGerms
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (F : ℂ → V)
    (hanalytic : ∀ a : (cyclicDual rho ell).toSubmodule, AnalyticOnNhd ℂ (fun z ↦ (a : Module.Dual ℂ V) (F z)) U) :
    (↥(cyclicDual rho ell).toSubmodule ⧸
      cyclicVanishing rho ell (fun z : U ↦ F z)) ≃ₗ[ℂ]
      continuationGermSpace rho ell z₀ F :=
  (Submodule.quotEquivOfEq _ _
    (ker_cyclicGermMap hUopen hUconn hz₀ rho ell F hanalytic).symm).trans
      (cyclicQuotientEquivContinuationGerms rho ell z₀ F)

section ProductQuotientGerms

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- The intrinsic observable quotient of a product analytic component is exactly the span of its
synchronized continuation branches.  The same group element indexes both coordinate germs, so
this equivalence makes no assertion that the coordinate branch ranks add. -/
noncomputable def cyclicProductVanishingQuotientEquivSynchronizedGerms
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (rho : Representation ℂ G V) (sigma : Representation ℂ G W)
    (a : Module.Dual ℂ V) (b : Module.Dual ℂ W)
    (F : ℂ → V) (H : ℂ → W)
    (hanalytic : ∀ c : (cyclicDual (rho.prod sigma) (dualProd a b)).toSubmodule,
      AnalyticOnNhd ℂ (fun z ↦ (c : Module.Dual ℂ (V × W)) (F z, H z)) U) :
    ((cyclicDual (rho.prod sigma) (dualProd a b)).toSubmodule ⧸
      cyclicVanishing (rho.prod sigma) (dualProd a b)
        (fun z : U ↦ (F z, H z))) ≃ₗ[ℂ]
      Submodule.span ℂ (productContinuationBranchSet rho sigma a b z₀ F H) := by
  rw [← continuationGermSpace_prod_eq_span_synchronized rho sigma a b z₀ F H]
  exact cyclicVanishingQuotientEquivContinuationGerms hUopen hUconn hz₀
    (rho.prod sigma) (dualProd a b) (fun z ↦ (F z, H z)) hanalytic

end ProductQuotientGerms

/-- For an equivariant analytic function on the connected plane, the continuation branch space
is zero exactly when the actual scalar component is the zero function. -/
theorem continuationGermSpace_eq_bot_iff [MulAction G ℂ]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) (hF : ∀ g z, F (g • z) = rho g (F z))
    (hanalytic : ∀ a : (cyclicDual rho ell).toSubmodule,
      AnalyticOnNhd ℂ (fun z ↦ (a : Module.Dual ℂ V) (F z)) Set.univ) :
    continuationGermSpace rho ell z₀ F = ⊥ ↔ componentMap F ell = 0 := by
  constructor
  · intro hspace
    let a : (cyclicDual rho ell).toSubmodule := ⟨ell, ell_mem_cyclicDual rho ell⟩
    have ha : cyclicGermMap rho ell z₀ F a = 0 := by
      have hrange : cyclicGermMap rho ell z₀ F a ∈
          continuationGermSpace rho ell z₀ F := ⟨a, rfl⟩
      rw [hspace, Submodule.mem_bot] at hrange
      exact hrange
    have hvanish : a ∈ cyclicVanishing (X := (Set.univ : Set ℂ)) rho ell
        (fun z ↦ F (z : ℂ)) := by
      rw [← ker_cyclicGermMap isOpen_univ isPreconnected_univ
        (Set.mem_univ z₀) rho ell F hanalytic, LinearMap.mem_ker]
      exact ha
    change ell ∈ vanishingSubmodule (fun z : (Set.univ : Set ℂ) ↦ F (z : ℂ)) at hvanish
    rw [mem_vanishingSubmodule_iff] at hvanish
    ext z
    simpa using hvanish ⟨z, Set.mem_univ z⟩
  · intro hell
    have hfunctions : cyclicComponentRange rho ell F = ⊥ :=
      (cyclicComponentRange_eq_bot_iff rho ell F hF).2 hell
    rw [continuationGermSpace, LinearMap.range_eq_bot]
    ext a
    have ha : cyclicComponentMap rho ell F a = 0 := by
      have hrange : cyclicComponentMap rho ell F a ∈ cyclicComponentRange rho ell F := ⟨a, rfl⟩
      rw [hfunctions, Submodule.mem_bot] at hrange
      exact hrange
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z ↦ congrFun ha z

/-- The detected analytic germ space has dimension at most the ambient representation. -/
theorem finrank_continuationGermSpace_le [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) :
    Module.finrank ℂ (continuationGermSpace rho ell z₀ F) ≤ Module.finrank ℂ V := by
  calc
    Module.finrank ℂ (continuationGermSpace rho ell z₀ F) ≤
        Module.finrank ℂ (cyclicDual rho ell).toSubmodule :=
      LinearMap.finrank_range_le (cyclicGermMap rho ell z₀ F)
    _ ≤ Module.finrank ℂ (Module.Dual ℂ V) := (cyclicDual rho ell).toSubmodule.finrank_le
    _ = Module.finrank ℂ V := Subspace.dual_finrank_eq

end CyclicGerms

end TauCeti.ObservableComponentContinuation

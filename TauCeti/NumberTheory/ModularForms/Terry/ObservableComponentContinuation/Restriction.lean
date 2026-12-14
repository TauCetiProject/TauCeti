/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.ObservableComponentContinuation.Monodromy
/-!
# Restricting observable cyclic spaces to subgroups

The branch space generated after pullback to a subgroup is controlled by the subgroup cyclic
dual. It may be smaller than the original cyclic space even though the pulled-back ambient local
system has unchanged rank.
-/
@[expose] public section
open Filter Set MulAction UpperHalfPlane
open scoped Manifold Topology UpperHalfPlane

namespace TauCeti.ObservableComponentContinuation
variable {k G X V : Type*} [CommRing k] [Group G]
  [AddCommGroup V] [Module k V]
/-- The cyclic dual space generated using only elements of a subgroup. -/
def restrictedCyclicDual (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) : Submodule k (Module.Dual k V) :=
  Submodule.span k (Set.range fun h : H ↦ rho.dual h ell)

theorem restricted_dual_smul_mem (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (h : H) :
    rho.dual h ell ∈ restrictedCyclicDual rho H ell :=
  Submodule.subset_span ⟨h, rfl⟩

theorem ell_mem_restrictedCyclicDual (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) : ell ∈ restrictedCyclicDual rho H ell := by
  have h := restricted_dual_smul_mem rho H ell (1 : H)
  change rho.dual (1 : G) ell ∈ restrictedCyclicDual rho H ell at h
  simpa only [map_one, one_apply_eq_self] using h

/-- The subgroup-generated cyclic dual, with its genuine restricted dual action. -/
def restrictedCyclicDualSubrepresentation (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) : Subrepresentation (rho.dual.comp H.subtype) where
  toSubmodule := restrictedCyclicDual rho H ell
  apply_mem_toSubmodule g a ha := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨h, rfl⟩
      have hmem : rho.dual ((g : G) * (h : G)) ell ∈ restrictedCyclicDual rho H ell := by
        simpa using restricted_dual_smul_mem rho H ell (g * h)
      change rho.dual (g : G) (rho.dual (h : G) ell) ∈ restrictedCyclicDual rho H ell
      simpa only [map_mul, mul_apply_eq_comp] using hmem
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ c ha

/-- The actual representation of `H` on its generated cyclic dual. -/
def restrictedCyclicDualRepresentation (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) : Representation k H (restrictedCyclicDual rho H ell) :=
  (restrictedCyclicDualSubrepresentation rho H ell).toRepresentation

/-- Enlarging the allowed subgroup can only enlarge the subgroup-generated cyclic dual. -/
theorem restrictedCyclicDual_mono (rho : Representation k G V) (ell : Module.Dual k V)
    {H K : Subgroup G} (hHK : H ≤ K) :
    restrictedCyclicDual rho H ell ≤ restrictedCyclicDual rho K ell := by
  rw [restrictedCyclicDual, restrictedCyclicDual]
  refine Submodule.span_mono ?_
  rintro _ ⟨h, rfl⟩
  exact ⟨⟨h, hHK h.property⟩, rfl⟩

section BasisChangeRestrictedCyclic

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Constant basis transport carries the subgroup-generated cyclic dual exactly onto the
subgroup-generated cyclic dual for the conjugated representation. -/
theorem map_restrictedCyclicDual_transport (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (H : Subgroup G) (ell : Module.Dual k V) :
    Submodule.map e.symm.dualMap.toLinearMap (restrictedCyclicDual rho H ell) =
      restrictedCyclicDual (transportRepresentation e rho) H (e.symm.dualMap ell) := by
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact Submodule.span_induction
      (p := fun (b : Module.Dual k V) _ ↦ e.symm.dualMap b ∈
        restrictedCyclicDual (transportRepresentation e rho) H (e.symm.dualMap ell))
      (fun _ hb ↦ by
        rcases hb with ⟨h, rfl⟩
        rw [dualMap_transportRepresentation_apply]
        exact restricted_dual_smul_mem _ H _ h)
      (by simp)
      (fun a b _ _ ha hb ↦ by simpa using Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by simpa using Submodule.smul_mem _ c ha)
      ha
  · rw [restrictedCyclicDual]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, rfl⟩
    change (transportRepresentation e rho).dual (h : G) (e.symm.dualMap ell) ∈
      Submodule.map e.symm.dualMap.toLinearMap (restrictedCyclicDual rho H ell)
    rw [← dualMap_transportRepresentation_apply]
    exact ⟨rho.dual (h : G) ell, restricted_dual_smul_mem rho H ell h, rfl⟩

/-- Membership in a subgroup-generated cyclic dual is invariant under constant basis
transport. -/
theorem dualMap_mem_restrictedCyclicDual_transport_iff (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (a : Module.Dual k V) :
    e.symm.dualMap a ∈
      restrictedCyclicDual (transportRepresentation e rho) H (e.symm.dualMap ell) ↔
      a ∈ restrictedCyclicDual rho H ell := by
  constructor
  · intro ha
    have hm : e.symm.dualMap a ∈
        Submodule.map e.symm.dualMap.toLinearMap (restrictedCyclicDual rho H ell) := by
      rw [map_restrictedCyclicDual_transport]
      exact ha
    rcases hm with ⟨b, hb, hba⟩
    have hba' : b = a := by
      apply LinearMap.ext
      intro v
      have hv := congrArg (fun q : Module.Dual k W ↦ q (e v)) hba
      simpa using hv
    exact hba' ▸ hb
  · intro ha
    have hm : e.symm.dualMap a ∈
        Submodule.map e.symm.dualMap.toLinearMap (restrictedCyclicDual rho H ell) :=
      ⟨a, ha, rfl⟩
    rw [map_restrictedCyclicDual_transport] at hm
    exact hm

/-- The explicit linear equivalence between subgroup-generated cyclic dual spaces under a
constant basis change. -/
noncomputable def restrictedCyclicDualTransportEquiv (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (H : Subgroup G) (ell : Module.Dual k V) :
    restrictedCyclicDual rho H ell ≃ₗ[k]
      restrictedCyclicDual (transportRepresentation e rho) H (e.symm.dualMap ell) := by
  let f : restrictedCyclicDual rho H ell →ₗ[k]
      restrictedCyclicDual (transportRepresentation e rho) H (e.symm.dualMap ell) :=
    (e.symm.dualMap.toLinearMap.domRestrict (restrictedCyclicDual rho H ell)).codRestrict
      (restrictedCyclicDual (transportRepresentation e rho) H (e.symm.dualMap ell))
      (fun a ↦ (dualMap_mem_restrictedCyclicDual_transport_iff e rho H ell a).2 a.property)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    have hdual := congrArg Subtype.val hab
    change e.symm.dualMap (a : Module.Dual k V) =
      e.symm.dualMap (b : Module.Dual k V) at hdual
    exact e.symm.dualMap.injective hdual
  · intro b
    let a : Module.Dual k V := e.dualMap b
    have hback : e.symm.dualMap a = (b : Module.Dual k W) := by
      ext w
      simp [a]
    have ha : a ∈ restrictedCyclicDual rho H ell :=
      (dualMap_mem_restrictedCyclicDual_transport_iff e rho H ell a).1
        (hback ▸ b.property)
    refine ⟨⟨a, ha⟩, ?_⟩
    apply Subtype.ext
    exact hback

@[simp]
theorem restrictedCyclicDualTransportEquiv_apply (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (H : Subgroup G) (ell : Module.Dual k V)
    (a : restrictedCyclicDual rho H ell) :
    ((restrictedCyclicDualTransportEquiv e rho H ell a :
      restrictedCyclicDual (transportRepresentation e rho) H (e.symm.dualMap ell)) :
        Module.Dual k W) = e.symm.dualMap (a : Module.Dual k V) := by
  rfl

/-- Constant basis transport intertwines the genuine restricted actions on the two subgroup
cyclic duals. -/
@[simp]
theorem restrictedCyclicDualTransportEquiv_toRepresentation (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (H : Subgroup G) (ell : Module.Dual k V)
    (h : H) (a : restrictedCyclicDual rho H ell) :
    restrictedCyclicDualTransportEquiv e rho H ell
        (restrictedCyclicDualRepresentation rho H ell h a) =
      restrictedCyclicDualRepresentation (transportRepresentation e rho) H
        (e.symm.dualMap ell) h (restrictedCyclicDualTransportEquiv e rho H ell a) := by
  apply Subtype.ext
  change e.symm.dualMap (rho.dual (h : G) (a : Module.Dual k V)) =
    (transportRepresentation e rho).dual (h : G)
      (e.symm.dualMap (a : Module.Dual k V))
  exact dualMap_transportRepresentation_apply e rho (h : G) a

end BasisChangeRestrictedCyclic

/-- Restricting the allowed deck group can only shrink the detected cyclic space. -/
theorem restrictedCyclicDual_le_cyclicDual (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) :
    restrictedCyclicDual rho H ell ≤ (cyclicDual rho ell).toSubmodule := by
  rw [restrictedCyclicDual, cyclicDual]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨h, rfl⟩
  exact Submodule.subset_span ⟨(h : G), rfl⟩

/-- Allowing the whole group recovers the ordinary cyclic dual exactly. -/
theorem restrictedCyclicDual_top (rho : Representation k G V) (ell : Module.Dual k V) :
    restrictedCyclicDual rho ⊤ ell = (cyclicDual rho ell).toSubmodule := by
  apply le_antisymm
  · exact restrictedCyclicDual_le_cyclicDual rho ⊤ ell
  · rw [cyclicDual, restrictedCyclicDual]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩

/-- Evaluation restricted to the cyclic space generated by `H`. -/
def restrictedComponentMap (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (F : X → V) :
    restrictedCyclicDual rho H ell →ₗ[k] X → k :=
  (componentMap F).domRestrict (restrictedCyclicDual rho H ell)

/-- The concrete component-function space generated by the subgroup `H`. -/
def restrictedComponentRange (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (F : X → V) : Submodule k (X → k) :=
  LinearMap.range (restrictedComponentMap rho H ell F)

/-- Enlarging the subgroup can only enlarge the concrete space of detected component
functions. -/
theorem restrictedComponentRange_mono (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V) {H K : Subgroup G} (hHK : H ≤ K) :
    restrictedComponentRange rho H ell F ≤ restrictedComponentRange rho K ell F := by
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a, restrictedCyclicDual_mono rho ell hHK a.property⟩, rfl⟩

/-- The subgroup-generated component space is contained in the space generated by the full
deck group.  It need not be equal to it. -/
theorem restrictedComponentRange_le_cyclicComponentRange
    (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (F : X → V) :
    restrictedComponentRange rho H ell F ≤ cyclicComponentRange rho ell F := by
  rintro f ⟨a, rfl⟩
  refine ⟨Submodule.inclusion (restrictedCyclicDual_le_cyclicDual rho H ell) a, ?_⟩
  rfl

/-- Allowing the whole group recovers the ordinary cyclic component range exactly. -/
theorem restrictedComponentRange_top (rho : Representation k G V)
    (ell : Module.Dual k V) (F : X → V) :
    restrictedComponentRange rho ⊤ ell F = cyclicComponentRange rho ell F := by
  apply le_antisymm
  · exact restrictedComponentRange_le_cyclicComponentRange rho ⊤ ell F
  · rintro _ ⟨a, rfl⟩
    refine ⟨⟨a, ?_⟩, rfl⟩
    rw [restrictedCyclicDual_top]
    exact a.property

/-- For an equivariant vector-valued function, the component range detected by any subgroup is
zero exactly when the original component function is zero. -/
theorem restrictedComponentRange_eq_bot_iff [MulAction G X]
    (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) :
    restrictedComponentRange rho H ell F = ⊥ ↔ componentMap F ell = 0 := by
  constructor
  · intro hrange
    have hmem : restrictedComponentMap rho H ell F
        ⟨ell, ell_mem_restrictedCyclicDual rho H ell⟩ ∈
        restrictedComponentRange rho H ell F := ⟨_, rfl⟩
    rw [hrange, Submodule.mem_bot] at hmem
    exact hmem
  · intro hell
    rw [restrictedComponentRange, LinearMap.range_eq_bot]
    ext a x
    change (a : Module.Dual k V) (F x) = 0
    have hellmem : ell ∈ vanishingSubmodule F := by
      rw [vanishingSubmodule, LinearMap.mem_ker]
      exact hell
    have ha : (a : Module.Dual k V) ∈ vanishingSubmodule F := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ a.property
      · rintro b ⟨h, rfl⟩
        exact dual_smul_mem_vanishingSubmodule rho F hF hellmem (h : G)
      · exact Submodule.zero_mem _
      · exact fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb
      · exact fun c _ _ ha ↦ Submodule.smul_mem _ c ha
    rw [mem_vanishingSubmodule_iff] at ha
    exact ha x

/-- Relations among the subgroup-generated components. -/
def restrictedCyclicVanishing (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (F : X → V) :
    Submodule k (restrictedCyclicDual rho H ell) :=
  (vanishingSubmodule F).comap (restrictedCyclicDual rho H ell).subtype

/-- The subgroup component map has exactly the global relations inherited from `N_F`. -/
theorem ker_restrictedComponentMap (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (F : X → V) :
    LinearMap.ker (restrictedComponentMap rho H ell F) =
      restrictedCyclicVanishing rho H ell F := by
  ext a
  simp [restrictedComponentMap, restrictedCyclicVanishing, vanishingSubmodule,
    LinearMap.mem_ker]

/-- The subgroup-generated relations are the intersection with the global annihilator, expressed
on underlying dual vectors. -/
theorem mem_restrictedCyclicVanishing_iff (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (F : X → V) (a : restrictedCyclicDual rho H ell) :
    a ∈ restrictedCyclicVanishing rho H ell F ↔
      (a : Module.Dual k V) ∈ vanishingSubmodule F :=
  Iff.rfl

/-- For an equivariant function, the global relations in the subgroup cyclic dual are stable
under the genuine restricted action of `H`. -/
def restrictedCyclicVanishingSubrepresentation [MulAction G X]
    (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) :
    Subrepresentation (restrictedCyclicDualRepresentation rho H ell) where
  toSubmodule := restrictedCyclicVanishing rho H ell F
  apply_mem_toSubmodule h a ha := by
    change (rho.dual (h : G) (a : Module.Dual k V)) ∈ vanishingSubmodule F
    exact dual_smul_mem_vanishingSubmodule rho F hF ha (h : G)

section BasisChangeRestrictedQuotient

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Constant basis transport maps the denominator of the subgroup observable quotient exactly
onto the transported denominator. -/
theorem map_restrictedCyclicVanishing_transport (e : V ≃ₗ[k] W)
    (rho : Representation k G V) (H : Subgroup G)
    (ell : Module.Dual k V) (F : X → V) :
    Submodule.map (restrictedCyclicDualTransportEquiv e rho H ell).toLinearMap
      (restrictedCyclicVanishing rho H ell F) =
      restrictedCyclicVanishing (transportRepresentation e rho) H
        (e.symm.dualMap ell) (fun x ↦ e (F x)) := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    change e.symm.dualMap (a : Module.Dual k V) ∈
      vanishingSubmodule (fun x ↦ e (F x))
    change (a : Module.Dual k V) ∈ vanishingSubmodule F at ha
    rw [mem_vanishingSubmodule_iff] at ha ⊢
    intro x
    simpa using ha x
  · intro hb
    rcases (restrictedCyclicDualTransportEquiv e rho H ell).surjective b with ⟨a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    change (a : Module.Dual k V) ∈ vanishingSubmodule F
    change e.symm.dualMap (a : Module.Dual k V) ∈
      vanishingSubmodule (fun x ↦ e (F x)) at hb
    rw [mem_vanishingSubmodule_iff] at hb ⊢
    intro x
    simpa using hb x

end BasisChangeRestrictedQuotient

end TauCeti.ObservableComponentContinuation

namespace TauCeti.ObservableComponentContinuation

variable {G X V : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The actual observable representation after restricting loops to `H`: its carrier is exactly
`C_(ell,H) / (C_(ell,H) ∩ N_F)`, so its rank may drop under restriction. -/
def restrictedObservableQuotientRepresentation [MulAction G X]
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) :
    Representation ℂ H
      (restrictedCyclicDual rho H ell ⧸ restrictedCyclicVanishing rho H ell F) :=
  (restrictedCyclicVanishingSubrepresentation rho H ell F hF).quotient

omit [FiniteDimensional ℂ V] in
@[simp]
theorem restrictedObservableQuotientRepresentation_apply_mk [MulAction G X]
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x))
    (h : H) (a : restrictedCyclicDual rho H ell) :
    restrictedObservableQuotientRepresentation rho H ell F hF h ⟦a⟧ =
      ⟦restrictedCyclicDualRepresentation rho H ell h a⟧ := by
  rfl

/-- The full observable quotient representation restricted from `G` to `H`.  Its carrier and
rank are unchanged; this must be distinguished from the possibly smaller quotient generated by
`H`-loops. -/
def fullObservableQuotientRepresentationRestricted [MulAction G X]
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) :=
  (observableQuotientRepresentation rho ell F hF).comp H.subtype

omit [FiniteDimensional ℂ V] in
/-- The canonical map from the subgroup-generated observable quotient to the full observable
quotient.  It is induced by inclusion of cyclic duals and preserves exactly the global
relations. -/
def restrictedQuotientToFull (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V) :
    (restrictedCyclicDual rho H ell ⧸ restrictedCyclicVanishing rho H ell F) →ₗ[ℂ]
      ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F) :=
  (restrictedCyclicVanishing rho H ell F).mapQ (cyclicVanishing rho ell F)
    (Submodule.inclusion (restrictedCyclicDual_le_cyclicDual rho H ell)) (by
      intro a ha
      exact ha)

omit [FiniteDimensional ℂ V] in
@[simp]
theorem restrictedQuotientToFull_apply_mk (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V) (a : restrictedCyclicDual rho H ell) :
    restrictedQuotientToFull rho H ell F ⟦a⟧ =
      ⟦Submodule.inclusion (restrictedCyclicDual_le_cyclicDual rho H ell) a⟧ := by
  rfl

omit [FiniteDimensional ℂ V] in
/-- The canonical subgroup-to-full quotient map is injective: no new relation is introduced by
viewing an `H`-generated functional in the full cyclic dual. -/
theorem restrictedQuotientToFull_injective (rho : Representation ℂ G V)
    (H : Subgroup G) (ell : Module.Dual ℂ V) (F : X → V) :
    Function.Injective (restrictedQuotientToFull rho H ell F) := by
  rw [← LinearMap.ker_eq_bot]
  apply le_antisymm
  · intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ a =>
        change
          (Submodule.Quotient.mk
              (Submodule.inclusion (restrictedCyclicDual_le_cyclicDual rho H ell) a) :
            (cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F) = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero] at hq
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
        exact hq
  · exact bot_le

/-- The branch rank detected after restricting loops cannot exceed the branch rank detected by
the full deck group.  This compares the actual observable quotients, not the unchanged rank of
the restricted ambient representation. -/
theorem finrank_restrictedObservableQuotient_le (rho : Representation ℂ G V)
    (H : Subgroup G) (ell : Module.Dual ℂ V) (F : X → V) :
    Module.finrank ℂ
        (restrictedCyclicDual rho H ell ⧸ restrictedCyclicVanishing rho H ell F) ≤
      Module.finrank ℂ ((cyclicDual rho ell).toSubmodule ⧸ cyclicVanishing rho ell F) :=
  (restrictedQuotientToFull rho H ell F).finrank_le_finrank_of_injective
    (restrictedQuotientToFull_injective rho H ell F)

omit [FiniteDimensional ℂ V] in
/-- The canonical injection intertwines subgroup-generated monodromy with the restriction of
the full observable monodromy. -/
theorem restrictedQuotientToFull_intertwines [MulAction G X]
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) (h : H) :
    (restrictedQuotientToFull rho H ell F).comp
        (restrictedObservableQuotientRepresentation rho H ell F hF h) =
      (fullObservableQuotientRepresentationRestricted rho H ell F hF h).comp
        (restrictedQuotientToFull rho H ell F) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a => rfl

section BasisChangeRestrictedQuotient

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Constant basis change induces an explicit complex-linear equivalence of subgroup observable
quotients, transporting both the cyclic numerator and its global-relation denominator. -/
noncomputable def restrictedCyclicQuotientTransportEquiv (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V) :
    (restrictedCyclicDual rho H ell ⧸ restrictedCyclicVanishing rho H ell F) ≃ₗ[ℂ]
      (restrictedCyclicDual (transportRepresentation e rho) H (e.symm.dualMap ell) ⧸
        restrictedCyclicVanishing (transportRepresentation e rho) H
          (e.symm.dualMap ell) (fun x ↦ e (F x))) :=
  Submodule.Quotient.equiv _ _ (restrictedCyclicDualTransportEquiv e rho H ell)
    (map_restrictedCyclicVanishing_transport e rho H ell F)

omit [FiniteDimensional ℂ V] in
@[simp]
theorem restrictedCyclicQuotientTransportEquiv_mk (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V)
    (a : restrictedCyclicDual rho H ell) :
    restrictedCyclicQuotientTransportEquiv e rho H ell F ⟦a⟧ =
      ⟦restrictedCyclicDualTransportEquiv e rho H ell a⟧ := by
  rfl

omit [FiniteDimensional ℂ V] in
/-- Subgroup quotient basis transport intertwines the restricted observable monodromy on every
quotient class. -/
theorem restrictedCyclicQuotientTransportEquiv_observable [MulAction G X]
    (e : V ≃ₗ[ℂ] W) (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) (h : H)
    (q : (restrictedCyclicDual rho H ell ⧸ restrictedCyclicVanishing rho H ell F)) :
    restrictedCyclicQuotientTransportEquiv e rho H ell F
        (restrictedObservableQuotientRepresentation rho H ell F hF h q) =
      restrictedObservableQuotientRepresentation (transportRepresentation e rho) H
        (e.symm.dualMap ell) (fun x ↦ e (F x))
        (transportFunction_equivariant e rho F hF) h
        (restrictedCyclicQuotientTransportEquiv e rho H ell F q) := by
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
      change ⟦restrictedCyclicDualTransportEquiv e rho H ell
          (restrictedCyclicDualRepresentation rho H ell h a)⟧ =
        ⟦restrictedCyclicDualRepresentation (transportRepresentation e rho) H
          (e.symm.dualMap ell) h (restrictedCyclicDualTransportEquiv e rho H ell a)⟧
      rw [restrictedCyclicDualTransportEquiv_toRepresentation]

omit [FiniteDimensional ℂ V] in
/-- Linear-map conjugating identity for restricted observable monodromy under basis transport. -/
theorem restrictedCyclicQuotientTransportEquiv_intertwines [MulAction G X]
    (e : V ≃ₗ[ℂ] W) (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V)
    (hF : ∀ g x, F (g • x) = rho g (F x)) (h : H) :
    (restrictedCyclicQuotientTransportEquiv e rho H ell F).toLinearMap.comp
        (restrictedObservableQuotientRepresentation rho H ell F hF h) =
      (restrictedObservableQuotientRepresentation (transportRepresentation e rho) H
          (e.symm.dualMap ell) (fun x ↦ e (F x))
          (transportFunction_equivariant e rho F hF) h).comp
        (restrictedCyclicQuotientTransportEquiv e rho H ell F).toLinearMap := by
  apply LinearMap.ext
  intro q
  exact restrictedCyclicQuotientTransportEquiv_observable e rho H ell F hF h q

end BasisChangeRestrictedQuotient

/-- The germ map generated after restricting the deck group to `H`. -/
noncomputable def restrictedGermMap
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    restrictedCyclicDual rho H ell →ₗ[ℂ] Filter.Germ (𝓝 z₀) ℂ :=
  (componentGermMap z₀ F).domRestrict (restrictedCyclicDual rho H ell)

/-- The actual component-germ space generated by loops whose deck elements lie in `H`. -/
noncomputable def restrictedContinuationGermSpace
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    Submodule ℂ (Filter.Germ (𝓝 z₀) ℂ) :=
  LinearMap.range (restrictedGermMap rho H ell z₀ F)

/-- The genuine component-germ branches indexed by elements of the subgroup `H`, before taking
their linear span. -/
noncomputable def restrictedContinuationBranchSet
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    Set (Filter.Germ (𝓝 z₀) ℂ) :=
  Set.range fun h : H ↦ componentGermMap z₀ F (rho.dual h ell)

omit [FiniteDimensional ℂ V] in
/-- Enlarging the subgroup enlarges the genuine set of subgroup-indexed continuation
branches. -/
theorem restrictedContinuationBranchSet_mono (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V)
    {H K : Subgroup G} (hHK : H ≤ K) :
    restrictedContinuationBranchSet rho H ell z₀ F ⊆
      restrictedContinuationBranchSet rho K ell z₀ F := by
  rintro _ ⟨h, rfl⟩
  exact ⟨⟨h, hHK h.property⟩, rfl⟩

omit [FiniteDimensional ℂ V] in
/-- Allowing every group element recovers the ordinary continuation branch set exactly. -/
theorem restrictedContinuationBranchSet_top (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    restrictedContinuationBranchSet rho ⊤ ell z₀ F =
      continuationBranchSet rho ell z₀ F := by
  ext germ
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(g : G), rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩

omit [FiniteDimensional ℂ V] in
/-- Enlarging the subgroup can only enlarge the generated continuation-germ space. -/
theorem restrictedContinuationGermSpace_mono (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V)
    {H K : Subgroup G} (hHK : H ≤ K) :
    restrictedContinuationGermSpace rho H ell z₀ F ≤
      restrictedContinuationGermSpace rho K ell z₀ F := by
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨a, restrictedCyclicDual_mono rho ell hHK a.property⟩, rfl⟩

section BasisChangeRestrictedGerms

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

omit [FiniteDimensional ℂ V] in
/-- The subgroup germ map commutes with the explicit subgroup cyclic-dual basis transport
equivalence. -/
@[simp]
theorem restrictedGermMap_transport_apply (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (H : Subgroup G) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) (a : restrictedCyclicDual rho H ell) :
    restrictedGermMap (transportRepresentation e rho) H (e.symm.dualMap ell) z₀
      (fun z ↦ e (F z)) (restrictedCyclicDualTransportEquiv e rho H ell a) =
      restrictedGermMap rho H ell z₀ F a := by
  change componentGermMap z₀ (fun z ↦ e (F z))
      (e.symm.dualMap (a : Module.Dual ℂ V)) = componentGermMap z₀ F a
  exact componentGermMap_transport e z₀ F a

omit [FiniteDimensional ℂ V] in
/-- Constant basis transport leaves the genuine subgroup-indexed continuation branches
unchanged, with the same subgroup element indexing each branch. -/
theorem restrictedContinuationBranchSet_transport (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (H : Subgroup G) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) :
    restrictedContinuationBranchSet (transportRepresentation e rho) H
      (e.symm.dualMap ell) z₀ (fun z ↦ e (F z)) =
      restrictedContinuationBranchSet rho H ell z₀ F := by
  ext germ
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨h, ?_⟩
    change componentGermMap z₀ F (rho.dual (h : G) ell) =
      componentGermMap z₀ (fun z ↦ e (F z))
        ((transportRepresentation e rho).dual (h : G) (e.symm.dualMap ell))
    rw [← dualMap_transportRepresentation_apply]
    exact (componentGermMap_transport e z₀ F (rho.dual (h : G) ell)).symm
  · rintro ⟨h, rfl⟩
    refine ⟨h, ?_⟩
    change componentGermMap z₀ (fun z ↦ e (F z))
        ((transportRepresentation e rho).dual (h : G) (e.symm.dualMap ell)) =
      componentGermMap z₀ F (rho.dual (h : G) ell)
    rw [← dualMap_transportRepresentation_apply]
    exact componentGermMap_transport e z₀ F (rho.dual (h : G) ell)

end BasisChangeRestrictedGerms

omit [FiniteDimensional ℂ V] in
/-- The subgroup-generated continuation space is exactly the span of the genuine `H`-branches. -/
theorem restrictedContinuationGermSpace_eq_span_branches
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    restrictedContinuationGermSpace rho H ell z₀ F =
      Submodule.span ℂ (restrictedContinuationBranchSet rho H ell z₀ F) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    exact Submodule.span_induction
      (p := fun (b : Module.Dual ℂ V) _ ↦ componentGermMap z₀ F b ∈
        Submodule.span ℂ (restrictedContinuationBranchSet rho H ell z₀ F))
      (fun _ hb ↦ by
        rcases hb with ⟨h, rfl⟩
        exact Submodule.subset_span ⟨h, rfl⟩)
      (by simp)
      (fun a b _ _ ha hb ↦ by simpa using Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by simpa using Submodule.smul_mem _ c ha)
      a.property
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨h, rfl⟩
    exact ⟨⟨rho.dual h ell, restricted_dual_smul_mem rho H ell h⟩, rfl⟩

omit [FiniteDimensional ℂ V] in
/-- Allowing the whole group recovers the ordinary continuation-germ space exactly. -/
theorem restrictedContinuationGermSpace_top (rho : Representation ℂ G V)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    restrictedContinuationGermSpace rho ⊤ ell z₀ F =
      continuationGermSpace rho ell z₀ F := by
  rw [restrictedContinuationGermSpace_eq_span_branches,
    continuationGermSpace_eq_span_branches, restrictedContinuationBranchSet_top]

section BasisChangeRestrictedGermSpace

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

omit [FiniteDimensional ℂ V] in
/-- The subgroup-generated continuation-germ space is independent of a constant basis choice in
the ambient representation. -/
theorem restrictedContinuationGermSpace_transport (e : V ≃ₗ[ℂ] W)
    (rho : Representation ℂ G V) (H : Subgroup G) (ell : Module.Dual ℂ V)
    (z₀ : ℂ) (F : ℂ → V) :
    restrictedContinuationGermSpace (transportRepresentation e rho) H
      (e.symm.dualMap ell) z₀ (fun z ↦ e (F z)) =
      restrictedContinuationGermSpace rho H ell z₀ F := by
  rw [restrictedContinuationGermSpace_eq_span_branches,
    restrictedContinuationGermSpace_eq_span_branches,
    restrictedContinuationBranchSet_transport]

end BasisChangeRestrictedGermSpace

omit [FiniteDimensional ℂ V] in
/-- Subgroup-generated germs form a subspace of the full continuation-germ space; the inclusion
can be strict even though pulling back the ambient local system does not change its rank. -/
theorem restrictedContinuationGermSpace_le
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    restrictedContinuationGermSpace rho H ell z₀ F ≤
      continuationGermSpace rho ell z₀ F := by
  rintro f ⟨a, rfl⟩
  refine ⟨Submodule.inclusion (restrictedCyclicDual_le_cyclicDual rho H ell) a, ?_⟩
  rfl

/-! ### Actual upper-half-plane subgroup germs -/

/-- The germ map of an actual upper-half-plane component after restricting loops to `H`. -/
noncomputable def restrictedUpperHalfPlaneGermMap
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (τ₀ : ℍ) (F : ℍ → V) :
    restrictedCyclicDual rho H ell →ₗ[ℂ] Filter.Germ (𝓝 τ₀) ℂ :=
  (upperHalfPlaneComponentGermMap τ₀ F).domRestrict (restrictedCyclicDual rho H ell)

/-- The actual subgroup-loop-generated continuation germ space on `ℍ`. -/
noncomputable def restrictedUpperHalfPlaneContinuationGermSpace
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (τ₀ : ℍ) (F : ℍ → V) :
    Submodule ℂ (Filter.Germ (𝓝 τ₀) ℂ) :=
  LinearMap.range (restrictedUpperHalfPlaneGermMap rho H ell τ₀ F)

omit [FiniteDimensional ℂ V] in
/-- Holomorphic uniqueness identifies the kernel of the actual `ℍ` subgroup germ map with
`C_(ell,H) ∩ N_F`; no entire extension of `F` to `ℂ` is assumed. -/
theorem ker_restrictedUpperHalfPlaneGermMap
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : Module.Dual ℂ V, MDiff fun τ ↦ a (F τ)) :
    LinearMap.ker (restrictedUpperHalfPlaneGermMap rho H ell τ₀ F) =
      restrictedCyclicVanishing rho H ell F := by
  ext a
  rw [LinearMap.mem_ker]
  change upperHalfPlaneComponentGermMap τ₀ F (a : Module.Dual ℂ V) = 0 ↔
    (a : Module.Dual ℂ V) ∈ vanishingSubmodule F
  rw [upperHalfPlaneComponentGermMap_eq_zero_iff τ₀ F
    (a : Module.Dual ℂ V) (hF a), mem_vanishingSubmodule_iff]
  exact ⟨fun h τ ↦ congrFun h τ, fun h ↦ funext h⟩

/-- The actual subgroup-generated branch space on `ℍ` is intrinsically the restricted cyclic
quotient, with the equivalence given by the concrete scalar germ map. -/
noncomputable def restrictedCyclicVanishingQuotientEquivUpperHalfPlaneGerms
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (τ₀ : ℍ) (F : ℍ → V)
    (hF : ∀ a : Module.Dual ℂ V, MDiff fun τ ↦ a (F τ)) :
    (restrictedCyclicDual rho H ell ⧸ restrictedCyclicVanishing rho H ell F) ≃ₗ[ℂ]
      restrictedUpperHalfPlaneContinuationGermSpace rho H ell τ₀ F :=
  (Submodule.quotEquivOfEq _ _
    (ker_restrictedUpperHalfPlaneGermMap rho H ell τ₀ F hF).symm).trans
      (restrictedUpperHalfPlaneGermMap rho H ell τ₀ F).quotKerEquivRange

omit [FiniteDimensional ℂ V] in
/-- On a connected analytic domain, the subgroup germ-map kernel is exactly
`C_(ell,H) ∩ N_F`. -/
theorem ker_restrictedGermMap
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : ℂ → V)
    (hanalytic : ∀ a : Module.Dual ℂ V, AnalyticOnNhd ℂ (fun z ↦ a (F z)) U) :
    LinearMap.ker (restrictedGermMap rho H ell z₀ F) =
      restrictedCyclicVanishing rho H ell (fun z : U ↦ F z) := by
  ext a
  rw [LinearMap.mem_ker]
  change componentGermMap z₀ F (a : Module.Dual ℂ V) = 0 ↔
    (a : Module.Dual ℂ V) ∈ vanishingSubmodule (fun z : U ↦ F z)
  rw [componentGermMap_eq_zero_iff,
    component_eventuallyEq_zero_iff_mem_vanishingSubmodule
      hUopen hUconn hz₀ F (a : Module.Dual ℂ V) (hanalytic a)]

omit [FiniteDimensional ℂ V] in
/-- For an equivariant analytic function on the connected plane, every subgroup-generated germ
space is zero exactly when the original scalar component is the zero function. -/
theorem restrictedContinuationGermSpace_eq_bot_iff [MulAction G ℂ]
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V)
    (hF : ∀ g z, F (g • z) = rho g (F z))
    (hanalytic : ∀ a : Module.Dual ℂ V,
      AnalyticOnNhd ℂ (fun z ↦ a (F z)) Set.univ) :
    restrictedContinuationGermSpace rho H ell z₀ F = ⊥ ↔ componentMap F ell = 0 := by
  constructor
  · intro hspace
    let a : restrictedCyclicDual rho H ell :=
      ⟨ell, ell_mem_restrictedCyclicDual rho H ell⟩
    have ha : restrictedGermMap rho H ell z₀ F a = 0 := by
      have hrange : restrictedGermMap rho H ell z₀ F a ∈
          restrictedContinuationGermSpace rho H ell z₀ F := ⟨a, rfl⟩
      rw [hspace, Submodule.mem_bot] at hrange
      exact hrange
    have hvanish : a ∈ restrictedCyclicVanishing rho H ell
        (fun z : (Set.univ : Set ℂ) ↦ F z) := by
      rw [← ker_restrictedGermMap isOpen_univ isPreconnected_univ
        (Set.mem_univ z₀) rho H ell F hanalytic, LinearMap.mem_ker]
      exact ha
    change ell ∈ vanishingSubmodule
      (fun z : (Set.univ : Set ℂ) ↦ F z) at hvanish
    rw [mem_vanishingSubmodule_iff] at hvanish
    ext z
    simpa using hvanish ⟨z, Set.mem_univ z⟩
  · intro hell
    have hfunctions : restrictedComponentRange rho H ell F = ⊥ :=
      (restrictedComponentRange_eq_bot_iff rho H ell F hF).2 hell
    rw [restrictedContinuationGermSpace, LinearMap.range_eq_bot]
    ext a
    have ha : restrictedComponentMap rho H ell F a = 0 := by
      have hrange : restrictedComponentMap rho H ell F a ∈
          restrictedComponentRange rho H ell F := ⟨a, rfl⟩
      rw [hfunctions, Submodule.mem_bot] at hrange
      exact hrange
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun z ↦ congrFun ha z

/-- First isomorphism theorem for the actual subgroup-generated continuation germs. -/
noncomputable def restrictedQuotientEquivContinuationGerms
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    (↥(restrictedCyclicDual rho H ell) ⧸
      LinearMap.ker (restrictedGermMap rho H ell z₀ F)) ≃ₗ[ℂ]
      restrictedContinuationGermSpace rho H ell z₀ F :=
  (restrictedGermMap rho H ell z₀ F).quotKerEquivRange

/-- On a connected analytic domain, the subgroup-generated branch space is intrinsically
`C_(ell,H) / (C_(ell,H) ∩ N_F)`. -/
noncomputable def restrictedCyclicVanishingQuotientEquivContinuationGerms
    {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : ℂ → V)
    (hanalytic : ∀ a : Module.Dual ℂ V, AnalyticOnNhd ℂ (fun z ↦ a (F z)) U) :
    (↥(restrictedCyclicDual rho H ell) ⧸
      restrictedCyclicVanishing rho H ell (fun z : U ↦ F z)) ≃ₗ[ℂ]
      restrictedContinuationGermSpace rho H ell z₀ F :=
  (Submodule.quotEquivOfEq _ _
    (ker_restrictedGermMap hUopen hUconn hz₀ rho H ell F hanalytic).symm).trans
      (restrictedQuotientEquivContinuationGerms rho H ell z₀ F)

/-- The subgroup-generated continuation germ space has dimension at most the ambient
representation. -/
theorem finrank_restrictedContinuationGermSpace_le
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (z₀ : ℂ) (F : ℂ → V) :
    Module.finrank ℂ (restrictedContinuationGermSpace rho H ell z₀ F) ≤
      Module.finrank ℂ V := by
  calc
    Module.finrank ℂ (restrictedContinuationGermSpace rho H ell z₀ F) ≤
        Module.finrank ℂ (restrictedCyclicDual rho H ell) :=
      LinearMap.finrank_range_le (restrictedGermMap rho H ell z₀ F)
    _ ≤ Module.finrank ℂ (Module.Dual ℂ V) := (restrictedCyclicDual rho H ell).finrank_le
    _ = Module.finrank ℂ V := Subspace.dual_finrank_eq

/-- First isomorphism theorem for the component functions generated after restriction to `H`.
Its kernel is exactly `C_(ell,H) ∩ N_F` by `ker_restrictedComponentMap`. -/
noncomputable def restrictedQuotientEquivComponentRange
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V) :
    (↥(restrictedCyclicDual rho H ell) ⧸
      LinearMap.ker (restrictedComponentMap rho H ell F)) ≃ₗ[ℂ]
      restrictedComponentRange rho H ell F :=
  (restrictedComponentMap rho H ell F).quotKerEquivRange

/-- The subgroup-generated component space has dimension at most the ambient representation. -/
theorem finrank_restrictedComponentRange_le
    (rho : Representation ℂ G V) (H : Subgroup G)
    (ell : Module.Dual ℂ V) (F : X → V) :
    Module.finrank ℂ (restrictedComponentRange rho H ell F) ≤ Module.finrank ℂ V := by
  calc
    Module.finrank ℂ (restrictedComponentRange rho H ell F) ≤
        Module.finrank ℂ (restrictedCyclicDual rho H ell) :=
      LinearMap.finrank_range_le (restrictedComponentMap rho H ell F)
    _ ≤ Module.finrank ℂ (Module.Dual ℂ V) := (restrictedCyclicDual rho H ell).finrank_le
    _ = Module.finrank ℂ V := Subspace.dual_finrank_eq

/-! ### Actual finite-index quotient covers -/

/-- The intrinsic modular curve attached to a subgroup of the effective level-two deck group. -/
abbrev YSubgroup (H : Subgroup GammaTwoPSL) := orbitRel.Quotient H ℍ

/-- Every subgroup of the free properly discontinuous effective level-two action gives its own
actual quotient covering of the upper half-plane. -/
theorem ySubgroupIsQuotientCoveringMap (H : Subgroup GammaTwoPSL) :
    IsQuotientCoveringMap (Quotient.mk (orbitRel H ℍ)) H :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The actual map `Y_H → Y₂` induced by inclusion of deck groups. -/
noncomputable def ySubgroupToYTwo (H : Subgroup GammaTwoPSL) : C(YSubgroup H, YTwo) :=
  H.orbitRelQuotientContinuousMap ℍ

/-- The quotient projections commute with the actual map `Y_H → Y₂`. -/
@[simp]
theorem ySubgroupToYTwo_projection (H : Subgroup GammaTwoPSL) (τ : ℍ) :
    ySubgroupToYTwo H (Quotient.mk (orbitRel H ℍ) τ) =
      Quotient.mk (orbitRel GammaTwoPSL ℍ) τ :=
  H.orbitRelQuotientContinuousMap_mk τ

/-! ### Actual analytic continuation on the subgroup quotient -/

/-- The scalar local branch on `Y_H` selected by an actual lift in the upper half-plane. -/
noncomputable def ySubgroupLocalComponent
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (H : Subgroup GammaTwoPSL) (τ₀ : ℍ) (ell : Module.Dual ℂ W) (F : ℍ → W) :
    YSubgroup H → ℂ :=
  fun y ↦ ell (F ((ySubgroupIsQuotientCoveringMap H).isLocalHomeomorph.localInverseAt τ₀ y))

/-- Pulling the selected subgroup-quotient branch back to `ℍ` recovers its upstairs scalar
component near the chosen lift. -/
theorem ySubgroupLocalComponent_comp_projection_eventuallyEq
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (H : Subgroup GammaTwoPSL) (τ₀ : ℍ) (ell : Module.Dual ℂ W) (F : ℍ → W) :
    ySubgroupLocalComponent H τ₀ ell F ∘ Quotient.mk (orbitRel H ℍ) =ᶠ[𝓝 τ₀]
      fun τ ↦ ell (F τ) := by
  have hinv :=
    (ySubgroupIsQuotientCoveringMap H).isLocalHomeomorph.localInverseAt_comp_eventuallyEq
      (e := τ₀) (z := τ₀) (Continuous.continuousAt continuous_id)
      (ySubgroupIsQuotientCoveringMap H).isLocalHomeomorph.self_mem_localInverseAt_target
      (Filter.EventuallyEq.rfl :
        (Quotient.mk (orbitRel H ℍ)) ∘ id =ᶠ[𝓝 τ₀] Quotient.mk (orbitRel H ℍ))
  filter_upwards [hinv] with τ hτ
  simp only [Function.comp_apply, id_eq] at hτ ⊢
  rw [ySubgroupLocalComponent, hτ]

/-- The endpoint lift selected by the native covering monodromy on `Y_H`. -/
noncomputable def ySubgroupPathEndpointLift (H : Subgroup GammaTwoPSL)
    {x y : YSubgroup H} (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {x}) :
    (Quotient.mk (orbitRel H ℍ)) ⁻¹' {y} :=
  (ySubgroupIsQuotientCoveringMap H).isCoveringMap.monodromy γ τ

/-- Analytic continuation of a scalar subgroup-quotient branch along a homotopy class of paths. -/
noncomputable def ySubgroupAnalyticContinuation
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (H : Subgroup GammaTwoPSL) {x y : YSubgroup H}
    (γ : Path.Homotopic.Quotient x y)
    (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {x})
    (ell : Module.Dual ℂ W) (F : ℍ → W) : YSubgroup H → ℂ :=
  ySubgroupLocalComponent H (ySubgroupPathEndpointLift H γ τ) ell F

/-- The native lift of a representative path in `Y_H`. -/
noncomputable def ySubgroupLiftedPathAlongPath (H : Subgroup GammaTwoPSL)
    {x y : YSubgroup H} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {x}) : C(unitInterval, ℍ) :=
  (ySubgroupIsQuotientCoveringMap H).isCoveringMap.liftPath γ.toContinuousMap τ (by
    simpa using τ.property.symm)

/-- The native subgroup lift projects to the original path at every parameter. -/
theorem ySubgroupLiftedPathAlongPath_lifts (H : Subgroup GammaTwoPSL)
    {x y : YSubgroup H} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {x}) :
    Quotient.mk (orbitRel H ℍ) ∘ ySubgroupLiftedPathAlongPath H γ τ = γ :=
  (ySubgroupIsQuotientCoveringMap H).isCoveringMap.liftPath_lifts
    γ.toContinuousMap (τ : ℍ) (by simpa using τ.property.symm)

/-- The projected subgroup lift is literally the same path after applying `Y_H → Y₂`. -/
theorem ySubgroupLiftedPath_projects_to_yTwo (H : Subgroup GammaTwoPSL)
    {x y : YSubgroup H} (γ : Path x y)
    (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {x}) :
    Quotient.mk (orbitRel GammaTwoPSL ℍ) ∘ ySubgroupLiftedPathAlongPath H γ τ =
      ySubgroupToYTwo H ∘ γ := by
  funext t
  rw [Function.comp_apply, Function.comp_apply, ← ySubgroupToYTwo_projection]
  exact congrArg (ySubgroupToYTwo H) (congrFun (ySubgroupLiftedPathAlongPath_lifts H γ τ) t)

/-- Changing an actual `Y_H` lift by `h` changes its scalar germ by the restricted
contragredient action of `h⁻¹`. -/
theorem ySubgroupLocalComponent_change_lift_eventuallyEq
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL) (F : ℍ → W)
    (hF : ∀ h : H, ∀ z, F (h • z) = rho (h : GammaTwoPSL) (F z))
    (τ₀ : ℍ) (ell : Module.Dual ℂ W) (h : H) :
    ySubgroupLocalComponent H (h • τ₀) ell F =ᶠ[
      𝓝 (Quotient.mk (orbitRel H ℍ) τ₀)]
      ySubgroupLocalComponent H τ₀ (rho.dual ((h : GammaTwoPSL)⁻¹) ell) F := by
  let c := ySubgroupIsQuotientCoveringMap H
  let p : ℍ → YSubgroup H := Quotient.mk (orbitRel H ℍ)
  have hτ : p τ₀ ∈
      (c.isLocalHomeomorph.localInverseAt τ₀).source :=
    c.isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hhτ : p τ₀ ∈
      (c.isLocalHomeomorph.localInverseAt (h • τ₀)).source := by
    have := c.isLocalHomeomorph.apply_self_mem_localInverseAt_source
      (x := h • τ₀)
    rwa [c.map_smul] at this
  filter_upwards [
    (c.isLocalHomeomorph.localInverseAt τ₀).open_source.mem_nhds hτ,
    (c.isLocalHomeomorph.localInverseAt
      (h • τ₀)).open_source.mem_nhds hhτ,
    c.eventually_deckChange_eq ⟨hτ, hhτ⟩]
      with y hy hy' hdeck
  have hlift := c.deckChange_smul_localInverseAt ⟨hy, hy'⟩
  rw [c.deckChange_self_smul] at hdeck
  rw [hdeck] at hlift
  simp only [ySubgroupLocalComponent]
  change ell (F ((ySubgroupIsQuotientCoveringMap H).isLocalHomeomorph.localInverseAt
      (h • τ₀) y)) =
    (rho.dual ((h : GammaTwoPSL)⁻¹) ell)
      (F ((ySubgroupIsQuotientCoveringMap H).isLocalHomeomorph.localInverseAt τ₀ y))
  rw [← hlift, hF]
  change ell (rho (h : GammaTwoPSL) _) = ell (rho (((h : GammaTwoPSL)⁻¹)⁻¹) _)
  rw [inv_inv]

/-- Around a genuine loop of `Y_H`, continuation is the local branch indexed by the inverse
of its detected deck element. -/
theorem ySubgroupAnalyticContinuation_loop_eventuallyEq
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL) (F : ℍ → W)
    (hF : ∀ h : H, ∀ z, F (h • z) = rho (h : GammaTwoPSL) (F z))
    {y : YSubgroup H} (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {y})
    (ell : Module.Dual ℂ W) (γ : FundamentalGroup (YSubgroup H) y) :
    ySubgroupAnalyticContinuation H γ.asHom τ ell F =ᶠ[𝓝 y]
      ySubgroupLocalComponent H τ
        (rho.dual (((deckElement (ySubgroupIsQuotientCoveringMap H) τ γ : H) :
          GammaTwoPSL)⁻¹) ell) F := by
  have hend : (ySubgroupPathEndpointLift H γ.asHom τ : ℍ) =
      deckElement (ySubgroupIsQuotientCoveringMap H) τ γ • (τ : ℍ) :=
    (deckElement_smul (ySubgroupIsQuotientCoveringMap H) τ γ).symm
  unfold ySubgroupAnalyticContinuation
  rw [hend]
  have hbase : Quotient.mk (orbitRel H ℍ) (τ : ℍ) = y := τ.property
  simpa only [hbase] using
    ySubgroupLocalComponent_change_lift_eventuallyEq rho H F hF (τ : ℍ) ell
      (deckElement (ySubgroupIsQuotientCoveringMap H) τ γ)

/-- Pulling a continued `Y_H` loop branch back along its actual quotient projection gives the
upstairs scalar germ indexed by `ρ.dual(deck⁻¹)`. -/
theorem ySubgroupAnalyticContinuation_loop_comp_projection_eventuallyEq
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL) (F : ℍ → W)
    (hF : ∀ h : H, ∀ z, F (h • z) = rho (h : GammaTwoPSL) (F z))
    {y : YSubgroup H} (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {y})
    (ell : Module.Dual ℂ W) (γ : FundamentalGroup (YSubgroup H) y) :
    ySubgroupAnalyticContinuation H γ.asHom τ ell F ∘ Quotient.mk (orbitRel H ℍ) =ᶠ[
      𝓝 (τ : ℍ)]
      fun z ↦ (rho.dual (((deckElement (ySubgroupIsQuotientCoveringMap H) τ γ : H) :
        GammaTwoPSL)⁻¹) ell) (F z) := by
  have hp : Filter.Tendsto (Quotient.mk (orbitRel H ℍ)) (𝓝 (τ : ℍ)) (𝓝 y) := by
    have hp0 : Filter.Tendsto (Quotient.mk (orbitRel H ℍ)) (𝓝 (τ : ℍ))
        (𝓝 (Quotient.mk (orbitRel H ℍ) (τ : ℍ))) :=
      (continuous_quot_mk : Continuous (Quotient.mk (orbitRel H ℍ))).continuousAt
    rw [τ.property] at hp0
    exact hp0
  exact ((ySubgroupAnalyticContinuation_loop_eventuallyEq rho H F hF τ ell γ).comp_tendsto hp).trans
    (by
      exact ySubgroupLocalComponent_comp_projection_eventuallyEq H (τ : ℍ)
        (rho.dual (((deckElement (ySubgroupIsQuotientCoveringMap H) τ γ : H) :
          GammaTwoPSL)⁻¹) ell) F)

section ActualRestrictedAmbientLocalSystem

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- The actual ambient local system on `Y_H`.  It has the same standard fibre `W` as the
ambient system on `Y₂`; only its deck representation is restricted along `H ↪ Γ(2)/{±I}`. -/
noncomputable def ySubgroupAmbientLocalSystem (rho : Representation ℂ GammaTwoPSL W)
    (H : Subgroup GammaTwoPSL) : VectorBundleCore ℂ (YSubgroup H) W ℍ :=
  (ySubgroupIsQuotientCoveringMap H).associatedCore
    (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits

/-- The natural map from the total space associated to `ρ|_H` to the total space associated to
`ρ`.  On quotient representatives it is `[τ, v]_H ↦ [τ, v]_Γ`; well-definedness is exactly the
inclusion of the `H` orbit relation in the `Γ(2)/{±I}` orbit relation. -/
noncomputable def ySubgroupAmbientToYTwoTotalMap
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL) :
    (ySubgroupAmbientLocalSystem rho H).TotalSpace →
      (yTwoAmbientLocalSystem rho).TotalSpace := by
  let rhoH := (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits
  let rhoG := (finiteDimensionalContinuousRepresentation rho).toHomUnits
  let qmap : Quotient (TauCeti.associatedOrbitRel ℍ rhoH) →
      Quotient (TauCeti.associatedOrbitRel ℍ rhoG) :=
    Quotient.map id (fun a b hab ↦ by
      change TauCeti.associatedOrbitRel ℍ rhoH a b at hab
      change TauCeti.associatedOrbitRel ℍ rhoG (id a) (id b)
      rw [TauCeti.associatedOrbitRel_iff] at hab ⊢
      obtain ⟨h, hτ, hv⟩ := hab
      exact ⟨(h : GammaTwoPSL), hτ, hv⟩)
  exact fun z ↦
    (yTwoIsQuotientCoveringMap.associatedQuotientHomeomorph rhoG)
      (qmap (((ySubgroupIsQuotientCoveringMap H).associatedQuotientHomeomorph rhoH).symm z))

/-- The natural total-space map really sends the class represented by `(τ,v)` for `H` to the
class represented by the same pair for `Γ(2)/{±I}`. -/
@[simp]
theorem ySubgroupAmbientToYTwoTotalMap_associatedMk
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL)
    (τ : ℍ) (v : W) :
    ySubgroupAmbientToYTwoTotalMap rho H
        ((ySubgroupIsQuotientCoveringMap H).associatedMk
          (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits (τ, v)) =
      yTwoIsQuotientCoveringMap.associatedMk
        (finiteDimensionalContinuousRepresentation rho).toHomUnits (τ, v) := by
  let rhoH := (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits
  let rhoG := (finiteDimensionalContinuousRepresentation rho).toHomUnits
  let qmap : Quotient (TauCeti.associatedOrbitRel ℍ rhoH) →
      Quotient (TauCeti.associatedOrbitRel ℍ rhoG) :=
    Quotient.map id (fun a b hab ↦ by
      change TauCeti.associatedOrbitRel ℍ rhoH a b at hab
      change TauCeti.associatedOrbitRel ℍ rhoG (id a) (id b)
      rw [TauCeti.associatedOrbitRel_iff] at hab ⊢
      obtain ⟨h, hτ, hv⟩ := hab
      exact ⟨(h : GammaTwoPSL), hτ, hv⟩)
  change (yTwoIsQuotientCoveringMap.associatedQuotientHomeomorph rhoG)
      (qmap (((ySubgroupIsQuotientCoveringMap H).associatedQuotientHomeomorph rhoH).symm
        ((ySubgroupIsQuotientCoveringMap H).associatedMk rhoH (τ, v)))) =
    yTwoIsQuotientCoveringMap.associatedMk rhoG (τ, v)
  calc
    _ = (yTwoIsQuotientCoveringMap.associatedQuotientHomeomorph rhoG)
        (qmap (Quotient.mk _ (τ, v))) := by
      rw [← (ySubgroupIsQuotientCoveringMap H).associatedQuotientHomeomorph_mk rhoH]
      rw [Homeomorph.symm_apply_apply]
    _ = (yTwoIsQuotientCoveringMap.associatedQuotientHomeomorph rhoG)
        (Quotient.mk _ (τ, v)) := by rfl
    _ = _ := yTwoIsQuotientCoveringMap.associatedQuotientHomeomorph_mk rhoG (τ, v)

/-- On represented points the total-space map lies over the actual quotient map
`Y_H → Y₂`. -/
theorem ySubgroupAmbientToYTwoTotalMap_proj_associatedMk
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL)
    (τ : ℍ) (v : W) :
    (ySubgroupAmbientToYTwoTotalMap rho H
      ((ySubgroupIsQuotientCoveringMap H).associatedMk
        (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits
        (τ, v))).proj =
      ySubgroupToYTwo H
        ((ySubgroupIsQuotientCoveringMap H).associatedMk
          (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits
          (τ, v)).proj := by
  rw [ySubgroupAmbientToYTwoTotalMap_associatedMk]
  simp only [IsQuotientCoveringMap.associatedMk_proj, ySubgroupToYTwo_projection]

/-- The natural total-space map lies over `Y_H → Y₂` on every point, not only on a chosen
quotient representative. -/
theorem ySubgroupAmbientToYTwoTotalMap_proj
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL)
    (z : (ySubgroupAmbientLocalSystem rho H).TotalSpace) :
    (ySubgroupAmbientToYTwoTotalMap rho H z).proj = ySubgroupToYTwo H z.proj := by
  let rhoH := (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits
  obtain ⟨⟨τ, v⟩, rfl⟩ := (ySubgroupIsQuotientCoveringMap H).associatedMk_surjective rhoH z
  exact ySubgroupAmbientToYTwoTotalMap_proj_associatedMk rho H τ v

/-- The natural map of associated total spaces is continuous.  This follows from the open
quotient presentation: after precomposition with the `H`-associated quotient map it is exactly
the continuous `Γ(2)/{±I}`-associated quotient map. -/
theorem continuous_ySubgroupAmbientToYTwoTotalMap
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL) :
    Continuous (ySubgroupAmbientToYTwoTotalMap rho H) := by
  let rhoH := (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits
  let rhoG := (finiteDimensionalContinuousRepresentation rho).toHomUnits
  apply (ySubgroupIsQuotientCoveringMap H).isOpenQuotientMap_associatedMk rhoH
    |>.isQuotientMap.continuous_iff.2
  apply (yTwoIsQuotientCoveringMap.isLocalHomeomorph_associatedMk rhoG).continuous.congr
  intro q
  exact (ySubgroupAmbientToYTwoTotalMap_associatedMk rho H q.1 q.2).symm

/-- A fixed common lift used to compare the actual fibres over `x` and its image in `Y₂`. -/
noncomputable def ySubgroupAmbientCommonLift (H : Subgroup GammaTwoPSL) (x : YSubgroup H) : ℍ :=
  Function.surjInv (ySubgroupIsQuotientCoveringMap H).surjective x

@[simp] theorem ySubgroupAmbientCommonLift_proj (H : Subgroup GammaTwoPSL) (x : YSubgroup H) :
    Quotient.mk (orbitRel H ℍ) (ySubgroupAmbientCommonLift H x) = x :=
  Function.surjInv_eq (ySubgroupIsQuotientCoveringMap H).surjective x

/-- The fibre map is the identity in common-lift coordinates, but has the actual dependent
source and target fibres rather than two unrelated copies of `W`. -/
noncomputable def ySubgroupAmbientPullbackFiberEquiv
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL) (x : YSubgroup H) :
    (ySubgroupAmbientLocalSystem rho H).Fiber x ≃ₗ[ℂ]
      (yTwoAmbientLocalSystem rho).Fiber (ySubgroupToYTwo H x) := by
  let τ := ySubgroupAmbientCommonLift H x
  have hs : x ∈ (ySubgroupAmbientLocalSystem rho H).baseSet τ := by
    rw [← ySubgroupAmbientCommonLift_proj H x]
    exact (ySubgroupIsQuotientCoveringMap H).mem_associatedCore_baseSet_self _ τ
  have ht : ySubgroupToYTwo H x ∈ (yTwoAmbientLocalSystem rho).baseSet τ := by
    rw [← ySubgroupAmbientCommonLift_proj H x, ySubgroupToYTwo_projection]
    exact yTwoIsQuotientCoveringMap.mem_associatedCore_baseSet_self _ τ
  exact ((ySubgroupAmbientLocalSystem rho H).localTriv τ).linearEquivAt ℂ x hs |>.trans
    (((yTwoAmbientLocalSystem rho).localTriv τ).linearEquivAt ℂ _ ht).symm

/-- In the chosen common chart, the typed fibre equivalence preserves the `W` coordinate. -/
theorem ySubgroupAmbientPullbackFiberEquiv_localTriv
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL)
    (x : YSubgroup H) (v : (ySubgroupAmbientLocalSystem rho H).Fiber x) :
    ((yTwoAmbientLocalSystem rho).localTriv (ySubgroupAmbientCommonLift H x)
      ⟨ySubgroupToYTwo H x, ySubgroupAmbientPullbackFiberEquiv rho H x v⟩).2 =
    ((ySubgroupAmbientLocalSystem rho H).localTriv (ySubgroupAmbientCommonLift H x)
      ⟨x, v⟩).2 := by
  let τ := ySubgroupAmbientCommonLift H x
  have hs : x ∈ (ySubgroupAmbientLocalSystem rho H).baseSet τ := by
    rw [← ySubgroupAmbientCommonLift_proj H x]
    exact (ySubgroupIsQuotientCoveringMap H).mem_associatedCore_baseSet_self _ τ
  have ht : ySubgroupToYTwo H x ∈ (yTwoAmbientLocalSystem rho).baseSet τ := by
    rw [← ySubgroupAmbientCommonLift_proj H x, ySubgroupToYTwo_projection]
    exact yTwoIsQuotientCoveringMap.mem_associatedCore_baseSet_self _ τ
  let es := ((ySubgroupAmbientLocalSystem rho H).localTriv τ).linearEquivAt ℂ x hs
  let et := ((yTwoAmbientLocalSystem rho).localTriv τ).linearEquivAt ℂ _ ht
  change et (et.symm (es v)) = es v
  exact et.apply_symm_apply (es v)

/-- On every common covering chart, not only its centre, the actual map preserves fibre
coordinates throughout the common local-inverse neighbourhood. -/
theorem ySubgroupAmbientToYTwoTotalMap_localTriv_snd
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL) (τ y : ℍ)
    (hyH : y ∈ ((ySubgroupIsQuotientCoveringMap H).isLocalHomeomorph.localInverseAt τ).target)
    (hyG : y ∈ (yTwoIsQuotientCoveringMap.isLocalHomeomorph.localInverseAt τ).target)
    (v : W) :
    ((yTwoAmbientLocalSystem rho).localTriv τ
      (ySubgroupAmbientToYTwoTotalMap rho H
        ((ySubgroupIsQuotientCoveringMap H).associatedMk
          (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits (y, v)))).2 =
    ((ySubgroupAmbientLocalSystem rho H).localTriv τ
      ((ySubgroupIsQuotientCoveringMap H).associatedMk
        (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits (y, v))).2 := by
  rw [ySubgroupAmbientToYTwoTotalMap_associatedMk, yTwoAmbientLocalSystem,
    ySubgroupAmbientLocalSystem,
    yTwoIsQuotientCoveringMap.localTriv_associatedMk_of_mem_target
      (finiteDimensionalContinuousRepresentation rho).toHomUnits hyG,
    (ySubgroupIsQuotientCoveringMap H).localTriv_associatedMk_of_mem_target
      (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits hyH]

/-- The typed fibre equivalence is precisely the restriction of the actual total-space map. -/
theorem ySubgroupAmbientToYTwoTotalMap_eq_fiberEquiv
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL)
    (x : YSubgroup H) (v : (ySubgroupAmbientLocalSystem rho H).Fiber x) :
    ySubgroupAmbientToYTwoTotalMap rho H ⟨x, v⟩ =
      ⟨ySubgroupToYTwo H x, ySubgroupAmbientPullbackFiberEquiv rho H x v⟩ := by
  let τ := ySubgroupAmbientCommonLift H x
  let w := ((ySubgroupAmbientLocalSystem rho H).localTriv τ ⟨x, v⟩).2
  have hx : Quotient.mk (orbitRel H ℍ) τ = x := ySubgroupAmbientCommonLift_proj H x
  have hs : x ∈ (ySubgroupAmbientLocalSystem rho H).baseSet τ := by
    rw [← hx]; exact (ySubgroupIsQuotientCoveringMap H).mem_associatedCore_baseSet_self _ τ
  have ht : ySubgroupToYTwo H x ∈ (yTwoAmbientLocalSystem rho).baseSet τ := by
    rw [← hx, ySubgroupToYTwo_projection]
    exact yTwoIsQuotientCoveringMap.mem_associatedCore_baseSet_self _ τ
  have hz : (⟨x, v⟩ : (ySubgroupAmbientLocalSystem rho H).TotalSpace) =
      (ySubgroupIsQuotientCoveringMap H).associatedMk
        (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits (τ, w) := by
    rw [ySubgroupAmbientLocalSystem] at hs ⊢
    apply (((ySubgroupIsQuotientCoveringMap H).associatedCore
      (finiteDimensionalContinuousRepresentation (rho.comp H.subtype)).toHomUnits).localTriv τ
        ).eq_of_apply_eq
    · simpa only [VectorBundleCore.baseSet_at] using hs
    · simpa only [IsQuotientCoveringMap.associatedMk_proj, hx,
        VectorBundleCore.baseSet_at] using hs
    · rw [(ySubgroupIsQuotientCoveringMap H).localTriv_associatedMk_self, hx]
      exact Prod.ext rfl rfl
  have htarget : Quotient.mk (orbitRel GammaTwoPSL ℍ) τ = ySubgroupToYTwo H x := by
    rw [← ySubgroupToYTwo_projection H τ, hx]
  rw [hz, ySubgroupAmbientToYTwoTotalMap_associatedMk]
  apply ((yTwoAmbientLocalSystem rho).localTriv τ).eq_of_apply_eq
  · simpa only [IsQuotientCoveringMap.associatedMk_proj, htarget,
      VectorBundleCore.baseSet_at] using ht
  · simpa only [VectorBundleCore.baseSet_at] using ht
  rw [yTwoAmbientLocalSystem, yTwoIsQuotientCoveringMap.localTriv_associatedMk_self]
  exact Prod.ext htarget (ySubgroupAmbientPullbackFiberEquiv_localTriv rho H x v).symm

/-- Transitions of the actual pulled-back ambient system are exactly `ρ` restricted to `H`.
In particular the fibre stays `W`; this construction does not replace its rank by the rank of
an observable component branch space. -/
@[simp]
theorem ySubgroupAmbientLocalSystem_coordChange_apply
    (rho : Representation ℂ GammaTwoPSL W) (H : Subgroup GammaTwoPSL)
    (e e' : ℍ) (x : YSubgroup H) (v : W) :
    (ySubgroupAmbientLocalSystem rho H).coordChange e e' x v =
      rho ((ySubgroupIsQuotientCoveringMap H).deckChange e e' x : GammaTwoPSL) v := by
  rw [ySubgroupAmbientLocalSystem,
    (ySubgroupIsQuotientCoveringMap H).associatedCore_coordChange,
    finiteDimensionalContinuousRepresentation_toHomUnits_apply]
  rfl

/-- Every element of `H` is realized by an actual loop on `Y_H`; hence restricting the deck
group is the same operation as restricting the loops used to generate component branches. -/
theorem exists_ySubgroup_deckElement_eq (H : Subgroup GammaTwoPSL) {y : YSubgroup H}
    (τ : (Quotient.mk (orbitRel H ℍ)) ⁻¹' {y}) (h : H) :
    ∃ γ : FundamentalGroup (YSubgroup H) y,
      deckElement (ySubgroupIsQuotientCoveringMap H) τ γ = h :=
  exists_deckElement_eq (ySubgroupIsQuotientCoveringMap H) τ h
end ActualRestrictedAmbientLocalSystem

end TauCeti.ObservableComponentContinuation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Topology.Sheaves.Cech.LongExactSequence
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# The short exact sequence `0 → Λ → Z¹ → Z¹/Λ → 0`

Let `B` be a manifold, let `Λ b ≤ T*_b B` be a family of additive subgroups of its cotangent
spaces, for instance the period lattices of a regular Lagrangian torus fibration over `B`, and let
`Z¹/Λ` be the sheaf of closed one-forms modulo `Λ` (`TauCeti.closedFormModPresheaf J Λ`), so that
`Z¹ = Z¹/0` is the sheaf of closed one-forms. This file builds the short exact sequence of sheaves
of abelian groups

`0 → Λ → Z¹ → Z¹/Λ → 0`

(`TauCeti.closedFormModSequence`, `TauCeti.closedFormModSequence_shortExact`), whose connecting
map `H¹(B; Z¹/Λ) → H²(B; Λ)` relates Duistermaat's Lagrangian class of a regular Lagrangian torus
fibration with classes with coefficients in its period lattice.

* **The reduction maps.** For `Λ ≤ Λ'`, reducing classes modulo `Λ'` is a morphism
  `TauCeti.closedFormModSheafMap J hΛ : Z¹/Λ ⟶ Z¹/Λ'` of the sheaves `TauCeti.closedFormModSheaf`.
* **Local surjectivity.** A section of `Z¹/Λ'` is near every point the class of a closed
  one-form, whose class modulo `Λ` is a local preimage. So `Z¹/Λ ⟶ Z¹/Λ'` is locally surjective
  (`TauCeti.isLocallySurjective_closedFormModPresheafMap`), hence an epimorphism of sheaves
  (`TauCeti.epi_closedFormModSheafMap`), although it need not be surjective on sections.
* **The kernel.** The sheaf `Λ` of the sequence is the kernel of `Z¹ ⟶ Z¹/Λ`
  (`TauCeti.closedFormLatticeSheaf`). A local closed one-form lies in it exactly when its values
  lie in `Λ` (`TauCeti.closedFormModPresheafMap_bot_app_eq_zero_iff`), so its sections are the
  closed one-forms with values in `Λ`.

On a compact Hausdorff manifold modelled on a finite-dimensional space (both in `Type`, where Čech
cohomology of sheaves of `ℤ`-modules has its connecting maps), Čech cohomology turns the sequence
into a long exact sequence. The class `[η]_Λ ∈ H¹(B; Z¹/Λ)` of a closed two-form
(`TauCeti.primitiveCechClass`), being the reduction of its class in `H¹(B; Z¹)`, is killed by the
connecting map (`TauCeti.cechCohomologyδ_primitiveCechClass`).

## Main definitions

* `TauCeti.closedFormModSheafMap`: the reduction `Z¹/Λ ⟶ Z¹/Λ'` for `Λ ≤ Λ'`.
* `TauCeti.closedFormLatticeSheaf`: the sheaf of closed one-forms with values in `Λ`.
* `TauCeti.closedFormModSequence`: the sequence `Λ ⟶ Z¹ ⟶ Z¹/Λ`.

## Main results

* `TauCeti.closedFormModSequence_shortExact`: the sequence is short exact.
* `TauCeti.cechCohomologyδ_primitiveCechClass`: the connecting map kills the classes of closed
  two-forms.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the sequence `0 → Λ → Z¹ → Z¹/Λ → 0`).
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Filter
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti

section General

variable {F : Type v} {H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B] {Λ Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}

/-! ### The reduction maps of sheaves -/

/-- **The reduction `Z¹/Λ ⟶ Z¹/Λ'`** modulo larger subgroups `Λ' b ≥ Λ b`, as a morphism of
sheaves. For `Λ = 0` it is the projection `Z¹ ⟶ Z¹/Λ'`. -/
def closedFormModSheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    closedFormModSheaf J Λ ⟶ closedFormModSheaf J Λ' where
  hom := closedFormModPresheafMap J hΛ

/-- The underlying morphism of presheaves of the reduction is
`TauCeti.closedFormModPresheafMap J hΛ`. -/
@[simp]
theorem closedFormModSheafMap_hom (hΛ : ∀ b, Λ b ≤ Λ' b) :
    (closedFormModSheafMap J hΛ).hom = closedFormModPresheafMap J hΛ :=
  (rfl)

/-- **The reduction `Z¹/Λ ⟶ Z¹/Λ'` is locally surjective.** Near every point, a section of
`Z¹/Λ'` is the class of a one-form `α` closed near that point, and the class of `α` modulo `Λ` is
a local preimage. -/
theorem isLocallySurjective_closedFormModPresheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of B))
      (closedFormModPresheafMap J hΛ) := by
  refine ⟨fun {U} τ y hyU ↦ ?_⟩
  obtain ⟨α, hα, hτα⟩ := closedFormModPresheaf.exists_eventually_val_eq τ ⟨y, hyU⟩
  rw [nhds_subtype, eventually_comap] at hτα
  -- an open neighbourhood of `y` in `U` on which `α` is closed and represents `τ`
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 ((hα.and hτα).and (U.isOpen.mem_nhds hyU))
  let V : Opens (TopCat.of B) := ⟨W, hWo⟩
  have hVU : V ≤ U := fun z hz ↦ (hW z hz).2
  refine ⟨V, homOfLE hVU, ⟨closedFormModPresheaf.mk (V := V)
    (fun z ↦ QuotientAddGroup.mk (s := Λ z) (SmoothForm.degreeOneEquiv α z))
    (mk_mem_closedFormModSections J Λ hWo α fun z hz ↦ (hW z hz).1.1), ?_⟩, hyW⟩
  refine closedFormModPresheaf.ext fun z ↦ ?_
  rw [closedFormModPresheafMap_app_apply, closedFormModPresheaf.val_mk, QuotientAddGroup.map_mk,
    AddMonoidHom.id_apply, closedFormModPresheaf_map_apply]
  exact ((hW z z.property).1.2 ⟨z, hVU z.property⟩ rfl).symm

/-- **The reduction `Z¹/Λ ⟶ Z¹/Λ'` is an epimorphism of sheaves**, being locally surjective. -/
theorem epi_closedFormModSheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) : Epi (closedFormModSheafMap J hΛ) := by
  have : Sheaf.IsLocallySurjective (closedFormModSheafMap J hΛ) :=
    isLocallySurjective_closedFormModPresheafMap J hΛ
  infer_instance

/-- **A local closed one-form is killed by `Z¹ ⟶ Z¹/Λ` exactly when its values lie in `Λ`**: the
projection kills a section `τ` of `Z¹` over `V` exactly when at every point `y` of `V` the
covector `τ y` (`TauCeti.closedFormModPresheaf.sectionRep`) lies in `Λ y`. -/
theorem closedFormModPresheafMap_bot_app_eq_zero_iff {V : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) :
    (closedFormModPresheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b)).app (op V) τ = 0 ↔
      ∀ y ∈ V, closedFormModPresheaf.sectionRep τ y ∈ Λ y := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ closedFormModPresheaf.ext fun y ↦ ?_⟩
  · have hy' := congrArg (fun τ' ↦ closedFormModPresheaf.val τ' ⟨y, hy⟩) h
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (closedFormModPresheaf.val τ ⟨y, hy⟩)
    have hrep := (closedFormModPresheaf.sectionRep_eq_iff hy).2 hv.symm
    simp only [closedFormModPresheafMap_app_apply, closedFormModPresheaf_zero_apply, ← hv,
      QuotientAddGroup.map_mk, AddMonoidHom.id_apply, QuotientAddGroup.eq_zero_iff] at hy'
    rwa [hrep]
  · obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (closedFormModPresheaf.val τ y)
    have hrep := (closedFormModPresheaf.sectionRep_eq_iff y.property).2 hv.symm
    rw [closedFormModPresheafMap_app_apply, closedFormModPresheaf_zero_apply, ← hv,
      QuotientAddGroup.map_mk, AddMonoidHom.id_apply, QuotientAddGroup.eq_zero_iff, ← hrep]
    exact h y y.property

end General

/-! ### The sheaf `Λ` and the short exact sequence

The category of sheaves of `ℤ`-modules on `B` is abelian when the modules live in the universe of
`B`, so from here on the model space `F` of `B` lives in that universe too. -/

section Sequence

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B] (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-- **The sheaf `Λ` of closed one-forms with values in `Λ`**: the kernel of the projection
`Z¹ ⟶ Z¹/Λ`. By `TauCeti.closedFormModPresheafMap_bot_app_eq_zero_iff`, its local sections are
the local closed one-forms whose values lie in `Λ`. -/
@[expose] def closedFormLatticeSheaf : TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B) :=
  kernel (closedFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b))

/-- **The sequence `Λ ⟶ Z¹ ⟶ Z¹/Λ`** of sheaves of abelian groups: the inclusion of the closed
one-forms with values in `Λ` into the closed one-forms, followed by the reduction modulo `Λ`. -/
@[expose] def closedFormModSequence : ShortComplex (TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B)) :=
  ShortComplex.mk (kernel.ι (closedFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b)))
    (closedFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b)) (kernel.condition _)

/-- The first object of the sequence is the sheaf `Λ`. -/
@[simp]
theorem closedFormModSequence_X₁ : (closedFormModSequence J Λ).X₁ = closedFormLatticeSheaf J Λ :=
  (rfl)

/-- The middle object of the sequence is the sheaf `Z¹` of closed one-forms. -/
@[simp]
theorem closedFormModSequence_X₂ :
    (closedFormModSequence J Λ).X₂ = closedFormModSheaf J fun _ ↦ ⊥ :=
  (rfl)

/-- The last object of the sequence is the sheaf `Z¹/Λ`. -/
@[simp]
theorem closedFormModSequence_X₃ : (closedFormModSequence J Λ).X₃ = closedFormModSheaf J Λ :=
  (rfl)

/-- The first map of the sequence is the inclusion of `Λ` into `Z¹`. -/
@[simp]
theorem closedFormModSequence_f :
    (closedFormModSequence J Λ).f = kernel.ι (closedFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b)) :=
  (rfl)

/-- The second map of the sequence is the projection `Z¹ ⟶ Z¹/Λ`. -/
@[simp]
theorem closedFormModSequence_g :
    (closedFormModSequence J Λ).g = closedFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b) :=
  (rfl)

/-- **The sequence `0 → Λ → Z¹ → Z¹/Λ → 0` is short exact**: `Λ` is the kernel of the
projection `Z¹ ⟶ Z¹/Λ`, which is an epimorphism of sheaves. -/
theorem closedFormModSequence_shortExact : (closedFormModSequence J Λ).ShortExact :=
  have : Epi (closedFormModSequence J Λ).g := epi_closedFormModSheafMap J fun _ ↦ bot_le
  have : Mono (closedFormModSequence J Λ).f :=
    inferInstanceAs (Mono (kernel.ι (closedFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b))))
  { exact := ShortComplex.exact_kernel (closedFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b)) }

end Sequence

/-! ### The connecting map on classes of closed two-forms

The connecting map of Čech cohomology is available for sheaves of modules over a ring in the
universe of the space, so for `ℤ`-modules `B` and its model space live in `Type`. -/

section Connecting

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type*}
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H) {B : Type} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold J ∞ B] [T2Space B] [CompactSpace B]
  (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-- **The connecting map kills the classes of closed two-forms.** On a compact Hausdorff manifold,
the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` of `0 → Λ → Z¹ → Z¹/Λ → 0` sends the class
`[η]_Λ` of a closed two-form `η` to zero: `[η]_Λ` is the image of the class of `η` in `H¹(B; Z¹)`,
and the connecting map vanishes on the image of `H¹(B; Z¹)`. -/
@[simp]
theorem cechCohomologyδ_primitiveCechClass {η : SmoothForm J B ℝ 2} (hη : η.IsClosed) :
    (closedFormModSequence_shortExact J Λ).cechCohomologyδ 1 (primitiveCechClass Λ η hη) = 0 := by
  rw [← cechCohomology_map_primitiveCechClass (fun _ ↦ ⊥) (fun b ↦ (bot_le : ⊥ ≤ Λ b)) hη]
  have h := ConcreteCategory.congr_hom
    ((closedFormModSequence_shortExact J Λ).cechCohomology_comp_δ 1)
    (primitiveCechClass (fun _ ↦ ⊥) η hη)
  -- the composite applied to the class is the connecting map applied to its image
  exact h.trans (LinearMap.zero_apply _)

end Connecting

end TauCeti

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
  (`TauCeti.closedFormLatticeSheaf`). A local closed one-form is killed by `Z¹ ⟶ Z¹/Λ` exactly
  when its values lie in `Λ` (`TauCeti.closedFormModPresheafMap_bot_app_eq_zero_iff`), so the
  sections of `Λ` are the closed one-forms with values in `Λ`
  (`TauCeti.mem_range_closedFormModSequence_f_app_iff`).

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

variable (Λ) in
/-- The reduction `Z¹/Λ ⟶ Z¹/Λ` modulo the same subgroups is the identity. -/
@[simp]
theorem closedFormModSheafMap_id :
    closedFormModSheafMap J (fun b ↦ le_refl (Λ b)) = 𝟙 (closedFormModSheaf J Λ) :=
  Sheaf.hom_ext (closedFormModPresheafMap_id J Λ)

/-- Composing the reductions `Z¹/Λ ⟶ Z¹/Λ'` and `Z¹/Λ' ⟶ Z¹/Λ''` gives the reduction
`Z¹/Λ ⟶ Z¹/Λ''`. -/
@[reassoc (attr := simp)]
theorem closedFormModSheafMap_comp
    {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hΛ' : ∀ b, Λ' b ≤ Λ'' b) :
    closedFormModSheafMap J hΛ ≫ closedFormModSheafMap J hΛ' =
      closedFormModSheafMap J fun b ↦ (hΛ b).trans (hΛ' b) :=
  Sheaf.hom_ext (closedFormModPresheafMap_comp J hΛ hΛ')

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
  exact closedFormModPresheaf.ext fun z ↦ by
    simpa using ((hW z z.property).1.2 ⟨z, hVU z.property⟩ rfl).symm

/-- **The reduction `Z¹/Λ ⟶ Z¹/Λ'` is an epimorphism of sheaves**, being locally surjective. -/
theorem epi_closedFormModSheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) : Epi (closedFormModSheafMap J hΛ) := by
  have : Sheaf.IsLocallySurjective (closedFormModSheafMap J hΛ) :=
    isLocallySurjective_closedFormModPresheafMap J hΛ
  infer_instance

/-- The projection `Z¹ ⟶ Z¹/Λ` sends a section `τ` of `Z¹` to the classes modulo `Λ` of its
covectors (`TauCeti.closedFormModPresheaf.sectionRep`). -/
theorem closedFormModPresheafMap_bot_app_val {V : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) (y : (V : Set B)) :
    closedFormModPresheaf.val ((closedFormModPresheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b)).app (op V) τ)
      y = QuotientAddGroup.mk (closedFormModPresheaf.sectionRep τ y) := by
  -- `mk_sectionRep` is a simp lemma in the opposite direction, so it is rewritten backwards here
  rw [closedFormModPresheafMap_app_apply, ← closedFormModPresheaf.mk_sectionRep τ y.property]
  exact QuotientAddGroup.map_mk _ _ _ _ _

/-- **A local closed one-form is killed by `Z¹ ⟶ Z¹/Λ` exactly when its values lie in `Λ`**: the
projection kills a section `τ` of `Z¹` over `V` exactly when at every point `y` of `V` the
covector `τ y` (`TauCeti.closedFormModPresheaf.sectionRep`) lies in `Λ y`. -/
theorem closedFormModPresheafMap_bot_app_eq_zero_iff {V : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) :
    (closedFormModPresheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b)).app (op V) τ = 0 ↔
      ∀ y ∈ V, closedFormModPresheaf.sectionRep τ y ∈ Λ y := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ closedFormModPresheaf.ext fun y ↦ ?_⟩
  · simpa [closedFormModPresheafMap_bot_app_val J τ, QuotientAddGroup.eq_zero_iff] using
      congrArg (closedFormModPresheaf.val · ⟨y, hy⟩) h
  · simpa [closedFormModPresheafMap_bot_app_val J τ, QuotientAddGroup.eq_zero_iff] using
      h y y.property

end General

/-! ### The sheaf `Λ` and the short exact sequence

The category of sheaves of `ℤ`-modules on `B` is abelian when the modules live in the universe of
`B`, so from here on the model space `F` of `B` lives in that universe too. -/

section Sequence

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J ∞ B] (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-- **The sheaf `Λ` of closed one-forms with values in `Λ`**: the kernel of the projection
`Z¹ ⟶ Z¹/Λ`. By `TauCeti.mem_range_closedFormModSequence_f_app_iff`, its local sections are
the local closed one-forms whose values lie in `Λ`. It is the first object of
`TauCeti.closedFormModSequence` (`TauCeti.closedFormModSequence_X₁`). -/
def closedFormLatticeSheaf : TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B) :=
  kernel (closedFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b))

/-- **The sequence `Λ ⟶ Z¹ ⟶ Z¹/Λ`** of sheaves of abelian groups: the inclusion of the closed
one-forms with values in `Λ` into the closed one-forms, followed by the reduction modulo `Λ`. -/
abbrev closedFormModSequence : ShortComplex (TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B)) :=
  ShortComplex.kernelSequence (closedFormModSheafMap J fun b ↦ (bot_le : ⊥ ≤ Λ b))

/-- The first object of the sequence `Λ ⟶ Z¹ ⟶ Z¹/Λ` is the sheaf `Λ` of closed one-forms with
values in `Λ`. -/
theorem closedFormModSequence_X₁ :
    (closedFormModSequence J Λ).X₁ = closedFormLatticeSheaf J Λ :=
  (rfl)

/-- **The sequence `0 → Λ → Z¹ → Z¹/Λ → 0` is short exact**: `Λ` is the kernel of the
projection `Z¹ ⟶ Z¹/Λ`, which is an epimorphism of sheaves. -/
theorem closedFormModSequence_shortExact : (closedFormModSequence J Λ).ShortExact :=
  have : Epi (closedFormModSequence J Λ).g := epi_closedFormModSheafMap J fun _ ↦ bot_le
  { exact := ShortComplex.kernelSequence_exact _ }

/-- **The local sections of the sheaf `Λ` are the closed one-forms with values in `Λ`**: a section
`τ` of `Z¹` over `V` comes from a section of `Λ` exactly when at every point `y` of `V` the
covector `τ y` (`TauCeti.closedFormModPresheaf.sectionRep`) lies in `Λ y`. -/
theorem mem_range_closedFormModSequence_f_app_iff {V : Opens (TopCat.of B)}
    (τ : (closedFormModPresheaf J fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) :
    (∃ σ, (closedFormModSequence J Λ).f.hom.app (op V) σ = τ) ↔
      ∀ y ∈ V, closedFormModPresheaf.sectionRep τ y ∈ Λ y := by
  have hS := (closedFormModSequence_shortExact J Λ).exact.map_of_mono_of_preservesKernel
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)) inferInstance inferInstance
  -- membership in the range and the kernel unfold to the two sides; the rewrites
  -- `LinearMap.mem_range`/`LinearMap.mem_ker` do not fire, since `τ` is typed by the presheaf
  -- `closedFormModPresheaf J ⊥` rather than by the bundled sheaf it underlies
  exact (SetLike.ext_iff.1 hS.moduleCat_range_eq_ker τ).trans
    (closedFormModPresheafMap_bot_app_eq_zero_iff J τ)

/-- The covectors of a section of the sheaf `Λ`, seen as a section of `Z¹`, lie in `Λ`. -/
theorem sectionRep_closedFormModSequence_f_app_mem {V : Opens (TopCat.of B)}
    (σ : (closedFormModSequence J Λ).X₁.obj.obj (op V)) {y : B} (hy : y ∈ V) :
    closedFormModPresheaf.sectionRep ((closedFormModSequence J Λ).f.hom.app (op V) σ) y ∈ Λ y :=
  (mem_range_closedFormModSequence_f_app_iff J Λ _).1 ⟨σ, rfl⟩ y hy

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
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans (h.trans (LinearMap.zero_apply _))

end Connecting

end TauCeti

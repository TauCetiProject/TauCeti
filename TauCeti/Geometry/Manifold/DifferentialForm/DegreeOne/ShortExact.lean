/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.ModPresheaf
public import TauCeti.Topology.Sheaves.Cech.LongExactSequence
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# The short exact sequence `0 → Λ → P/0 → P/Λ → 0`

Let `B` be a manifold, let `Λ b ≤ T*_b B` be a family of additive subgroups of its cotangent
spaces, for instance the period lattices of a regular Lagrangian torus fibration over `B`, let
`P b` be a family of additive subgroups of the smooth one-forms on `B`, and let `P/Λ` be the sheaf
of local one-forms satisfying `P` modulo `Λ` (`TauCeti.formModPresheaf J P Λ`), so that `P/0` is
the sheaf of local one-forms satisfying `P`. This file builds the short exact sequence of sheaves of
abelian groups

`0 → Λ → P/0 → P/Λ → 0`

(`TauCeti.formModSequence`, `TauCeti.formModSequence_shortExact`). For the one-forms closed at each
point (`TauCeti.closedAtForms`) it is Duistermaat's sequence `0 → Λ → Z¹ → Z¹/Λ → 0`, whose
connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` relates the Lagrangian class of a regular Lagrangian torus
fibration with classes with coefficients in its period lattice. For all one-forms (`P b = ⊤`) it is
the sequence `0 → Λ → Ω¹ → Ω¹/Λ → 0`; when `Λ` is a smooth lattice subbundle of `T*B`, such as the
period lattice of a regular Lagrangian torus fibration, `Ω¹/Λ` is the sheaf of smooth sections of
the torus bundle `T*B/Λ`.

* **The reduction maps.** For `Λ ≤ Λ'`, reducing classes modulo `Λ'` is a morphism
  `TauCeti.formModSheafMap J P hΛ : P/Λ ⟶ P/Λ'` of the sheaves `TauCeti.formModSheaf`.
* **Local surjectivity.** A section of `P/Λ'` is near every point the class of a one-form
  satisfying `P` near that point, whose class modulo `Λ` is a local preimage. So `P/Λ ⟶ P/Λ'` is
  locally surjective (`TauCeti.isLocallySurjective_formModPresheafMap`), hence an epimorphism of
  sheaves (`TauCeti.epi_formModSheafMap`), although it need not be surjective on sections.
* **The kernel.** The sheaf `Λ` of the sequence is the kernel of `P/0 ⟶ P/Λ`
  (`TauCeti.formLatticeSheaf`). A local one-form satisfying `P` is killed by `P/0 ⟶ P/Λ` exactly
  when its values lie in `Λ` (`TauCeti.formModPresheafMap_bot_app_eq_zero_iff`), so the sections of
  `Λ` are the local one-forms satisfying `P` with values in `Λ`
  (`TauCeti.mem_range_formModSequence_f_app_iff`).
* **Weakening the condition.** For `P ≤ P'`, the inclusions of local one-forms satisfying `P` into
  local one-forms satisfying `P'` form a morphism of short exact sequences
  (`TauCeti.formModSequenceMap`). For the one-forms closed at each point and `P' = ⊤`, it maps
  Duistermaat's sequence to `0 → Λ → Ω¹ → Ω¹/Λ → 0`, so the connecting maps of the two sequences
  are compatible. When every local one-form satisfying `P'` with values in `Λ` satisfies `P`
  locally, the map between the two sheaves `Λ` is an isomorphism
  (`TauCeti.isIso_formModSequenceMap_τ₁`).

## Main definitions

* `TauCeti.formModSheafMap`: the reduction `P/Λ ⟶ P/Λ'` for `Λ ≤ Λ'`.
* `TauCeti.formLatticeSheaf`: the sheaf of local one-forms satisfying `P` with values in `Λ`.
* `TauCeti.formModSequence`: the sequence `Λ ⟶ P/0 ⟶ P/Λ`.
* `TauCeti.formModSheafInclusion`: the inclusion `P/Λ ⟶ P'/Λ` for `P ≤ P'`.
* `TauCeti.formModSequenceMap`: the morphism of sequences induced by `P ≤ P'`.

## Main results

* `TauCeti.epi_formModSheafMap`: the reduction `P/Λ ⟶ P/Λ'` is an epimorphism of sheaves.
* `TauCeti.formModSequence_shortExact`: the sequence is short exact.
* `TauCeti.isIso_formModSequenceMap_τ₁`: the sheaves `Λ` of the sequences for `P ≤ P'` agree
  when `P'` adds no local one-forms with values in `Λ`.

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
  [IsManifold J 1 B] (P : (b : B) → AddSubgroup (SmoothForm J B ℝ 1))
  {Λ Λ' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}

/-! ### The reduction maps of sheaves -/

/-- **The reduction `P/Λ ⟶ P/Λ'`** modulo larger subgroups `Λ' b ≥ Λ b`, as a morphism of
sheaves. For `Λ = 0` it is the projection `P/0 ⟶ P/Λ'`. -/
def formModSheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    formModSheaf J P Λ ⟶ formModSheaf J P Λ' where
  hom := formModPresheafMap J P hΛ

/-- The underlying morphism of presheaves of the reduction is
`TauCeti.formModPresheafMap J P hΛ`. -/
@[simp]
theorem formModSheafMap_hom (hΛ : ∀ b, Λ b ≤ Λ' b) :
    (formModSheafMap J P hΛ).hom = formModPresheafMap J P hΛ :=
  (rfl)

variable (Λ) in
/-- The reduction `P/Λ ⟶ P/Λ` modulo the same subgroups is the identity. -/
@[simp]
theorem formModSheafMap_id :
    formModSheafMap J P (fun b ↦ le_refl (Λ b)) = 𝟙 (formModSheaf J P Λ) :=
  Sheaf.hom_ext (formModPresheafMap_id J P Λ)

/-- Composing the reductions `P/Λ ⟶ P/Λ'` and `P/Λ' ⟶ P/Λ''` gives the reduction
`P/Λ ⟶ P/Λ''`. -/
@[reassoc (attr := simp)]
theorem formModSheafMap_comp
    {Λ'' : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)} (hΛ : ∀ b, Λ b ≤ Λ' b)
    (hΛ' : ∀ b, Λ' b ≤ Λ'' b) :
    formModSheafMap J P hΛ ≫ formModSheafMap J P hΛ' =
      formModSheafMap J P fun b ↦ (hΛ b).trans (hΛ' b) :=
  Sheaf.hom_ext (formModPresheafMap_comp J P hΛ hΛ')

/-- **The reduction `P/Λ ⟶ P/Λ'` is locally surjective.** Near every point, a section of
`P/Λ'` is the class of a one-form `α` satisfying `P` near that point, and the class of `α` modulo
`Λ` is a local preimage. -/
theorem isLocallySurjective_formModPresheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of B))
      (formModPresheafMap J P hΛ) := by
  refine ⟨fun {U} τ y hyU ↦ ?_⟩
  obtain ⟨α, hα, hτα⟩ := formModPresheaf.exists_eventually_val_eq τ ⟨y, hyU⟩
  rw [nhds_subtype, eventually_comap] at hτα
  -- an open neighbourhood of `y` in `U` on which `α` satisfies `P` and represents `τ`
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 ((hα.and hτα).and (U.isOpen.mem_nhds hyU))
  let V : Opens (TopCat.of B) := ⟨W, hWo⟩
  have hVU : V ≤ U := fun z hz ↦ (hW z hz).2
  refine ⟨V, homOfLE hVU, ⟨formModPresheaf.mk (V := V)
    (fun z ↦ QuotientAddGroup.mk (s := Λ z) (SmoothForm.degreeOneEquiv α z))
    (mk_mem_formModSections J P Λ hWo α fun z hz ↦ (hW z hz).1.1), ?_⟩, hyW⟩
  exact formModPresheaf.ext fun z ↦ by
    simpa using ((hW z z.property).1.2 ⟨z, hVU z.property⟩ rfl).symm

/-- **The reduction `P/Λ ⟶ P/Λ'` is an epimorphism of sheaves**, being locally surjective. -/
theorem epi_formModSheafMap (hΛ : ∀ b, Λ b ≤ Λ' b) : Epi (formModSheafMap J P hΛ) := by
  have : Sheaf.IsLocallySurjective (formModSheafMap J P hΛ) :=
    isLocallySurjective_formModPresheafMap J P hΛ
  infer_instance

/-- The projection `P/0 ⟶ P/Λ` sends a section `τ` of `P/0` to the classes modulo `Λ` of its
covectors (`TauCeti.formModPresheaf.sectionRep`). -/
theorem formModPresheafMap_bot_app_val {V : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) (y : (V : Set B)) :
    formModPresheaf.val ((formModPresheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b)).app (op V) τ)
      y = QuotientAddGroup.mk (formModPresheaf.sectionRep τ y) := by
  -- `mk_sectionRep` is a simp lemma in the opposite direction, so it is rewritten backwards here
  rw [formModPresheafMap_app_apply, ← formModPresheaf.mk_sectionRep τ y.property]
  exact QuotientAddGroup.map_mk _ _ _ _ _

/-- **A local one-form satisfying `P` is killed by `P/0 ⟶ P/Λ` exactly when its values lie in
`Λ`**: the projection kills a section `τ` of `P/0` over `V` exactly when at every point `y` of
`V` the covector `τ y` (`TauCeti.formModPresheaf.sectionRep`) lies in `Λ y`. -/
theorem formModPresheafMap_bot_app_eq_zero_iff {V : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) :
    (formModPresheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b)).app (op V) τ = 0 ↔
      ∀ y ∈ V, formModPresheaf.sectionRep τ y ∈ Λ y := by
  refine ⟨fun h y hy ↦ ?_, fun h ↦ formModPresheaf.ext fun y ↦ ?_⟩
  · simpa [formModPresheafMap_bot_app_val J P τ, QuotientAddGroup.eq_zero_iff] using
      congrArg (formModPresheaf.val · ⟨y, hy⟩) h
  · simpa [formModPresheafMap_bot_app_val J P τ, QuotientAddGroup.eq_zero_iff] using
      h y y.property

/-! ### Weakening the condition on the one-forms -/

variable {P} {P' : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)}

variable (Λ) in
/-- **The inclusion `P/Λ ⟶ P'/Λ`** for a weaker condition `P' ≥ P` on the one-forms, as a
morphism of sheaves. For the one-forms closed at each point and `P' = ⊤`, it is the inclusion
`Z¹/Λ ⟶ Ω¹/Λ`. -/
def formModSheafInclusion (hP : ∀ b, P b ≤ P' b) : formModSheaf J P Λ ⟶ formModSheaf J P' Λ where
  hom := formModPresheafInclusion J Λ hP

/-- The underlying morphism of presheaves of the inclusion is
`TauCeti.formModPresheafInclusion J Λ hP`. -/
@[simp]
theorem formModSheafInclusion_hom (hP : ∀ b, P b ≤ P' b) :
    (formModSheafInclusion J Λ hP).hom = formModPresheafInclusion J Λ hP :=
  (rfl)

variable (P Λ) in
/-- The inclusion `P/Λ ⟶ P/Λ` for the same condition is the identity. -/
@[simp]
theorem formModSheafInclusion_id :
    formModSheafInclusion J Λ (fun b ↦ le_refl (P b)) = 𝟙 (formModSheaf J P Λ) :=
  Sheaf.hom_ext (formModPresheafInclusion_id J P Λ)

variable (Λ) in
/-- Composing the inclusions `P/Λ ⟶ P'/Λ` and `P'/Λ ⟶ P''/Λ` gives the inclusion
`P/Λ ⟶ P''/Λ`. -/
@[reassoc (attr := simp)]
theorem formModSheafInclusion_comp {P'' : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)}
    (hP : ∀ b, P b ≤ P' b) (hP' : ∀ b, P' b ≤ P'' b) :
    formModSheafInclusion J Λ hP ≫ formModSheafInclusion J Λ hP' =
      formModSheafInclusion J Λ fun b ↦ (hP b).trans (hP' b) :=
  Sheaf.hom_ext (formModPresheafInclusion_comp J Λ hP hP')

/-- The inclusion `P/Λ ⟶ P'/Λ` commutes with the reductions modulo larger subgroups `Λ' ≥ Λ`. -/
@[reassoc]
theorem formModSheafInclusion_comp_formModSheafMap (hP : ∀ b, P b ≤ P' b)
    (hΛ : ∀ b, Λ b ≤ Λ' b) :
    formModSheafInclusion J Λ hP ≫ formModSheafMap J P' hΛ =
      formModSheafMap J P hΛ ≫ formModSheafInclusion J Λ' hP :=
  Sheaf.hom_ext (formModPresheafInclusion_comp_formModPresheafMap hP hΛ)

end General

/-! ### The sheaf `Λ` and the short exact sequence

The category of sheaves of `ℤ`-modules on `B` is abelian when the modules live in the universe of
`B`, so from here on the model space `F` of `B` lives in that universe too. -/

section Sequence

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ F H) {B : Type u} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold J 1 B] (P : (b : B) → AddSubgroup (SmoothForm J B ℝ 1))
  (Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ))

/-- **The sheaf `Λ` of local one-forms satisfying `P` with values in `Λ`**: the kernel of the
projection `P/0 ⟶ P/Λ`. By `TauCeti.mem_range_formModSequence_f_app_iff`, its local sections are
the local one-forms satisfying `P` whose values lie in `Λ`. It is the first object of
`TauCeti.formModSequence` (`TauCeti.formModSequence_X₁`). -/
def formLatticeSheaf : TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B) :=
  kernel (formModSheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b))

/-- **The sequence `Λ ⟶ P/0 ⟶ P/Λ`** of sheaves of abelian groups: the inclusion of the local
one-forms satisfying `P` with values in `Λ` into the local one-forms satisfying `P`, followed by the
reduction modulo `Λ`. -/
abbrev formModSequence : ShortComplex (TopCat.Sheaf (ModuleCat.{u} ℤ) (TopCat.of B)) :=
  ShortComplex.kernelSequence (formModSheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b))

/-- The first object of the sequence `Λ ⟶ P/0 ⟶ P/Λ` is the sheaf `Λ` of local one-forms
satisfying `P` with values in `Λ`. -/
theorem formModSequence_X₁ :
    (formModSequence J P Λ).X₁ = formLatticeSheaf J P Λ :=
  (rfl)

/-- **The sequence `0 → Λ → P/0 → P/Λ → 0` is short exact**: `Λ` is the kernel of the
projection `P/0 ⟶ P/Λ`, which is an epimorphism of sheaves. -/
theorem formModSequence_shortExact : (formModSequence J P Λ).ShortExact :=
  have : Epi (formModSequence J P Λ).g := epi_formModSheafMap J P fun _ ↦ bot_le
  { exact := ShortComplex.kernelSequence_exact _ }

/-- **The local sections of the sheaf `Λ` are the local one-forms satisfying `P` with values in
`Λ`**: a section `τ` of `P/0` over `V` comes from a section of `Λ` exactly when at every point
`y` of `V` the covector `τ y` (`TauCeti.formModPresheaf.sectionRep`) lies in `Λ y`. -/
theorem mem_range_formModSequence_f_app_iff {V : Opens (TopCat.of B)}
    (τ : (formModPresheaf J P fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))).obj
      (op V)) :
    (∃ σ, (formModSequence J P Λ).f.hom.app (op V) σ = τ) ↔
      ∀ y ∈ V, formModPresheaf.sectionRep τ y ∈ Λ y := by
  have hS := (formModSequence_shortExact J P Λ).exact.map_of_mono_of_preservesKernel
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)) inferInstance inferInstance
  -- membership in the range and the kernel unfold to the two sides; the rewrites
  -- `LinearMap.mem_range`/`LinearMap.mem_ker` do not fire, since `τ` is typed by the presheaf
  -- `formModPresheaf J P ⊥` rather than by the bundled sheaf it underlies
  exact (SetLike.ext_iff.1 hS.moduleCat_range_eq_ker τ).trans
    (formModPresheafMap_bot_app_eq_zero_iff J P τ)

/-- The covectors of a section of the sheaf `Λ`, seen as a section of `P/0`, lie in `Λ`. -/
theorem sectionRep_formModSequence_f_app_mem {V : Opens (TopCat.of B)}
    (σ : (formModSequence J P Λ).X₁.obj.obj (op V)) {y : B} (hy : y ∈ V) :
    formModPresheaf.sectionRep ((formModSequence J P Λ).f.hom.app (op V) σ) y ∈ Λ y :=
  (mem_range_formModSequence_f_app_iff J P Λ _).1 ⟨σ, rfl⟩ y hy

variable {P} {P' : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)}

/-- **The morphism of short exact sequences** from `0 → Λ → P/0 → P/Λ → 0` to
`0 → Λ → P'/0 → P'/Λ → 0` for a weaker condition `P' ≥ P` on the one-forms: the inclusions of
local one-forms satisfying `P` into local one-forms satisfying `P'`, with and without values in
`Λ`, and modulo `Λ`. For the one-forms closed at each point and `P' = ⊤`, it compares
Duistermaat's sequence `0 → Λ → Z¹ → Z¹/Λ → 0` with `0 → Λ → Ω¹ → Ω¹/Λ → 0`. -/
def formModSequenceMap (hP : ∀ b, P b ≤ P' b) :
    formModSequence J P Λ ⟶ formModSequence J P' Λ where
  τ₁ := kernel.map _ _ (formModSheafInclusion J _ hP) (formModSheafInclusion J Λ hP)
    (formModSheafInclusion_comp_formModSheafMap J hP _).symm
  τ₂ := formModSheafInclusion J _ hP
  τ₃ := formModSheafInclusion J Λ hP
  comm₁₂ := kernel.lift_ι _ _ _
  comm₂₃ := formModSheafInclusion_comp_formModSheafMap J hP _

/-- The first component of `TauCeti.formModSequenceMap` is the restriction of the inclusion
`P/0 ⟶ P'/0` to the sheaves `Λ` of local one-forms with values in `Λ`: it commutes with the
inclusions `(formModSequence J P Λ).f` of `Λ`, which simp writes as the kernel inclusions. -/
@[simp, reassoc]
theorem formModSequenceMap_τ₁_comp_kernel_ι (hP : ∀ b, P b ≤ P' b) :
    (formModSequenceMap J Λ hP).τ₁ ≫ kernel.ι (formModSheafMap J P' fun b ↦ (bot_le : ⊥ ≤ Λ b)) =
      kernel.ι (formModSheafMap J P fun b ↦ (bot_le : ⊥ ≤ Λ b)) ≫ formModSheafInclusion J _ hP :=
  (formModSequenceMap J Λ hP).comm₁₂

/-- The middle component of `TauCeti.formModSequenceMap` is the inclusion `P/0 ⟶ P'/0`. -/
@[simp]
theorem formModSequenceMap_τ₂ (hP : ∀ b, P b ≤ P' b) :
    (formModSequenceMap J Λ hP).τ₂ = formModSheafInclusion J _ hP :=
  (rfl)

/-- The last component of `TauCeti.formModSequenceMap` is the inclusion `P/Λ ⟶ P'/Λ`. -/
@[simp]
theorem formModSequenceMap_τ₃ (hP : ∀ b, P b ≤ P' b) :
    (formModSequenceMap J Λ hP).τ₃ = formModSheafInclusion J Λ hP :=
  (rfl)

/-- **The morphism of the sheaves `Λ` keeps the local one-forms**: a section of the sheaf `Λ` of
the sequence for `P` and its image in the sheaf `Λ` of the sequence for `P'` have the same class at
every point. -/
theorem val_formModSequence_f_app_formModSequenceMap_τ₁_app (hP : ∀ b, P b ≤ P' b)
    {V : Opens (TopCat.of B)} (σ : (formModSequence J P Λ).X₁.obj.obj (op V)) (y : (V : Set B)) :
    formModPresheaf.val ((formModSequence J P' Λ).f.hom.app (op V)
        ((formModSequenceMap J Λ hP).τ₁.hom.app (op V) σ)) y =
      formModPresheaf.val ((formModSequence J P Λ).f.hom.app (op V) σ) y := by
  -- the two sides of the commutation `comm₁₂` are evaluated on `σ` by definition
  have e : (formModSequence J P' Λ).f.hom.app (op V)
        ((formModSequenceMap J Λ hP).τ₁.hom.app (op V) σ) =
      (formModPresheafInclusion J (fun b ↦ (⊥ : AddSubgroup (TangentSpace J b →L[ℝ] ℝ))) hP).app
        (op V) ((formModSequence J P Λ).f.hom.app (op V) σ) :=
    congr($((formModSequenceMap J Λ hP).comm₁₂).hom.app (op V) σ)
  rw [e]
  exact formModPresheafInclusion_app_apply hP _ y

/-- A section of the sheaf `Λ` of the sequence for `P'` is a family of classes of local one-forms
satisfying `P`, when every local one-form satisfying `P'` with values in `Λ` satisfies `P`
locally. -/
private theorem val_formModSequence_f_app_mem_formModSections
    (h : ∀ (γ : SmoothForm J B ℝ 1) (b : B), (∀ᶠ y in 𝓝 b, γ ∈ P' y) →
      (∀ᶠ y in 𝓝 b, SmoothForm.degreeOneEquiv γ y ∈ Λ y) → ∀ᶠ y in 𝓝 b, γ ∈ P y)
    {V : Opens (TopCat.of B)} (σ' : (formModSequence J P' Λ).X₁.obj.obj (op V)) :
    formModPresheaf.val ((formModSequence J P' Λ).f.hom.app (op V) σ') ∈
      formModSections J P ⊥ (V : Set B) := by
  refine mem_formModSections_iff.2 fun b ↦ ?_
  obtain ⟨γ, hγP, hγ⟩ := formModPresheaf.exists_eventually_sectionRep_eq
    ((formModSequence J P' Λ).f.hom.app (op V) σ') b.property
  have hΛγ : ∀ᶠ z in 𝓝 (b : B), SmoothForm.degreeOneEquiv γ z ∈ Λ z := by
    filter_upwards [hγ, V.isOpen.mem_nhds b.property] with z hz hzV
    exact hz ▸ sectionRep_formModSequence_f_app_mem J P' Λ σ' hzV
  refine ⟨γ, h γ b hγP hΛγ, ?_⟩
  rw [nhds_subtype, eventually_comap]
  filter_upwards [hγ] with z hz z' hz'
  subst hz'
  exact (formModPresheaf.sectionRep_eq_iff z'.property).1 hz

/-- **When the weaker condition adds no local one-forms with values in `Λ`, the sheaves `Λ`
agree.** If every local one-form satisfying `P'` near a point with values in `Λ` near that point
satisfies `P` near it, the first component of `TauCeti.formModSequenceMap`, the morphism of the
sheaves `Λ` induced by the inclusion `P/0 ⟶ P'/0`, is an isomorphism. For a closed lattice family
`Λ`, a local one-form with values in `Λ` is closed, so the sequences `0 → Λ → Z¹ → Z¹/Λ → 0` and
`0 → Λ → Ω¹ → Ω¹/Λ → 0` have the same sheaf `Λ`. -/
theorem isIso_formModSequenceMap_τ₁ (hP : ∀ b, P b ≤ P' b)
    (h : ∀ (γ : SmoothForm J B ℝ 1) (b : B), (∀ᶠ y in 𝓝 b, γ ∈ P' y) →
      (∀ᶠ y in 𝓝 b, SmoothForm.degreeOneEquiv γ y ∈ Λ y) → ∀ᶠ y in 𝓝 b, γ ∈ P y) :
    IsIso (formModSequenceMap J Λ hP).τ₁ := by
  -- On sections, the sheaves `Λ` embed into the local one-forms.
  have hf (Q : (b : B) → AddSubgroup (SmoothForm J B ℝ 1)) (V : Opens (TopCat.of B)) :
      Function.Injective ((formModSequence J Q Λ).f.hom.app (op V)) := by
    have : Mono (formModSequence J Q Λ).f.hom := (sheafToPresheaf _ _).map_mono _
    exact (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 this (op V))
  have : IsIso ((sheafToPresheaf _ _).map (formModSequenceMap J Λ hP).τ₁) := by
    rw [ObjectProperty.ι_map]
    refine (NatTrans.isIso_iff_isIso_app _).2 fun V ↦ ?_
    obtain ⟨V⟩ := V
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun σ₁ σ₂ hσ ↦ hf _ V (formModPresheaf.ext fun y ↦ ?_), fun σ' ↦ ?_⟩
    · rw [← val_formModSequence_f_app_formModSequenceMap_τ₁_app J Λ hP σ₁ y,
        ← val_formModSequence_f_app_formModSequenceMap_τ₁_app J Λ hP σ₂ y]
      exact congrArg (fun σ ↦ formModPresheaf.val ((formModSequence J P' Λ).f.hom.app (op V) σ)
        y) hσ
    -- A local one-form `τ'` satisfying `P'` with values in `Λ` is a local one-form `τ` satisfying
    -- `P`, with the same classes.
    set τ' := (formModSequence J P' Λ).f.hom.app (op V) σ'
    have hmem := val_formModSequence_f_app_mem_formModSections J Λ h σ'
    set τ := formModPresheaf.mk (V := V) _ hmem
    have hτ (y : B) (hy : y ∈ V) :
        formModPresheaf.sectionRep τ y = formModPresheaf.sectionRep τ' y :=
      (formModPresheaf.sectionRep_eq_iff hy).2
        ((formModPresheaf.val_mk _ _ _).trans ((formModPresheaf.sectionRep_eq_iff hy).1 rfl))
    obtain ⟨σ, hσ⟩ := (mem_range_formModSequence_f_app_iff J P Λ τ).2
      fun y hy ↦ hτ y hy ▸ sectionRep_formModSequence_f_app_mem J P' Λ σ' hy
    refine ⟨σ, hf _ V (formModPresheaf.ext fun y ↦ ?_)⟩
    rw [val_formModSequence_f_app_formModSequenceMap_τ₁_app, hσ]
    exact formModPresheaf.val_mk _ _ _
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

end Sequence

end TauCeti

/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Condensed.Light.Module

import Mathlib.CategoryTheory.EffectiveEpi.Extensive
import Mathlib.Topology.Category.LightProfinite.EffectiveEpi
import Mathlib.CategoryTheory.Sites.Coherent.CoherentTopology

/-!
# Sections of light condensed modules

Evaluation of morphisms on sections preserves subtraction over any coefficient ring. A finite
jointly surjective family of maps of light profinite sets generates a covering sieve of the
coherent topology (`LightProfinite.ofArrows_mem_coherentTopology`). So sections are determined by
their restrictions along such a family, and sections over its members that agree wherever two
members meet glue to a section over the base. In particular sections are determined by their
restrictions to two closed subsets covering the base.
-/

public section

universe u

open CategoryTheory Limits Opposite

/-- A finite jointly surjective family of maps of light profinite sets generates a covering sieve
of the coherent topology. -/
lemma LightProfinite.ofArrows_mem_coherentTopology {α : Type} [Finite α] {S : LightProfinite.{u}}
    {T : α → LightProfinite.{u}} (π : (a : α) → T a ⟶ S) (hπ : ∀ s, ∃ a t, π a t = s) :
    Sieve.ofArrows T π ∈ coherentTopology LightProfinite S := by
  have hfam : EffectiveEpiFamily T π := by
    rw [← effectiveEpi_desc_iff_effectiveEpiFamily, LightProfinite.effectiveEpi_iff_surjective]
    intro s
    obtain ⟨a, t, rfl⟩ := hπ s
    exact ⟨Sigma.ι T a t, by rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]⟩
  exact coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
    ⟨α, inferInstance, T, π, hfam, fun a ↦ Sieve.ofArrows_mk _ _ a⟩

namespace LightCondMod

/-- Evaluating a difference of light condensed module maps subtracts their evaluations. -/
@[simp]
lemma hom_app_sub_apply {R : Type u} [Ring R] {M N : LightCondMod R} (f g : M ⟶ N)
    (S : LightProfinite.{u}) (s : M.obj.obj (Opposite.op S)) :
    (f - g).hom.app (Opposite.op S) s =
      f.hom.app (Opposite.op S) s - g.hom.app (Opposite.op S) s := by
  have h := (sheafToPresheaf (coherentTopology LightProfinite.{u}) (ModuleCat R) ⋙
    (evaluation _ _).obj (Opposite.op S)).map_sub (f := f) (g := g)
  simpa only [Functor.comp_map, evaluation_obj_map, ObjectProperty.ι_map,
    ModuleCat.hom_sub, LinearMap.sub_apply] using congrArg (fun h => h.hom s) h

variable {R : Type u} [Ring R] (M : LightCondMod R)

/-- Restricting a section twice is restricting it along the composite. This is
`Functor.map_comp_apply` for restriction along opposite morphisms, with the composite taken in
`LightProfinite` so that no separate `op_comp` step is needed. -/
lemma map_map {S T U : LightProfinite.{u}} (f : T ⟶ S) (g : U ⟶ T) (x : M.obj.obj (op S)) :
    M.obj.map g.op (M.obj.map f.op x) = M.obj.map (g ≫ f).op x := by
  rw [op_comp, Functor.map_comp_apply]

/-- Sections of a light condensed module are determined by their restrictions along a finite
jointly surjective family of maps of light profinite sets. -/
lemma ext_of_jointly_surjective {α : Type} [Finite α] {S : LightProfinite.{u}}
    {T : α → LightProfinite.{u}} (π : (a : α) → T a ⟶ S) (hπ : ∀ s, ∃ a t, π a t = s)
    {x y : M.obj.obj (op S)} (h : ∀ a, M.obj.map (π a).op x = M.obj.map (π a).op y) :
    x = y := by
  let e (z : M.obj.obj (op S)) : ModuleCat.of R R ⟶ M.obj.obj (op S) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z)
  have he := M.property.hom_ext_ofArrows π (LightProfinite.ofArrows_mem_coherentTopology π hπ)
    (x := e x) (y := e y) fun a ↦ by
      ext
      simp [e, h a]
  simpa [e] using congrArg (fun g ↦ g.hom (1 : R)) he

/-- Sections over an empty light profinite set are equal. -/
lemma ext_of_isEmpty {S : LightProfinite.{u}} (hS : IsEmpty S) {x y : M.obj.obj (op S)} :
    x = y :=
  ext_of_jointly_surjective M (α := Empty) (T := fun e ↦ e.elim) (fun e ↦ e.elim)
    (fun s ↦ hS.elim s) fun e ↦ e.elim

/-- Sections over a finite jointly surjective family of maps of light profinite sets glue to a
section over the base, provided that they agree wherever two members of the family meet: their
restrictions along any two maps `f`, `g` with `f ≫ π a = g ≫ π b` coincide. -/
lemma exists_map_eq_of_jointly_surjective {α : Type} [Finite α] {S : LightProfinite.{u}}
    {T : α → LightProfinite.{u}} (π : (a : α) → T a ⟶ S) (hπ : ∀ s, ∃ a t, π a t = s)
    (x : (a : α) → M.obj.obj (op (T a)))
    (hx : ∀ ⦃W : LightProfinite.{u}⦄ (a b : α) (f : W ⟶ T a) (g : W ⟶ T b),
      f ≫ π a = g ≫ π b → M.obj.map f.op (x a) = M.obj.map g.op (x b)) :
    ∃ y : M.obj.obj (op S), ∀ a, M.obj.map (π a).op y = x a := by
  let e (a : α) : ModuleCat.of R R ⟶ M.obj.obj (op (T a)) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (x a))
  obtain ⟨g, hg, -⟩ := M.property.existsUnique_amalgamation_ofArrows π
    (LightProfinite.ofArrows_mem_coherentTopology π hπ) e fun W a b f g hfg ↦ by
      ext
      simpa [e] using hx a b f g hfg
  exact ⟨g.hom 1, fun a ↦ by simpa [e] using congrArg (fun h ↦ h.hom (1 : R)) (hg a)⟩

/-- Sections over a light profinite set are determined by their restrictions along the maps that
land in one of two closed subsets covering it. -/
lemma ext_of_isClosed_cover {W : LightProfinite.{u}} {K₁ K₂ : Set W} (h₁ : IsClosed K₁)
    (h₂ : IsClosed K₂) (hcov : ∀ w, w ∈ K₁ ∨ w ∈ K₂) {x y : M.obj.obj (op W)}
    (hx₁ : ∀ ⦃T : LightProfinite.{u}⦄ (π : T ⟶ W), (∀ t, π t ∈ K₁) →
      M.obj.map π.op x = M.obj.map π.op y)
    (hx₂ : ∀ ⦃T : LightProfinite.{u}⦄ (π : T ⟶ W), (∀ t, π t ∈ K₂) →
      M.obj.map π.op x = M.obj.map π.op y) :
    x = y := by
  let K (b : Bool) : Set W := cond b K₁ K₂
  have hK (b : Bool) : CompactSpace (K b) := by
    cases b
    exacts [isCompact_iff_compactSpace.mp h₂.isCompact, isCompact_iff_compactSpace.mp h₁.isCompact]
  let ι (b : Bool) : LightProfinite.of (K b) ⟶ W :=
    ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  refine ext_of_jointly_surjective M ι (fun w ↦ ?_) fun b ↦ ?_
  · rcases hcov w with h | h
    · exact ⟨true, ⟨w, h⟩, rfl⟩
    · exact ⟨false, ⟨w, h⟩, rfl⟩
  · cases b
    · exact hx₂ _ fun t ↦ t.property
    · exact hx₁ _ fun t ↦ t.property

end LightCondMod

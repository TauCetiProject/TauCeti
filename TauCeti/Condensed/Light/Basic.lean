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

Evaluation of morphisms on sections preserves subtraction over any coefficient ring. Sections
are determined by their restrictions along any finite jointly surjective family of maps of light
profinite sets, since such a family generates a covering sieve of the coherent topology.
-/

public section

universe u

open CategoryTheory Limits Opposite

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

/-- Sections of a light condensed module are determined by their restrictions along a finite
jointly surjective family of maps of light profinite sets. -/
lemma ext_of_jointly_surjective {α : Type} [Finite α] {S : LightProfinite.{u}}
    {T : α → LightProfinite.{u}} (π : (a : α) → T a ⟶ S) (hπ : ∀ s, ∃ a t, π a t = s)
    {x y : M.obj.obj (op S)} (h : ∀ a, M.obj.map (π a).op x = M.obj.map (π a).op y) :
    x = y := by
  have hfam : EffectiveEpiFamily T π := by
    rw [← effectiveEpi_desc_iff_effectiveEpiFamily, LightProfinite.effectiveEpi_iff_surjective]
    intro s
    obtain ⟨a, t, rfl⟩ := hπ s
    exact ⟨Sigma.ι T a t, by rw [← ConcreteCategory.comp_apply, Sigma.ι_comp_desc]⟩
  have hS : Sieve.ofArrows T π ∈ coherentTopology LightProfinite S :=
    coherentTopology.mem_sieves_of_hasEffectiveEpiFamily _
      ⟨α, inferInstance, T, π, hfam, fun a ↦ Sieve.ofArrows_mk _ _ a⟩
  let e (z : M.obj.obj (op S)) : ModuleCat.of R R ⟶ M.obj.obj (op S) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ z)
  have he := M.property.hom_ext_ofArrows π hS (x := e x) (y := e y) fun a ↦ by
    ext
    simp [e, h a]
  simpa [e] using congrArg (fun g ↦ g.hom (1 : R)) he

end LightCondMod

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import TauCeti.CategoryTheory.Sites.VTopology

/-!
# Representable atlases for sheaves of sets

On a subcanonical site, a representable atlas is an epimorphism from a representable sheaf.
The property holds for representables and passes to epimorphic images. With sheafification,
a single section gives an atlas precisely when every section is locally a pullback of it.
For the v-topology, when v-covers admit pullbacks and are stable under base change, the
local condition can be tested using v-covers. This is the site-level step of
DiamondsAndVStacks D4.7, following [Scholze, *Étale cohomology of diamonds*, Definition 12.1].
-/

public section

namespace CategoryTheory.Sheaf

open Opposite

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [J.Subcanonical]

/-- A sheaf admits a representable atlas if it is an epimorphic image of a representable. -/
def HasRepresentableAtlas (Y : Sheaf J (Type v)) : Prop :=
  ∃ (X : C) (a : J.yoneda.obj X ⟶ Y), Epi a

/-- The identity gives a representable atlas. -/
theorem hasRepresentableAtlas_yoneda (X : C) :
    HasRepresentableAtlas (J.yoneda.obj X) :=
  ⟨X, 𝟙 _, inferInstance⟩

/-- Composing an atlas with an epimorphism gives an atlas of the target. -/
theorem HasRepresentableAtlas.of_epi {Y Z : Sheaf J (Type v)} (h : Y.HasRepresentableAtlas)
    (f : Y ⟶ Z) [Epi f] : Z.HasRepresentableAtlas := by
  obtain ⟨X, a, ha⟩ := h
  exact ⟨X, a ≫ f, inferInstance⟩

/-- A single section generates the sheaf locally if and only if it admits a representable atlas.
On each arrow of the covering sieve, the restricted section is a pullback of the generator. -/
theorem hasRepresentableAtlas_iff [HasSheafify J (Type v)] (Y : Sheaf J (Type v)) :
    Y.HasRepresentableAtlas ↔
      ∃ (X : C) (x : Y.obj.obj (op X)), ∀ (U : C) (y : Y.obj.obj (op U)),
        ∃ S : Sieve U, S ∈ J U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), S i →
          ∃ g : V ⟶ X, Y.obj.map g.op x = Y.obj.map i.op y := by
  constructor
  · rintro ⟨X, a, ha⟩
    have := (isLocallySurjective_iff_epi a).mpr ha
    refine ⟨X, J.yonedaEquiv a, fun U y ↦
      ⟨Presheaf.imageSieve a.hom y, Presheaf.imageSieve_mem J a.hom y, ?_⟩⟩
    rintro V i ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [← J.yonedaEquiv_symm_app_apply _ (op V) g, Equiv.symm_apply_apply]
    exact hg
  · rintro ⟨X, x, hx⟩
    refine ⟨X, J.yonedaEquiv.symm x, (isLocallySurjective_iff_epi _).mp ⟨?_⟩⟩
    intro U y
    obtain ⟨S, hS, h⟩ := hx U y
    refine J.superset_covering ?_ hS
    intro V i hi
    obtain ⟨g, hg⟩ := h i hi
    exact ⟨g, by simpa only [J.yonedaEquiv_symm_app_apply] using hg⟩

/-- On a subcanonical v-site, a sheaf is small in the sense of admitting a representable
atlas exactly when one section generates it locally on v-covers. -/
theorem hasRepresentableAtlas_iff_vCover (F : C ⥤ TopCat.{w}) [F.vTopology.Subcanonical]
    [HasSheafify F.vTopology (Type v)] [F.vPrecoverage.HasPullbacks]
    [F.vPrecoverage.IsStableUnderBaseChange] (Y : Sheaf F.vTopology (Type v)) :
    Y.HasRepresentableAtlas ↔
      ∃ (X : C) (x : Y.obj.obj (op X)), ∀ (U : C) (y : Y.obj.obj (op U)),
        ∃ S : Sieve U, S.arrows ∈ F.vPrecoverage U ∧ ∀ ⦃V : C⦄ (i : V ⟶ U), S i →
          ∃ g : V ⟶ X, Y.obj.map g.op x = Y.obj.map i.op y := by
  simp only [hasRepresentableAtlas_iff, F.mem_vTopology_iff]

end CategoryTheory.Sheaf

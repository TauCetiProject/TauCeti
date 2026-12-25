/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Restriction along a functor whose image generates under retracts

Let `P : C ⥤ D` be a functor such that every object of `D` is a retract of an object `P.obj X`.
A natural transformation between functors on `D` is then determined by its restriction along `P`.
If `P` is full, every natural transformation between the restrictions extends to `D`, so the
restriction functor `(D ⥤ E) ⥤ (C ⥤ E)` is then fully faithful. No condition on `E` is needed.

An essentially surjective functor satisfies the condition on objects, with isomorphisms in place of
retracts. Mathlib has two special cases: the quotient functor of a category by a relation
(`CategoryTheory.Quotient.full_whiskeringLeft_functor`), which is full and surjective on objects,
and the embedding `toKaroubi C : C ⥤ Karoubi C` into the idempotent completion
(`CategoryTheory.Idempotents.whiskeringLeftObjToKaroubiFullyFaithful`), which is full but not
essentially surjective in general.

## Main declarations

* `CategoryTheory.Functor.faithful_whiskeringLeft_obj_of_retractClosure_eq_top` and
  `CategoryTheory.Functor.full_whiskeringLeft_obj_of_retractClosure_eq_top`: the restriction functor
  is faithful, and it is full when `P` is full.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] {P : C ⥤ D}

variable (E : Type*) [Category* E]

/-- If every object of `D` is a retract of an object `P.obj X`, a natural transformation between
functors on `D` is determined by its restriction along `P`. -/
theorem faithful_whiskeringLeft_obj_of_retractClosure_eq_top
    (hP : P.essImage.retractClosure = ⊤) : ((whiskeringLeft C D E).obj P).Faithful where
  map_injective {F G τ τ'} h := by
    ext Y
    obtain ⟨X, ⟨r⟩⟩ := P.prop_retractClosure_essImage_iff.1 (hP.ge Y trivial)
    have e : τ.app (P.obj X) = τ'.app (P.obj X) := congr_app h X
    rw [← cancel_epi (F.map r.r), τ.naturality, τ'.naturality, e]

/-- If `P` is full and every object of `D` is a retract of an object `P.obj X`, every natural
transformation between restrictions along `P` is the restriction of a natural transformation. -/
theorem full_whiskeringLeft_obj_of_retractClosure_eq_top [P.Full]
    (hP : P.essImage.retractClosure = ⊤) : ((whiskeringLeft C D E).obj P).Full where
  map_surjective {F G} (σ : P ⋙ F ⟶ P ⋙ G) := by
    choose X hX using fun Y ↦ P.prop_retractClosure_essImage_iff.1 (hP.ge Y trivial)
    let r (Y : D) : Retract Y (P.obj (X Y)) := (hX Y).some
    -- By fullness, `σ` is natural for all morphisms of `D` between objects of the image of `P`.
    have hσ {A B : C} (f : P.obj A ⟶ P.obj B) : F.map f ≫ σ.app B = σ.app A ≫ G.map f := by
      obtain ⟨g, rfl⟩ := P.map_surjective f
      exact σ.naturality g
    refine ⟨{ app := fun Y ↦ F.map (r Y).i ≫ σ.app (X Y) ≫ G.map (r Y).r
              naturality := fun Y Z f ↦ ?_ }, ?_⟩
    · calc
        _ = F.map (r Y).i ≫ F.map ((r Y).r ≫ f ≫ (r Z).i) ≫ σ.app (X Z) ≫ G.map (r Z).r := by
          simp only [← F.map_comp_assoc, Retract.retract_assoc]
        _ = F.map (r Y).i ≫ σ.app (X Y) ≫ G.map ((r Y).r ≫ f ≫ (r Z).i) ≫ G.map (r Z).r := by
          rw [reassoc_of% hσ]
        _ = _ := by simp only [← G.map_comp, Category.assoc, Retract.retract, Category.comp_id]
    · ext A
      dsimp only [whiskeringLeft_obj_map, whiskerLeft_app]
      rw [← hσ, ← F.map_comp_assoc, (r (P.obj A)).retract, F.map_id, Category.id_comp]

end CategoryTheory.Functor

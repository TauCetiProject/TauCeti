/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Interchanging coordinate arrows under a pseudofunctor

A pseudofunctor on a product of bicategories compares the two orders of applying
one arrow from each factor. In diagrammatic `≫` order, it goes from the
second-coordinate-then-first-coordinate composite to the
first-coordinate-then-second-coordinate composite. The comparison uses both
compositors and the source unitors. No source or target strictness is required.

This is the general comparison underlying recovery of a Gray-monoid tensorator
from a cubical tensor pseudofunctor. Cubical normalization and monoidal object
coherence are additional properties; they are not assumed or inferred here.

## References

* C. Schommer-Pries, The classification of two-dimensional extended topological
  field theories, arXiv:1112.1000v2, Definition 2.26.
-/

public section

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {C : Type u₃} [Bicategory.{w₃, v₃} C]

/-- Exchange the second-coordinate arrow followed by the first-coordinate arrow
for the opposite order, retaining the two source unitor comparisons. -/
def coordinateInterchanger (F : Pseudofunctor (B × D) C)
    {a b : B} {c d : D} (f : a ⟶ b) (g : c ⟶ d) :
    F.map ((𝟙 a, g) : (a, c) ⟶ (a, d)) ≫ F.map ((f, 𝟙 d) : (a, d) ⟶ (b, d)) ≅
      F.map ((f, 𝟙 c) : (a, c) ⟶ (b, c)) ≫ F.map ((𝟙 b, g) : (b, c) ⟶ (b, d)) :=
  (F.mapComp ((𝟙 a, g) : (a, c) ⟶ (a, d)) ((f, 𝟙 d) : (a, d) ⟶ (b, d))).symm ≪≫
    F.map₂Iso (Iso.prod (λ_ f) (ρ_ g) ≪≫ (Iso.prod (ρ_ f) (λ_ g)).symm) ≪≫
      F.mapComp ((f, 𝟙 c) : (a, c) ⟶ (b, c)) ((𝟙 b, g) : (b, c) ⟶ (b, d))

/-- The full forward compositor and source-unitor word. -/
theorem coordinateInterchanger_hom (F : Pseudofunctor (B × D) C)
    {a b : B} {c d : D} (f : a ⟶ b) (g : c ⟶ d) :
    (F.coordinateInterchanger f g).hom =
      (F.mapComp ((𝟙 a, g) : (a, c) ⟶ (a, d)) ((f, 𝟙 d) : (a, d) ⟶ (b, d))).inv ≫
        F.map₂ (Iso.prod (λ_ f) (ρ_ g) ≪≫ (Iso.prod (ρ_ f) (λ_ g)).symm).hom ≫
          (F.mapComp ((f, 𝟙 c) : (a, c) ⟶ (b, c)) ((𝟙 b, g) : (b, c) ⟶ (b, d))).hom := by
  unfold coordinateInterchanger
  rfl

/-- The full inverse reverses both compositors and the entire source-unitor word. -/
theorem coordinateInterchanger_inv (F : Pseudofunctor (B × D) C)
    {a b : B} {c d : D} (f : a ⟶ b) (g : c ⟶ d) :
    (F.coordinateInterchanger f g).inv =
      (F.mapComp ((f, 𝟙 c) : (a, c) ⟶ (b, c)) ((𝟙 b, g) : (b, c) ⟶ (b, d))).inv ≫
        F.map₂ (Iso.prod (λ_ f) (ρ_ g) ≪≫ (Iso.prod (ρ_ f) (λ_ g)).symm).inv ≫
          (F.mapComp ((𝟙 a, g) : (a, c) ⟶ (a, d)) ((f, 𝟙 d) : (a, d) ⟶ (b, d))).hom := by
  unfold coordinateInterchanger
  simp only [Iso.trans_inv, Iso.symm_inv, PrelaxFunctor.map₂Iso_inv, Category.assoc]

/-- Naturality of coordinate interchange in the first factor's 2-cell. -/
@[reassoc]
theorem coordinateInterchanger_naturality_left (F : Pseudofunctor (B × D) C)
    {a b : B} {c d : D} {f f' : a ⟶ b} (η : f ⟶ f') (g : c ⟶ d) :
    (F.coordinateInterchanger f g).hom ≫
        F.map₂ (a := (a, c)) (b := (b, c)) (f := (f, 𝟙 c)) (g := (f', 𝟙 c))
          (η, 𝟙 (𝟙 c)) ▷ F.map ((𝟙 b, g) : (b, c) ⟶ (b, d)) =
      F.map ((𝟙 a, g) : (a, c) ⟶ (a, d)) ◁
          F.map₂ (a := (a, d)) (b := (b, d)) (f := (f, 𝟙 d)) (g := (f', 𝟙 d))
            (η, 𝟙 (𝟙 d)) ≫ (F.coordinateInterchanger f' g).hom := by
  simp only [coordinateInterchanger_hom]
  apply (cancel_epi (F.mapComp ((𝟙 a, g) : (a, c) ⟶ (a, d))
    ((f, 𝟙 d) : (a, d) ⟶ (b, d))).hom).1
  apply (cancel_mono (F.mapComp ((f', 𝟙 c) : (a, c) ⟶ (b, c))
    ((𝟙 b, g) : (b, c) ⟶ (b, d))).inv).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]
  rw [← F.map₂_whisker_right, ← F.map₂_whisker_left_assoc,
    ← F.map₂_comp, ← F.map₂_comp]
  congr 1
  apply Prod.ext
  · -- Product whiskerings and the hom projections of Iso.prod reduce componentwise.
    -- Fix the first factor's hom-category before applying its unitor naturality laws.
    change ((λ_ f).hom ≫ (ρ_ f).inv) ≫ η ▷ 𝟙 b =
      𝟙 a ◁ η ≫ (λ_ f').hom ≫ (ρ_ f').inv
    simp only [Category.assoc]
    rw [← rightUnitor_inv_naturality, leftUnitor_naturality_assoc]
  · simp

/-- Naturality of coordinate interchange in the second factor's 2-cell. -/
@[reassoc]
theorem coordinateInterchanger_naturality_right (F : Pseudofunctor (B × D) C)
    {a b : B} {c d : D} (f : a ⟶ b) {g g' : c ⟶ d} (η : g ⟶ g') :
    (F.coordinateInterchanger f g).hom ≫
        F.map ((f, 𝟙 c) : (a, c) ⟶ (b, c)) ◁
          F.map₂ (a := (b, c)) (b := (b, d)) (f := (𝟙 b, g)) (g := (𝟙 b, g'))
            (𝟙 (𝟙 b), η) =
      F.map₂ (a := (a, c)) (b := (a, d)) (f := (𝟙 a, g)) (g := (𝟙 a, g'))
          (𝟙 (𝟙 a), η) ▷ F.map ((f, 𝟙 d) : (a, d) ⟶ (b, d)) ≫
        (F.coordinateInterchanger f g').hom := by
  simp only [coordinateInterchanger_hom]
  apply (cancel_epi (F.mapComp ((𝟙 a, g) : (a, c) ⟶ (a, d))
    ((f, 𝟙 d) : (a, d) ⟶ (b, d))).hom).1
  apply (cancel_mono (F.mapComp ((f, 𝟙 c) : (a, c) ⟶ (b, c))
    ((𝟙 b, g') : (b, c) ⟶ (b, d))).inv).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]
  rw [← F.map₂_whisker_left, ← F.map₂_whisker_right_assoc,
    ← F.map₂_comp, ← F.map₂_comp]
  congr 1
  apply Prod.ext
  · simp
  · -- Product whiskerings and the hom projections of Iso.prod reduce componentwise.
    -- Fix the second factor's hom-category before applying its unitor naturality laws.
    change ((ρ_ g).hom ≫ (λ_ g).inv) ≫ 𝟙 c ◁ η =
      η ▷ 𝟙 d ≫ (ρ_ g').hom ≫ (λ_ g').inv
    simp only [Category.assoc]
    rw [← leftUnitor_inv_naturality, rightUnitor_naturality_assoc]

/-- Postcomposition preserves the entire coordinate interchanger after the two
outer compositor comparisons of the second pseudofunctor. -/
theorem comp_coordinateInterchanger {E : Type u₄} [Bicategory.{w₄, v₄} E]
    (F : Pseudofunctor (B × D) C) (H : Pseudofunctor C E)
    {a b : B} {c d : D} (f : a ⟶ b) (g : c ⟶ d) :
    (F.comp H).coordinateInterchanger f g =
      (H.mapComp (F.map ((𝟙 a, g) : (a, c) ⟶ (a, d)))
        (F.map ((f, 𝟙 d) : (a, d) ⟶ (b, d)))).symm ≪≫
        H.map₂Iso (F.coordinateInterchanger f g) ≪≫
          H.mapComp (F.map ((f, 𝟙 c) : (a, c) ⟶ (b, c)))
            (F.map ((𝟙 b, g) : (b, c) ⟶ (b, d))) := by
  let l := F.mapComp ((𝟙 a, g) : (a, c) ⟶ (a, d)) ((f, 𝟙 d) : (a, d) ⟶ (b, d))
  let r := F.mapComp ((f, 𝟙 c) : (a, c) ⟶ (b, c)) ((𝟙 b, g) : (b, c) ⟶ (b, d))
  let k := F.map₂Iso (a := (a, c)) (b := (b, d))
    (f := (𝟙 a ≫ f, g ≫ 𝟙 d)) (g := (f ≫ 𝟙 b, 𝟙 c ≫ g))
    (Iso.prod (λ_ f) (ρ_ g) ≪≫ (Iso.prod (ρ_ f) (λ_ g)).symm)
  let hl := H.mapComp (F.map ((𝟙 a, g) : (a, c) ⟶ (a, d)))
    (F.map ((f, 𝟙 d) : (a, d) ⟶ (b, d)))
  let hr := H.mapComp (F.map ((f, 𝟙 c) : (a, c) ⟶ (b, c)))
    (F.map ((𝟙 b, g) : (b, c) ⟶ (b, d)))
  apply Iso.ext
  -- The five typed comparisons fix the endpoints of native comp.mapComp and comp.map₂.
  -- Their projections and Iso.trans/symm reduce to this hom word, enabling map₂_comp
  -- without unfolding either arbitrary pseudofunctor F or H.
  change (hl.inv ≫ H.map₂ l.inv) ≫ H.map₂ k.hom ≫ H.map₂ r.hom ≫ hr.hom =
    hl.inv ≫ H.map₂ (l.inv ≫ k.hom ≫ r.hom) ≫ hr.hom
  simp only [PrelaxFunctor.map₂_comp, Category.assoc]

end CategoryTheory.Pseudofunctor

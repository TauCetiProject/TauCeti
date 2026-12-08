/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Products.Associator
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Reassociation of cartesian products of bicategories

Rebracketing a triple cartesian product gives strict 2-functors in both
directions, even when the three bicategories are weak. On each hom-category
we reuse the ordinary category product associator and its inverse.

These functors supply the change of domain between the two iterations of a
binary tensor pseudofunctor. Strictness here concerns preservation by the
rebracketing functors; the associators of the three factors remain present.
Their inverse and component equations compare whole strict 2-functors, so
consumers can rebracket composite domains without unfolding either constructor.
-/

public section

namespace CategoryTheory.Bicategory.Prod

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable (B : Type u₁) [Bicategory.{w₁, v₁} B]
  (C : Type u₂) [Bicategory.{w₂, v₂} C]
  (D : Type u₃) [Bicategory.{w₃, v₃} D]

/-- Reassociate a triple product of bicategories to the right, preserving
identity, composition and coherence by a strict 2-functor. -/
@[expose]
def associator : StrictPseudofunctor ((B × C) × D) (B × (C × D)) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D)
        (fun a b => CategoryTheory.prod.associator
          (a.1.1 ⟶ b.1.1) (a.1.2 ⟶ b.1.2) (a.2 ⟶ b.2))
      map₂_whisker_left := by
        intro a b c f g g' η
        -- Reduce mkOfHomFunctors and prod.associator to the three product cell maps.
        -- mk' contributes only identity boundary transports; whiskering stays componentwise.
        change (f.1.1 ◁ η.1.1, (f.1.2 ◁ η.1.2, f.2 ◁ η.2)) =
          (𝟙 (f.1.1 ≫ g.1.1) ≫ f.1.1 ◁ η.1.1 ≫ 𝟙 (f.1.1 ≫ g'.1.1),
            (𝟙 (f.1.2 ≫ g.1.2) ≫ f.1.2 ◁ η.1.2 ≫ 𝟙 (f.1.2 ≫ g'.1.2),
              𝟙 (f.2 ≫ g.2) ≫ f.2 ◁ η.2 ≫ 𝟙 (f.2 ≫ g'.2)))
        simp
      map₂_whisker_right := by
        intro a b c f f' η g
        -- The same local hom-functor reduction turns product right whiskering into this tuple.
        change (η.1.1 ▷ g.1.1, (η.1.2 ▷ g.1.2, η.2 ▷ g.2)) =
          (𝟙 (f.1.1 ≫ g.1.1) ≫ η.1.1 ▷ g.1.1 ≫ 𝟙 (f'.1.1 ≫ g.1.1),
            (𝟙 (f.1.2 ≫ g.1.2) ≫ η.1.2 ▷ g.1.2 ≫ 𝟙 (f'.1.2 ≫ g.1.2),
              𝟙 (f.2 ≫ g.2) ≫ η.2 ▷ g.2 ≫ 𝟙 (f'.2 ≫ g.2)))
        simp
      map₂_left_unitor := by
        intro a b f
        -- Unfold the product's left unitor and the hom-functor's tuple reassociation.
        -- The three weak factor unitors remain; only mk' supplies identity comparisons.
        change ((λ_ f.1.1).hom, ((λ_ f.1.2).hom, (λ_ f.2).hom)) =
          (𝟙 (𝟙 a.1.1 ≫ f.1.1) ≫ (λ_ f.1.1).hom,
            (𝟙 (𝟙 a.1.2 ≫ f.1.2) ≫ (λ_ f.1.2).hom,
              𝟙 (𝟙 a.2 ≫ f.2) ≫ (λ_ f.2).hom))
        simp
      map₂_right_unitor := by
        intro a b f
        -- Product right unitors and prod.associator compute componentwise, without strict factors.
        change ((ρ_ f.1.1).hom, ((ρ_ f.1.2).hom, (ρ_ f.2).hom)) =
          (𝟙 (f.1.1 ≫ 𝟙 b.1.1) ≫ (ρ_ f.1.1).hom,
            (𝟙 (f.1.2 ≫ 𝟙 b.1.2) ≫ (ρ_ f.1.2).hom,
              𝟙 (f.2 ≫ 𝟙 b.2) ≫ (ρ_ f.2).hom))
        simp
      map₂_associator := by
        intro a b c d f g h
        -- Product associators are triples of factor associators. Rebracket that triple
        -- through mkOfHomFunctors; the comparison transports from mk' are identities.
        change ((α_ f.1.1 g.1.1 h.1.1).hom,
          ((α_ f.1.2 g.1.2 h.1.2).hom, (α_ f.2 g.2 h.2).hom)) =
          (𝟙 ((f.1.1 ≫ g.1.1) ≫ h.1.1) ≫ (α_ f.1.1 g.1.1 h.1.1).hom ≫
            𝟙 (f.1.1 ≫ g.1.1 ≫ h.1.1),
            (𝟙 ((f.1.2 ≫ g.1.2) ≫ h.1.2) ≫ (α_ f.1.2 g.1.2 h.1.2).hom ≫
              𝟙 (f.1.2 ≫ g.1.2 ≫ h.1.2),
              𝟙 ((f.2 ≫ g.2) ≫ h.2) ≫ (α_ f.2 g.2 h.2).hom ≫ 𝟙 (f.2 ≫ g.2 ≫ h.2)))
        simp }

/-- Reassociate a triple product of bicategories to the left, preserving
identity, composition and coherence by a strict 2-functor. -/
@[expose]
def inverseAssociator : StrictPseudofunctor (B × (C × D)) ((B × C) × D) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D).symm
        (fun a b => CategoryTheory.prod.inverseAssociator
          (a.1 ⟶ b.1) (a.2.1 ⟶ b.2.1) (a.2.2 ⟶ b.2.2))
      map₂_whisker_left := by
        intro a b c f g g' η
        -- Reduce mkOfHomFunctors and prod.inverseAssociator to the product cell maps.
        -- This preserves factor whiskering and removes only mk' identity transports.
        change ((f.1 ◁ η.1, f.2.1 ◁ η.2.1), f.2.2 ◁ η.2.2) =
          ((𝟙 (f.1 ≫ g.1) ≫ f.1 ◁ η.1 ≫ 𝟙 (f.1 ≫ g'.1),
            𝟙 (f.2.1 ≫ g.2.1) ≫ f.2.1 ◁ η.2.1 ≫ 𝟙 (f.2.1 ≫ g'.2.1)),
            𝟙 (f.2.2 ≫ g.2.2) ≫ f.2.2 ◁ η.2.2 ≫ 𝟙 (f.2.2 ≫ g'.2.2))
        simp
      map₂_whisker_right := by
        intro a b c f f' η g
        -- The inverse local hom-functor rebrackets the three component right whiskerings.
        change ((η.1 ▷ g.1, η.2.1 ▷ g.2.1), η.2.2 ▷ g.2.2) =
          ((𝟙 (f.1 ≫ g.1) ≫ η.1 ▷ g.1 ≫ 𝟙 (f'.1 ≫ g.1),
            𝟙 (f.2.1 ≫ g.2.1) ≫ η.2.1 ▷ g.2.1 ≫ 𝟙 (f'.2.1 ≫ g.2.1)),
            𝟙 (f.2.2 ≫ g.2.2) ≫ η.2.2 ▷ g.2.2 ≫ 𝟙 (f'.2.2 ≫ g.2.2))
        simp
      map₂_left_unitor := by
        intro a b f
        -- Rebracket the product left unitor through prod.inverseAssociator.
        -- Its three weak factor unitors are unchanged, with mk' identity comparisons.
        change (((λ_ f.1).hom, (λ_ f.2.1).hom), (λ_ f.2.2).hom) =
          ((𝟙 (𝟙 a.1 ≫ f.1) ≫ (λ_ f.1).hom,
            𝟙 (𝟙 a.2.1 ≫ f.2.1) ≫ (λ_ f.2.1).hom),
            𝟙 (𝟙 a.2.2 ≫ f.2.2) ≫ (λ_ f.2.2).hom)
        simp
      map₂_right_unitor := by
        intro a b f
        -- Product right unitors give this triple; the inverse hom-functor changes its brackets.
        change (((ρ_ f.1).hom, (ρ_ f.2.1).hom), (ρ_ f.2.2).hom) =
          ((𝟙 (f.1 ≫ 𝟙 b.1) ≫ (ρ_ f.1).hom,
            𝟙 (f.2.1 ≫ 𝟙 b.2.1) ≫ (ρ_ f.2.1).hom),
            𝟙 (f.2.2 ≫ 𝟙 b.2.2) ≫ (ρ_ f.2.2).hom)
        simp
      map₂_associator := by
        intro a b c d f g h
        -- Reduce the product associator and prod.inverseAssociator together.
        -- Factor associators remain explicit; mk' contributes identity comparisons.
        change (((α_ f.1 g.1 h.1).hom, (α_ f.2.1 g.2.1 h.2.1).hom),
          (α_ f.2.2 g.2.2 h.2.2).hom) =
          ((𝟙 ((f.1 ≫ g.1) ≫ h.1) ≫ (α_ f.1 g.1 h.1).hom ≫ 𝟙 (f.1 ≫ g.1 ≫ h.1),
            𝟙 ((f.2.1 ≫ g.2.1) ≫ h.2.1) ≫ (α_ f.2.1 g.2.1 h.2.1).hom ≫
              𝟙 (f.2.1 ≫ g.2.1 ≫ h.2.1)),
            𝟙 ((f.2.2 ≫ g.2.2) ≫ h.2.2) ≫ (α_ f.2.2 g.2.2 h.2.2).hom ≫
              𝟙 (f.2.2 ≫ g.2.2 ≫ h.2.2))
        simp }

/-- Right rebracketing acts on objects by the usual cartesian product associator. -/
@[simp]
theorem associator_obj (a : (B × C) × D) :
    (associator B C D).obj a = (a.1.1, (a.1.2, a.2)) := by
  unfold associator
  rfl

/-- Right rebracketing reassociates the three component 1-morphisms. -/
@[simp]
theorem associator_map {a b : (B × C) × D} (f : a ⟶ b) :
    (associator B C D).map f = (f.1.1, (f.1.2, f.2)) := by
  unfold associator
  rfl

/-- Right rebracketing reassociates the three component 2-morphisms. -/
@[simp]
theorem associator_map₂ {a b : (B × C) × D} {f g : a ⟶ b} (η : f ⟶ g) :
    (associator B C D).map₂ η = (η.1.1, (η.1.2, η.2)) := by
  unfold associator
  rfl

/-- Left rebracketing acts on objects by the inverse cartesian product associator. -/
@[simp]
theorem inverseAssociator_obj (a : B × (C × D)) :
    (inverseAssociator B C D).obj a = ((a.1, a.2.1), a.2.2) := by
  unfold inverseAssociator
  rfl

/-- Left rebracketing reassociates the three component 1-morphisms. -/
@[simp]
theorem inverseAssociator_map {a b : B × (C × D)} (f : a ⟶ b) :
    (inverseAssociator B C D).map f = ((f.1, f.2.1), f.2.2) := by
  unfold inverseAssociator
  rfl

/-- Left rebracketing reassociates the three component 2-morphisms. -/
@[simp]
theorem inverseAssociator_map₂ {a b : B × (C × D)} {f g : a ⟶ b} (η : f ⟶ g) :
    (inverseAssociator B C D).map₂ η = ((η.1, η.2.1), η.2.2) := by
  unfold inverseAssociator
  rfl

/-- Right and then left rebracketing is the identity, including comparison data. -/
@[simp]
theorem associator_comp_inverseAssociator :
    (associator B C D).comp (inverseAssociator B C D) =
      StrictPseudofunctor.id ((B × C) × D) := by
  apply StrictPseudofunctor.hext
  · intro a
    simp only [StrictPseudofunctor.comp_obj, associator_obj, inverseAssociator_obj,
      StrictPseudofunctor.id_obj]
  · intro a b f
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map, associator_map,
      StrictPseudofunctor.id_map]
    -- The remaining map has semireducible product endpoints; use its public equation.
    erw [inverseAssociator_map] <;> rfl
  · intro a b f g η
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map₂, associator_map₂,
      StrictPseudofunctor.id_map₂]
    erw [inverseAssociator_map₂] <;> rfl

/-- Left and then right rebracketing is the identity, including comparison data. -/
@[simp]
theorem inverseAssociator_comp_associator :
    (inverseAssociator B C D).comp (associator B C D) =
      StrictPseudofunctor.id (B × (C × D)) := by
  apply StrictPseudofunctor.hext
  · intro a
    simp only [StrictPseudofunctor.comp_obj, inverseAssociator_obj, associator_obj,
      StrictPseudofunctor.id_obj]
  · intro a b f
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map, inverseAssociator_map,
      StrictPseudofunctor.id_map]
    erw [associator_map] <;> rfl
  · intro a b f g η
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map₂, inverseAssociator_map₂,
      StrictPseudofunctor.id_map₂]
    erw [associator_map₂] <;> rfl

/-- The first component of rebracketing is the composite first projection. -/
@[simp]
theorem associator_comp_fst :
    (associator B C D).comp (fst B (C × D)) =
      (fst (B × C) D).comp (fst B C) := by
  apply StrictPseudofunctor.hext
  · intro a
    simp only [StrictPseudofunctor.comp_obj, associator_obj, fst_obj]
  · intro a b f
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map, associator_map, fst_map]
    erw [fst_map]
  · intro a b f g η
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map₂, associator_map₂, fst_map₂]
    erw [fst_map₂]

/-- The middle component of rebracketing is the corresponding source projection. -/
@[simp]
theorem associator_comp_snd_comp_fst :
    ((associator B C D).comp (snd B (C × D))).comp (fst C D) =
      (fst (B × C) D).comp (snd B C) := by
  apply StrictPseudofunctor.hext
  · intro a
    simp only [StrictPseudofunctor.comp_obj, associator_obj, snd_obj, fst_obj]
  · intro a b f
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map, associator_map, snd_map]
    erw [fst_map, snd_map, fst_map] <;> rfl
  · intro a b f g η
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map₂, associator_map₂, snd_map₂]
    erw [fst_map₂, snd_map₂, fst_map₂] <;> rfl

/-- The last component of rebracketing is the source's last projection. -/
@[simp]
theorem associator_comp_snd_comp_snd :
    ((associator B C D).comp (snd B (C × D))).comp (snd C D) = snd (B × C) D := by
  apply StrictPseudofunctor.hext
  · intro a
    simp only [StrictPseudofunctor.comp_obj, associator_obj, snd_obj]
  · intro a b f
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map, associator_map, snd_map]
    erw [snd_map, snd_map] <;> rfl
  · intro a b f g η
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map₂, associator_map₂, snd_map₂]
    erw [snd_map₂, snd_map₂] <;> rfl

/-- The first component of left rebracketing is the source's first projection. -/
@[simp]
theorem inverseAssociator_comp_fst_comp_fst :
    ((inverseAssociator B C D).comp (fst (B × C) D)).comp (fst B C) =
      fst B (C × D) := by
  apply StrictPseudofunctor.hext
  · intro a
    simp only [StrictPseudofunctor.comp_obj, inverseAssociator_obj, fst_obj]
  · intro a b f
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map, inverseAssociator_map, fst_map]
    erw [fst_map, fst_map] <;> rfl
  · intro a b f g η
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map₂, inverseAssociator_map₂, fst_map₂]
    erw [fst_map₂, fst_map₂] <;> rfl

/-- The middle component of left rebracketing is the corresponding source projection. -/
@[simp]
theorem inverseAssociator_comp_fst_comp_snd :
    ((inverseAssociator B C D).comp (fst (B × C) D)).comp (snd B C) =
      (snd B (C × D)).comp (fst C D) := by
  apply StrictPseudofunctor.hext
  · intro a
    simp only [StrictPseudofunctor.comp_obj, inverseAssociator_obj, fst_obj, snd_obj]
  · intro a b f
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map, inverseAssociator_map, fst_map]
    erw [snd_map, fst_map, snd_map] <;> rfl
  · intro a b f g η
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map₂, inverseAssociator_map₂, fst_map₂]
    erw [snd_map₂, fst_map₂, snd_map₂] <;> rfl

/-- The last component of left rebracketing is the source's composite last projection. -/
@[simp]
theorem inverseAssociator_comp_snd :
    (inverseAssociator B C D).comp (snd (B × C) D) =
      (snd B (C × D)).comp (snd C D) := by
  apply StrictPseudofunctor.hext
  · intro a
    simp only [StrictPseudofunctor.comp_obj, inverseAssociator_obj, snd_obj]
  · intro a b f
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map, inverseAssociator_map, snd_map]
    erw [snd_map]
  · intro a b f g η
    apply heq_of_eq
    simp only [StrictPseudofunctor.comp_map₂, inverseAssociator_map₂, snd_map₂]
    erw [snd_map₂]

end CategoryTheory.Bicategory.Prod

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
def associator : StrictPseudofunctor ((B × C) × D) (B × (C × D)) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D)
        (fun a b => CategoryTheory.prod.associator
          (a.1.1 ⟶ b.1.1) (a.1.2 ⟶ b.1.2) (a.2 ⟶ b.2))
      -- The common closer reduces the explicit hom functor and removes identity composites.
      map₂_whisker_left := by
        intro a b c f g g' η
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
        change (f.1.1 ◁ η.1.1, (f.1.2 ◁ η.1.2, f.2 ◁ η.2)) =
          (𝟙 (f.1.1 ≫ g.1.1) ≫ f.1.1 ◁ η.1.1 ≫ 𝟙 (f.1.1 ≫ g'.1.1),
            (𝟙 (f.1.2 ≫ g.1.2) ≫ f.1.2 ◁ η.1.2 ≫ 𝟙 (f.1.2 ≫ g'.1.2),
              𝟙 (f.2 ≫ g.2) ≫ f.2 ◁ η.2 ≫ 𝟙 (f.2 ≫ g'.2)))
        simp
      map₂_whisker_right := by
        intro a b c f f' η g
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
        change (η.1.1 ▷ g.1.1, (η.1.2 ▷ g.1.2, η.2 ▷ g.2)) =
          (𝟙 (f.1.1 ≫ g.1.1) ≫ η.1.1 ▷ g.1.1 ≫ 𝟙 (f'.1.1 ≫ g.1.1),
            (𝟙 (f.1.2 ≫ g.1.2) ≫ η.1.2 ▷ g.1.2 ≫ 𝟙 (f'.1.2 ≫ g.1.2),
              𝟙 (f.2 ≫ g.2) ≫ η.2 ▷ g.2 ≫ 𝟙 (f'.2 ≫ g.2)))
        simp
      map₂_left_unitor := by
        intro a b f
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
        change ((λ_ f.1.1).hom, ((λ_ f.1.2).hom, (λ_ f.2).hom)) =
          (𝟙 (𝟙 a.1.1 ≫ f.1.1) ≫ (λ_ f.1.1).hom,
            (𝟙 (𝟙 a.1.2 ≫ f.1.2) ≫ (λ_ f.1.2).hom,
              𝟙 (𝟙 a.2 ≫ f.2) ≫ (λ_ f.2).hom))
        simp
      map₂_right_unitor := by
        intro a b f
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
        change ((ρ_ f.1.1).hom, ((ρ_ f.1.2).hom, (ρ_ f.2).hom)) =
          (𝟙 (f.1.1 ≫ 𝟙 b.1.1) ≫ (ρ_ f.1.1).hom,
            (𝟙 (f.1.2 ≫ 𝟙 b.1.2) ≫ (ρ_ f.1.2).hom,
              𝟙 (f.2 ≫ 𝟙 b.2) ≫ (ρ_ f.2).hom))
        simp
      map₂_associator := by
        intro a b c d f g h
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
        change ((α_ f.1.1 g.1.1 h.1.1).hom,
          ((α_ f.1.2 g.1.2 h.1.2).hom, (α_ f.2 g.2 h.2).hom)) =
          (𝟙 ((f.1.1 ≫ g.1.1) ≫ h.1.1) ≫ (α_ f.1.1 g.1.1 h.1.1).hom ≫
              𝟙 (f.1.1 ≫ g.1.1 ≫ h.1.1),
            (𝟙 ((f.1.2 ≫ g.1.2) ≫ h.1.2) ≫ (α_ f.1.2 g.1.2 h.1.2).hom ≫
                𝟙 (f.1.2 ≫ g.1.2 ≫ h.1.2),
              𝟙 ((f.2 ≫ g.2) ≫ h.2) ≫ (α_ f.2 g.2 h.2).hom ≫
                𝟙 (f.2 ≫ g.2 ≫ h.2)))
        simp }

/-- Reassociate a triple product of bicategories to the left, preserving
identity, composition and coherence by a strict 2-functor. -/
def inverseAssociator : StrictPseudofunctor (B × (C × D)) ((B × C) × D) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D).symm
        (fun a b => CategoryTheory.prod.inverseAssociator
          (a.1 ⟶ b.1) (a.2.1 ⟶ b.2.1) (a.2.2 ⟶ b.2.2))
      -- The common closer reduces the explicit hom functor and removes identity composites.
      map₂_whisker_left := by
        intro a b c f g g' η
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
        change ((f.1 ◁ η.1, f.2.1 ◁ η.2.1), f.2.2 ◁ η.2.2) =
          ((𝟙 (f.1 ≫ g.1) ≫ f.1 ◁ η.1 ≫ 𝟙 (f.1 ≫ g'.1),
              𝟙 (f.2.1 ≫ g.2.1) ≫ f.2.1 ◁ η.2.1 ≫ 𝟙 (f.2.1 ≫ g'.2.1)),
            𝟙 (f.2.2 ≫ g.2.2) ≫ f.2.2 ◁ η.2.2 ≫ 𝟙 (f.2.2 ≫ g'.2.2))
        simp
      map₂_whisker_right := by
        intro a b c f f' η g
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
        change ((η.1 ▷ g.1, η.2.1 ▷ g.2.1), η.2.2 ▷ g.2.2) =
          ((𝟙 (f.1 ≫ g.1) ≫ η.1 ▷ g.1 ≫ 𝟙 (f'.1 ≫ g.1),
              𝟙 (f.2.1 ≫ g.2.1) ≫ η.2.1 ▷ g.2.1 ≫ 𝟙 (f'.2.1 ≫ g.2.1)),
            𝟙 (f.2.2 ≫ g.2.2) ≫ η.2.2 ▷ g.2.2 ≫ 𝟙 (f'.2.2 ≫ g.2.2))
        simp
      map₂_left_unitor := by
        intro a b f
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
        change (((λ_ f.1).hom, (λ_ f.2.1).hom), (λ_ f.2.2).hom) =
          ((𝟙 (𝟙 a.1 ≫ f.1) ≫ (λ_ f.1).hom,
              𝟙 (𝟙 a.2.1 ≫ f.2.1) ≫ (λ_ f.2.1).hom),
            𝟙 (𝟙 a.2.2 ≫ f.2.2) ≫ (λ_ f.2.2).hom)
        simp
      map₂_right_unitor := by
        intro a b f
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
        change (((ρ_ f.1).hom, (ρ_ f.2.1).hom), (ρ_ f.2.2).hom) =
          ((𝟙 (f.1 ≫ 𝟙 b.1) ≫ (ρ_ f.1).hom,
              𝟙 (f.2.1 ≫ 𝟙 b.2.1) ≫ (ρ_ f.2.1).hom),
            𝟙 (f.2.2 ≫ 𝟙 b.2.2) ≫ (ρ_ f.2.2).hom)
        simp
      map₂_associator := by
        intro a b c d f g h
        -- simp leaves eqToHom in a different product hom-category instance. This change
        -- reduces mkOfHomFunctors, Functor.toPrefunctor and the ordinary product functor
        -- to native component maps; the strict map_comp/map_id proofs become identity maps.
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

/-- The arrow characterisation of right rebracketing, with opaque dependent endpoints. -/
theorem associator_map_heq {a b : (B × C) × D} (f : a ⟶ b) :
    HEq ((associator B C D).map f) (f.1.1, (f.1.2, f.2)) := by
  unfold associator
  rfl

/-- The 2-cell characterisation of right rebracketing, in its native dependent family. -/
theorem associator_map₂_heq {a b : (B × C) × D} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq ((associator B C D).map₂ η) (η.1.1, (η.1.2, η.2)) := by
  unfold associator
  rfl

/-- Left rebracketing acts on objects by the inverse cartesian product associator. -/
@[simp]
theorem inverseAssociator_obj (a : B × (C × D)) :
    (inverseAssociator B C D).obj a = ((a.1, a.2.1), a.2.2) := by
  unfold inverseAssociator
  rfl

/-- The arrow characterisation of left rebracketing, with opaque dependent endpoints. -/
theorem inverseAssociator_map_heq {a b : B × (C × D)} (f : a ⟶ b) :
    HEq ((inverseAssociator B C D).map f) ((f.1, f.2.1), f.2.2) := by
  unfold inverseAssociator
  rfl

/-- The 2-cell characterisation of left rebracketing, in its native dependent family. -/
theorem inverseAssociator_map₂_heq {a b : B × (C × D)} {f g : a ⟶ b} (η : f ⟶ g) :
    HEq ((inverseAssociator B C D).map₂ η) ((η.1, η.2.1), η.2.2) := by
  unfold inverseAssociator
  rfl

-- Eight whole-functor comparisons share the same component reduction. Their object, arrow
-- and 2-cell components reduce mkOfHomFunctors, the ordinary category product associator
-- and its inverse, and the strict fst/snd constructors. The remaining heterogeneous goals
-- close by reflexivity of these explicit component maps. This local closer records that
-- definitional dependence once, without a duplicate extensionality lemma or hidden wrapper.
local macro "reassoc_whole" : tactic =>
  `(tactic| (apply StrictPseudofunctor.hext <;> intros <;>
    (dsimp [associator, inverseAssociator, StrictPseudofunctor.comp,
      StrictPseudofunctor.id, fst, snd, PrelaxFunctor.mkOfHomFunctors,
      PrelaxFunctorStruct.mkOfHomPrefunctors, StrictPseudofunctor.mk', Functor.toPrefunctor,
      CategoryTheory.prod.associator, CategoryTheory.prod.inverseAssociator]
     rfl)))

/-- Right and then left rebracketing is the identity, including comparison data. -/
@[simp]
theorem associator_comp_inverseAssociator :
    (associator B C D).comp (inverseAssociator B C D) =
      StrictPseudofunctor.id ((B × C) × D) := by
  reassoc_whole

/-- Left and then right rebracketing is the identity, including comparison data. -/
@[simp]
theorem inverseAssociator_comp_associator :
    (inverseAssociator B C D).comp (associator B C D) =
      StrictPseudofunctor.id (B × (C × D)) := by
  reassoc_whole

/-- The first component of rebracketing is the composite first projection. -/
@[simp]
theorem associator_comp_fst :
    (associator B C D).comp (fst B (C × D)) =
      (fst (B × C) D).comp (fst B C) := by
  reassoc_whole

/-- The middle component of rebracketing is the corresponding source projection. -/
@[simp]
theorem associator_comp_snd_comp_fst :
    ((associator B C D).comp (snd B (C × D))).comp (fst C D) =
      (fst (B × C) D).comp (snd B C) := by
  reassoc_whole

/-- The last component of rebracketing is the source's last projection. -/
@[simp]
theorem associator_comp_snd_comp_snd :
    ((associator B C D).comp (snd B (C × D))).comp (snd C D) = snd (B × C) D := by
  reassoc_whole

/-- The first component of left rebracketing is the source's first projection. -/
@[simp]
theorem inverseAssociator_comp_fst_comp_fst :
    ((inverseAssociator B C D).comp (fst (B × C) D)).comp (fst B C) =
      fst B (C × D) := by
  reassoc_whole

/-- The middle component of left rebracketing is the corresponding source projection. -/
@[simp]
theorem inverseAssociator_comp_fst_comp_snd :
    ((inverseAssociator B C D).comp (fst (B × C) D)).comp (snd B C) =
      (snd B (C × D)).comp (fst C D) := by
  reassoc_whole

/-- The last component of left rebracketing is the source's composite last projection. -/
@[simp]
theorem inverseAssociator_comp_snd :
    (inverseAssociator B C D).comp (snd (B × C) D) =
      (snd B (C × D)).comp (snd C D) := by
  reassoc_whole

end CategoryTheory.Bicategory.Prod

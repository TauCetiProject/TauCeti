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

private theorem reassoc_whisker_left_components {a b c : (B × C) × D}
    (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    (f.1.1 ◁ η.1.1, (f.1.2 ◁ η.1.2, f.2 ◁ η.2)) =
      (𝟙 (f.1.1 ≫ g.1.1) ≫ f.1.1 ◁ η.1.1 ≫ 𝟙 (f.1.1 ≫ g'.1.1),
        (𝟙 (f.1.2 ≫ g.1.2) ≫ f.1.2 ◁ η.1.2 ≫ 𝟙 (f.1.2 ≫ g'.1.2),
          𝟙 (f.2 ≫ g.2) ≫ f.2 ◁ η.2 ≫ 𝟙 (f.2 ≫ g'.2))) := by simp

private theorem reassoc_whisker_right_components {a b c : (B × C) × D}
    {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (η.1.1 ▷ g.1.1, (η.1.2 ▷ g.1.2, η.2 ▷ g.2)) =
      (𝟙 (f.1.1 ≫ g.1.1) ≫ η.1.1 ▷ g.1.1 ≫ 𝟙 (f'.1.1 ≫ g.1.1),
        (𝟙 (f.1.2 ≫ g.1.2) ≫ η.1.2 ▷ g.1.2 ≫ 𝟙 (f'.1.2 ≫ g.1.2),
          𝟙 (f.2 ≫ g.2) ≫ η.2 ▷ g.2 ≫ 𝟙 (f'.2 ≫ g.2))) := by simp

private theorem reassoc_left_unitor_components {a b : (B × C) × D} (f : a ⟶ b) :
    ((λ_ f.1.1).hom, ((λ_ f.1.2).hom, (λ_ f.2).hom)) =
      (𝟙 (𝟙 a.1.1 ≫ f.1.1) ≫ (λ_ f.1.1).hom,
        (𝟙 (𝟙 a.1.2 ≫ f.1.2) ≫ (λ_ f.1.2).hom,
          𝟙 (𝟙 a.2 ≫ f.2) ≫ (λ_ f.2).hom)) := by simp

private theorem reassoc_right_unitor_components {a b : (B × C) × D} (f : a ⟶ b) :
    ((ρ_ f.1.1).hom, ((ρ_ f.1.2).hom, (ρ_ f.2).hom)) =
      (𝟙 (f.1.1 ≫ 𝟙 b.1.1) ≫ (ρ_ f.1.1).hom,
        (𝟙 (f.1.2 ≫ 𝟙 b.1.2) ≫ (ρ_ f.1.2).hom,
          𝟙 (f.2 ≫ 𝟙 b.2) ≫ (ρ_ f.2).hom)) := by simp

private theorem reassoc_associator_components {a b c d : (B × C) × D}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ((α_ f.1.1 g.1.1 h.1.1).hom,
      ((α_ f.1.2 g.1.2 h.1.2).hom, (α_ f.2 g.2 h.2).hom)) =
      (𝟙 ((f.1.1 ≫ g.1.1) ≫ h.1.1) ≫ (α_ f.1.1 g.1.1 h.1.1).hom ≫
          𝟙 (f.1.1 ≫ g.1.1 ≫ h.1.1),
        (𝟙 ((f.1.2 ≫ g.1.2) ≫ h.1.2) ≫ (α_ f.1.2 g.1.2 h.1.2).hom ≫
            𝟙 (f.1.2 ≫ g.1.2 ≫ h.1.2),
          𝟙 ((f.2 ≫ g.2) ≫ h.2) ≫ (α_ f.2 g.2 h.2).hom ≫
            𝟙 (f.2 ≫ g.2 ≫ h.2))) := by simp

private theorem inverseReassoc_whisker_left_components {a b c : B × (C × D)}
    (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    ((f.1 ◁ η.1, f.2.1 ◁ η.2.1), f.2.2 ◁ η.2.2) =
      ((𝟙 (f.1 ≫ g.1) ≫ f.1 ◁ η.1 ≫ 𝟙 (f.1 ≫ g'.1),
          𝟙 (f.2.1 ≫ g.2.1) ≫ f.2.1 ◁ η.2.1 ≫ 𝟙 (f.2.1 ≫ g'.2.1)),
        𝟙 (f.2.2 ≫ g.2.2) ≫ f.2.2 ◁ η.2.2 ≫ 𝟙 (f.2.2 ≫ g'.2.2)) := by simp

private theorem inverseReassoc_whisker_right_components {a b c : B × (C × D)}
    {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    ((η.1 ▷ g.1, η.2.1 ▷ g.2.1), η.2.2 ▷ g.2.2) =
      ((𝟙 (f.1 ≫ g.1) ≫ η.1 ▷ g.1 ≫ 𝟙 (f'.1 ≫ g.1),
          𝟙 (f.2.1 ≫ g.2.1) ≫ η.2.1 ▷ g.2.1 ≫ 𝟙 (f'.2.1 ≫ g.2.1)),
        𝟙 (f.2.2 ≫ g.2.2) ≫ η.2.2 ▷ g.2.2 ≫ 𝟙 (f'.2.2 ≫ g.2.2)) := by simp

private theorem inverseReassoc_left_unitor_components {a b : B × (C × D)} (f : a ⟶ b) :
    (((λ_ f.1).hom, (λ_ f.2.1).hom), (λ_ f.2.2).hom) =
      ((𝟙 (𝟙 a.1 ≫ f.1) ≫ (λ_ f.1).hom,
          𝟙 (𝟙 a.2.1 ≫ f.2.1) ≫ (λ_ f.2.1).hom),
        𝟙 (𝟙 a.2.2 ≫ f.2.2) ≫ (λ_ f.2.2).hom) := by simp

private theorem inverseReassoc_right_unitor_components {a b : B × (C × D)} (f : a ⟶ b) :
    (((ρ_ f.1).hom, (ρ_ f.2.1).hom), (ρ_ f.2.2).hom) =
      ((𝟙 (f.1 ≫ 𝟙 b.1) ≫ (ρ_ f.1).hom,
          𝟙 (f.2.1 ≫ 𝟙 b.2.1) ≫ (ρ_ f.2.1).hom),
        𝟙 (f.2.2 ≫ 𝟙 b.2.2) ≫ (ρ_ f.2.2).hom) := by simp

private theorem inverseReassoc_associator_components {a b c d : B × (C × D)}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (((α_ f.1 g.1 h.1).hom, (α_ f.2.1 g.2.1 h.2.1).hom),
      (α_ f.2.2 g.2.2 h.2.2).hom) =
      ((𝟙 ((f.1 ≫ g.1) ≫ h.1) ≫ (α_ f.1 g.1 h.1).hom ≫ 𝟙 (f.1 ≫ g.1 ≫ h.1),
          𝟙 ((f.2.1 ≫ g.2.1) ≫ h.2.1) ≫ (α_ f.2.1 g.2.1 h.2.1).hom ≫
            𝟙 (f.2.1 ≫ g.2.1 ≫ h.2.1)),
        𝟙 ((f.2.2 ≫ g.2.2) ≫ h.2.2) ≫ (α_ f.2.2 g.2.2 h.2.2).hom ≫
          𝟙 (f.2.2 ≫ g.2.2 ≫ h.2.2)) := by simp

/-- Reassociate a triple product of bicategories to the right, preserving
identity, composition and coherence by a strict 2-functor. -/
def associator : StrictPseudofunctor ((B × C) × D) (B × (C × D)) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D)
        (fun a b => CategoryTheory.prod.associator
          (a.1.1 ⟶ b.1.1) (a.1.2 ⟶ b.1.2) (a.2 ⟶ b.2))
      map₂_whisker_left := by
        intro a b c f g g' η
        -- Expose the three structural components; `simp` removes only `mk'` transports.
        exact reassoc_whisker_left_components B C D f η
      map₂_whisker_right := by
        intro a b c f f' η g
        exact reassoc_whisker_right_components B C D η g
      map₂_left_unitor := by
        intro a b f
        exact reassoc_left_unitor_components B C D f
      map₂_right_unitor := by
        intro a b f
        exact reassoc_right_unitor_components B C D f
      map₂_associator := by
        intro a b c d f g h
        exact reassoc_associator_components B C D f g h }

/-- Reassociate a triple product of bicategories to the left, preserving
identity, composition and coherence by a strict 2-functor. -/
def inverseAssociator : StrictPseudofunctor (B × (C × D)) ((B × C) × D) :=
  StrictPseudofunctor.mk'
    { toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (Equiv.prodAssoc B C D).symm
        (fun a b => CategoryTheory.prod.inverseAssociator
          (a.1 ⟶ b.1) (a.2.1 ⟶ b.2.1) (a.2.2 ⟶ b.2.2))
      map₂_whisker_left := by
        intro a b c f g g' η
        -- Expose the three structural components; `simp` removes only `mk'` transports.
        exact inverseReassoc_whisker_left_components B C D f η
      map₂_whisker_right := by
        intro a b c f f' η g
        exact inverseReassoc_whisker_right_components B C D η g
      map₂_left_unitor := by
        intro a b f
        exact inverseReassoc_left_unitor_components B C D f
      map₂_right_unitor := by
        intro a b f
        exact inverseReassoc_right_unitor_components B C D f
      map₂_associator := by
        intro a b c d f g h
        exact inverseReassoc_associator_components B C D f g h }

/-- Right rebracketing acts on objects by the usual cartesian product associator. -/
@[simp]
theorem associator_obj (a : (B × C) × D) :
    (associator B C D).obj a = (a.1.1, (a.1.2, a.2)) := by
  unfold associator
  rfl

/-- Right rebracketing reassociates the three component 1-morphisms, transported along
`associator_obj` to the hom-type of the opaque strict 2-functor. -/
@[simp]
theorem associator_map {a b : (B × C) × D} (f : a ⟶ b) :
    (associator B C D).map f = (by
      rw [associator_obj, associator_obj]
      exact (f.1.1, (f.1.2, f.2))) := by
  unfold associator
  rfl

/-- The mapped arrow, transported into the explicit product hom-category, has the
component formula needed to transport dependent 2-cell endpoints. -/
theorem associator_map_normalized {a b : (B × C) × D} (f : a ⟶ b) :
    (show (a.1.1, (a.1.2, a.2)) ⟶ (b.1.1, (b.1.2, b.2)) from by
      simpa only [associator_obj] using (associator B C D).map f) =
        (f.1.1, (f.1.2, f.2)) := by
  unfold associator
  rfl

/-- Transport the entire image hom-category along the object equations. This keeps
its arrows and 2-cells in one coherent dependent family. -/
def associatorHomTransport (a b : (B × C) × D) :
    ((associator B C D).obj a ⟶ (associator B C D).obj b) ⥤
      ((a.1.1, (a.1.2, a.2)) ⟶ (b.1.1, (b.1.2, b.2))) := by
  rw [associator_obj B C D a, associator_obj B C D b]
  exact 𝟭 _

/-- The coherent hom transport sends a mapped arrow to its three components. -/
theorem associatorHomTransport_obj_map {a b : (B × C) × D} (f : a ⟶ b) :
    (associatorHomTransport B C D a b).obj ((associator B C D).map f) =
      (f.1.1, (f.1.2, f.2)) := by
  unfold associatorHomTransport associator
  rfl

/-- Right rebracketing reassociates the three component 2-morphisms, using the public
object and arrow equations to transport their source and target. -/
theorem associator_map₂ {a b : (B × C) × D} {f g : a ⟶ b} (η : f ⟶ g) :
    (show (f.1.1, (f.1.2, f.2)) ⟶ (g.1.1, (g.1.2, g.2)) from by
      simpa only [associatorHomTransport_obj_map] using
        (associatorHomTransport B C D a b).map ((associator B C D).map₂ η)) =
        (η.1.1, (η.1.2, η.2)) := by
  unfold associatorHomTransport associator
  rfl

/-- Left rebracketing acts on objects by the inverse cartesian product associator. -/
@[simp]
theorem inverseAssociator_obj (a : B × (C × D)) :
    (inverseAssociator B C D).obj a = ((a.1, a.2.1), a.2.2) := by
  unfold inverseAssociator
  rfl

/-- Left rebracketing reassociates the three component 1-morphisms, transported along
`inverseAssociator_obj` to the hom-type of the opaque strict 2-functor. -/
@[simp]
theorem inverseAssociator_map {a b : B × (C × D)} (f : a ⟶ b) :
    (inverseAssociator B C D).map f = (by
      rw [inverseAssociator_obj, inverseAssociator_obj]
      exact ((f.1, f.2.1), f.2.2)) := by
  unfold inverseAssociator
  rfl

/-- The mapped arrow, transported into the explicit product hom-category, has the
component formula needed to transport dependent 2-cell endpoints. -/
theorem inverseAssociator_map_normalized {a b : B × (C × D)} (f : a ⟶ b) :
    (show ((a.1, a.2.1), a.2.2) ⟶ ((b.1, b.2.1), b.2.2) from by
      simpa only [inverseAssociator_obj] using (inverseAssociator B C D).map f) =
        ((f.1, f.2.1), f.2.2) := by
  unfold inverseAssociator
  rfl

/-- Transport the inverse image hom-category as a whole, retaining its dependent
arrow and 2-cell data. -/
def inverseAssociatorHomTransport (a b : B × (C × D)) :
    ((inverseAssociator B C D).obj a ⟶ (inverseAssociator B C D).obj b) ⥤
      (((a.1, a.2.1), a.2.2) ⟶ ((b.1, b.2.1), b.2.2)) := by
  rw [inverseAssociator_obj B C D a, inverseAssociator_obj B C D b]
  exact 𝟭 _

/-- The inverse coherent hom transport sends a mapped arrow to its components. -/
theorem inverseAssociatorHomTransport_obj_map {a b : B × (C × D)} (f : a ⟶ b) :
    (inverseAssociatorHomTransport B C D a b).obj ((inverseAssociator B C D).map f) =
      ((f.1, f.2.1), f.2.2) := by
  unfold inverseAssociatorHomTransport inverseAssociator
  rfl

/-- Left rebracketing reassociates the three component 2-morphisms, using the public
object and arrow equations to transport their source and target. -/
theorem inverseAssociator_map₂ {a b : B × (C × D)} {f g : a ⟶ b} (η : f ⟶ g) :
    (show ((f.1, f.2.1), f.2.2) ⟶ ((g.1, g.2.1), g.2.2) from by
      simpa only [inverseAssociatorHomTransport_obj_map] using
        (inverseAssociatorHomTransport B C D a b).map
          ((inverseAssociator B C D).map₂ η)) = ((η.1, η.2.1), η.2.2) := by
  unfold inverseAssociatorHomTransport inverseAssociator
  rfl

/-- Componentwise extensionality used by the product-reassociation equations below.
Keeping the heterogeneous boundary in one lemma lets each caller close its three
components with the public object, arrow, and 2-cell equations. -/
private theorem ext_of_components
    {E : Type u₁} [Bicategory.{w₁, v₁} E]
    {F : Type u₂} [Bicategory.{w₂, v₂} F]
    {P Q : StrictPseudofunctor E F}
    (h_obj : ∀ a, P.obj a = Q.obj a)
    (h_map : ∀ {a b : E} (f : a ⟶ b), HEq (P.map f) (Q.map f))
    (h_map₂ : ∀ {a b : E} {f g : a ⟶ b} (η : f ⟶ g), HEq (P.map₂ η) (Q.map₂ η)) :
    P = Q :=
  StrictPseudofunctor.hext h_obj h_map h_map₂

/-- Right and then left rebracketing is the identity, including comparison data. -/
@[simp]
theorem associator_comp_inverseAssociator :
    (associator B C D).comp (inverseAssociator B C D) =
      StrictPseudofunctor.id ((B × C) × D) := by
  apply ext_of_components
  · intro a
    simp only [StrictPseudofunctor.comp_obj, associator_obj, inverseAssociator_obj,
      StrictPseudofunctor.id_obj]
  · intro a b f
    exact heq_of_eq rfl
  · intro a b f g η
    exact heq_of_eq rfl

/-- Left and then right rebracketing is the identity, including comparison data. -/
@[simp]
theorem inverseAssociator_comp_associator :
    (inverseAssociator B C D).comp (associator B C D) =
      StrictPseudofunctor.id (B × (C × D)) := by
  apply ext_of_components
  · intro a
    simp only [StrictPseudofunctor.comp_obj, inverseAssociator_obj, associator_obj,
      StrictPseudofunctor.id_obj]
  · intro a b f
    exact heq_of_eq rfl
  · intro a b f g η
    exact heq_of_eq rfl

/-- The first component of rebracketing is the composite first projection. -/
@[simp]
theorem associator_comp_fst :
    (associator B C D).comp (fst B (C × D)) =
      (fst (B × C) D).comp (fst B C) := by
  apply ext_of_components
  · intro a
    simp only [StrictPseudofunctor.comp_obj, associator_obj, fst_obj]
  · intro a b f
    exact heq_of_eq rfl
  · intro a b f g η
    exact heq_of_eq rfl

/-- The middle component of rebracketing is the corresponding source projection. -/
@[simp]
theorem associator_comp_snd_comp_fst :
    ((associator B C D).comp (snd B (C × D))).comp (fst C D) =
      (fst (B × C) D).comp (snd B C) := by
  apply ext_of_components
  · intro a
    simp only [StrictPseudofunctor.comp_obj, associator_obj, snd_obj, fst_obj]
  · intro a b f
    exact heq_of_eq rfl
  · intro a b f g η
    exact heq_of_eq rfl

/-- The last component of rebracketing is the source's last projection. -/
@[simp]
theorem associator_comp_snd_comp_snd :
    ((associator B C D).comp (snd B (C × D))).comp (snd C D) = snd (B × C) D := by
  apply ext_of_components
  · intro a
    simp only [StrictPseudofunctor.comp_obj, associator_obj, snd_obj]
  · intro a b f
    exact heq_of_eq rfl
  · intro a b f g η
    exact heq_of_eq rfl

/-- The first component of left rebracketing is the source's first projection. -/
@[simp]
theorem inverseAssociator_comp_fst_comp_fst :
    ((inverseAssociator B C D).comp (fst (B × C) D)).comp (fst B C) =
      fst B (C × D) := by
  apply ext_of_components
  · intro a
    simp only [StrictPseudofunctor.comp_obj, inverseAssociator_obj, fst_obj]
  · intro a b f
    exact heq_of_eq rfl
  · intro a b f g η
    exact heq_of_eq rfl

/-- The middle component of left rebracketing is the corresponding source projection. -/
@[simp]
theorem inverseAssociator_comp_fst_comp_snd :
    ((inverseAssociator B C D).comp (fst (B × C) D)).comp (snd B C) =
      (snd B (C × D)).comp (fst C D) := by
  apply ext_of_components
  · intro a
    simp only [StrictPseudofunctor.comp_obj, inverseAssociator_obj, fst_obj, snd_obj]
  · intro a b f
    exact heq_of_eq rfl
  · intro a b f g η
    exact heq_of_eq rfl

/-- The last component of left rebracketing is the source's composite last projection. -/
@[simp]
theorem inverseAssociator_comp_snd :
    (inverseAssociator B C D).comp (snd (B × C) D) =
      (snd B (C × D)).comp (snd C D) := by
  apply ext_of_components
  · intro a
    simp only [StrictPseudofunctor.comp_obj, inverseAssociator_obj, snd_obj]
  · intro a b f
    exact heq_of_eq rfl
  · intro a b f g η
    exact heq_of_eq rfl

end CategoryTheory.Bicategory.Prod

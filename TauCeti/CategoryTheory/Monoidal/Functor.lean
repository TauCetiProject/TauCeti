/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Functor.TwoSquare
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

import Mathlib.CategoryTheory.Monoidal.Mon
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# Monoidal functors: tensor comparisons, transport, and conjugates

The tensorator of a lax monoidal functor is natural in its right argument, giving a
square between left tensoring and the functor.

For an oplax monoidal functor, its tensor comparisons at the unit are invertible if and only if
the corresponding whiskerings of its unit comparison are invertible
(`CategoryTheory.Functor.OplaxMonoidal.isIso_δ_tensorUnit_left_iff` and
`CategoryTheory.Functor.OplaxMonoidal.isIso_δ_tensorUnit_right_iff`). Invertibility in either
argument propagates across any colimit preserved by the two functors in the corresponding tensor
comparison. This reduces tensor compatibility for objects built from coproducts and cokernels to
the unit case. The unit comparison of an oplax monoidal functor carries the image of a left unitor
`λ_ X` to the left unitor of the target
(`CategoryTheory.Functor.OplaxMonoidal.δ_comp_η_tensorHom_comp_leftUnitor_hom`).

A lax monoidal structure transports along a natural isomorphism of functors
(`CategoryTheory.Functor.LaxMonoidal.transport`), in the same way as Mathlib's
`CategoryTheory.Functor.Monoidal.transport` transports a monoidal structure. This is how a
functor isomorphic to a composite of lax monoidal functors inherits a lax monoidal structure.
The unit comparison of a lax monoidal functor is determined by its tensor comparison at
`(𝟙_ C, 𝟙_ C)` (`CategoryTheory.Functor.LaxMonoidal.ε_eq_of_μ_eq`).

The unit comparison of a lax monoidal functor `F` is a split monomorphism if the unit object is a
retract of an object `F.obj X` (`CategoryTheory.Functor.LaxMonoidal.isSplitMono_ε_of_retract`).

An oplax monoidal structure passes to a retract `G` of an oplax monoidal functor `F` whose
idempotent does not change the counit and the comultiplication followed by the retraction
(`CategoryTheory.Functor.OplaxMonoidal.ofRetract`).  This is how normalized chains, a natural
direct summand of all chains, inherit the Alexander–Whitney comultiplication.

For two monoidal adjunctions `F₁ ⊣ G₁` and `F₂ ⊣ G₂`, where the right adjoints are lax monoidal
and the left adjoints carry the induced oplax monoidal structures, a natural transformation
`σ : F₂ ⟶ F₁` whose conjugate `G₁ ⟶ G₂` is compatible with the lax unit or tensor comparisons, for
instance a monoidal natural transformation, is compatible with the oplax ones
(`CategoryTheory.Adjunction.app_tensorUnit_comp_η_of_conjugateEquiv` and
`CategoryTheory.Adjunction.app_tensor_comp_δ_of_conjugateEquiv`). This is how the comparison
isomorphisms between left adjoints, such as the composition isomorphism of pullback functors, are
shown to respect their oplax monoidal structures from the corresponding facts about the right
adjoints.

When the relevant counit and tensorator components are invertible,
`CategoryTheory.Adjunction.tensorIsoOfIsIsoCounit` identifies the target tensor product
with the left adjoint applied to the tensor product of the right-adjoint images.
Its inverse is natural in both objects
(`CategoryTheory.Adjunction.tensorIsoOfIsIsoCounit_inv_naturality`).

Along a monoidal adjunction `F ⊣ G`, transposition carries the oplax unit and tensor comparisons
of `F` to the lax ones of `G` (`CategoryTheory.Adjunction.homEquiv_η_comp` and
`CategoryTheory.Adjunction.homEquiv_δ_comp_tensorHom_comp`). These are the equations by which
transposition preserves morphisms of monoid objects. The oplax tensor comparison of `F` is therefore
the mate of the lax one of `G` (`CategoryTheory.Adjunction.δ_eq_map_comp_counit_app`).

The counit specialization `CategoryTheory.Adjunction.homEquiv_δ_comp_whiskerLeft_counit`
identifies the projection comparison without requiring an exact pairing. Its lax-product formula
is natural in the first factor
(`CategoryTheory.Adjunction.unit_app_whiskerRight_comp_μ_naturality_left`).

**Doctrinal adjunction** for tensorators: if `F ⊣ G` is an adjunction between lax monoidal
functors whose unit and counit are compatible with the tensorators, then the tensorator of the
left adjoint `F` is invertible (`CategoryTheory.Adjunction.isIso_μ_of_unit_of_counit`), and its
inverse is the mate of the tensorator of `G` (`CategoryTheory.Adjunction.inv_μ_eq_homEquiv_symm`),
the tensor comparison of `CategoryTheory.Adjunction.leftAdjointOplaxMonoidal`. This is how a
left adjoint that is lax monoidal for an independent reason, such as restriction of sheaves to an
open subset, is shown to have invertible oplax tensor comparisons.

For a monoidal functor `F`, the tensorators and the unit comparison are natural isomorphisms
`CategoryTheory.Functor.Monoidal.μPiNatIso`, between functors on families indexed by `Fin 2`, and
`CategoryTheory.Functor.Monoidal.εConstNatIso`, between constant functors. In this form they are the
naturality isomorphisms of addition and zero on a pseudofunctor with monoidal fibres.

For a fully faithful lax monoidal functor `F` whose tensorator `μ F X Y` is invertible, morphisms
`X ⊗ Y ⟶ Z` correspond to morphisms `F.obj X ⊗ F.obj Y ⟶ F.obj Z`
(`CategoryTheory.Functor.FullyFaithful.tensorHomEquiv`), by `e ↦ μ F X Y ≫ F.map e`. This is how
a monoidal equivalence transports pairings `X ⊗ Y ⟶ Z`.

A strong monoidal functor carries the morphism that inserts `𝟙_ C ⟶ Y ⊗ Z` to the right of an object
and moves the object past `Y` to the morphism of the same shape in the target
(`CategoryTheory.Functor.Monoidal.map_insert_comp_δ_comp_whiskerLeft_δ`). This compares the units
of induction into the centre of a category and into the centre of a functor.

An adjunction from a strong monoidal functor to a lax monoidal functor is monoidal as soon as its
unit is a monoidal natural transformation
(`CategoryTheory.Adjunction.isMonoidal_of_isMonoidal_unit`). So an equivalence is a monoidal
equivalence once its unit is monoidal, and its counit is then monoidal too; this is how an
equivalence built from given monoidal functors and a monoidal unit is shown to be monoidal.

For a monoidal equivalence `e`, the oplax tensor comparison of `e.inverse` has a closed form in
terms of the lax tensor comparison of `e.functor` (`CategoryTheory.Equivalence.δ_inverse_eq`).
Mathlib states this only after applying `e.functor.map`. It is the case of the adjunction
`e.inverse ⊣ e.functor` in `CategoryTheory.Adjunction.δ_eq_map_comp_counit_app`.

Precomposition by a monoidal equivalence also identifies the categories of lax monoidal
functors and therefore their tensor-automorphism groups. The construction
`CategoryTheory.Equivalence.precomposeLaxMonoidalEquivalence` refines Mathlib’s
`CategoryTheory.Equivalence.congrLeft` to monoidal natural transformations.

## References

* G. M. Kelly, *Doctrinal adjunction*, Lecture Notes in Mathematics 420 (1974).
-/

public section

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The natural tensorator square for left tensoring by `A` under a lax monoidal functor. -/
def laxCommTensorLeft (F : C ⥤ D) [F.LaxMonoidal] (A : C) :
    TwoSquare F (MonoidalCategory.tensorLeft A)
      (MonoidalCategory.tensorLeft (F.obj A)) F :=
  .mk _ _ _ _ { app := fun B => Functor.LaxMonoidal.μ F A B
                naturality := fun _ _ f => Functor.LaxMonoidal.μ_natural_right F A f }

/-- The component of the tensorator square is the tensorator. -/
@[simp]
theorem laxCommTensorLeft_app (F : C ⥤ D) [F.LaxMonoidal] (A B : C) :
    (laxCommTensorLeft F A).app B = Functor.LaxMonoidal.μ F A B :=
  (rfl)

/-- The natural oplax tensor comparison for right tensoring by `B`. -/
def oplaxCommTensorRight (F : C ⥤ D) [F.OplaxMonoidal] (B : C) :
    MonoidalCategory.tensorRight B ⋙ F ⟶ F ⋙ MonoidalCategory.tensorRight (F.obj B) where
  app A := Functor.OplaxMonoidal.δ F A B
  naturality _ _ f := (Functor.OplaxMonoidal.δ_natural_left F f B).symm

/-- The component of the oplax tensor comparison is the oplax tensorator. -/
@[simp]
theorem oplaxCommTensorRight_app (F : C ⥤ D) [F.OplaxMonoidal] (A B : C) :
    (F.oplaxCommTensorRight B).app A = Functor.OplaxMonoidal.δ F A B :=
  (rfl)

/-- The natural oplax tensor comparison for left tensoring by `A`. -/
def oplaxCommTensorLeft (F : C ⥤ D) [F.OplaxMonoidal] (A : C) :
    MonoidalCategory.tensorLeft A ⋙ F ⟶ F ⋙ MonoidalCategory.tensorLeft (F.obj A) where
  app B := Functor.OplaxMonoidal.δ F A B
  naturality _ _ f := (Functor.OplaxMonoidal.δ_natural_right F A f).symm

/-- The component of the oplax tensor comparison is the oplax tensorator. -/
@[simp]
theorem oplaxCommTensorLeft_app (F : C ⥤ D) [F.OplaxMonoidal] (A B : C) :
    (F.oplaxCommTensorLeft A).app B = Functor.OplaxMonoidal.δ F A B :=
  (rfl)

namespace OplaxMonoidal

open MonoidalCategory Limits

variable (F : C ⥤ D) [F.OplaxMonoidal]

/-- The oplax tensor comparison at the left unit is invertible if and only if the right
whiskering of the unit comparison is invertible. -/
theorem isIso_δ_tensorUnit_left_iff (B : C) :
    IsIso (δ F (𝟙_ C) B) ↔ IsIso (η F ▷ F.obj B) := by
  have : IsIso (δ F (𝟙_ C) B ≫ η F ▷ F.obj B ≫ (λ_ (F.obj B)).hom) := by
    rw [left_unitality_hom]
    infer_instance
  rw [← isIso_comp_right_iff _ (λ_ (F.obj B)).hom]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (δ F (𝟙_ C) B) _,
    fun _ ↦ IsIso.of_isIso_comp_right _ (η F ▷ F.obj B ≫ (λ_ (F.obj B)).hom)⟩

/-- Invertibility of an oplax tensor comparison extends across a colimit when the functor and
right tensoring preserve that colimit. -/
theorem isIso_δ_of_isColimit_left {J : Type*} [Category* J] (K : J ⥤ C)
    (c : Cocone K) (hc : IsColimit c) (B : C)
    [PreservesColimit K (tensorRight B ⋙ F)]
    [PreservesColimit K (F ⋙ tensorRight (F.obj B))]
    (h : ∀ j, IsIso (δ F (K.obj j) B)) : IsIso (δ F c.pt B) :=
  TauCeti.isIso_app_coconePt_of_forall_isIso_app (F.oplaxCommTensorRight B) hc h

/-- The oplax tensor comparison at the right unit is invertible if and only if the left
whiskering of the unit comparison is invertible. -/
theorem isIso_δ_tensorUnit_right_iff (A : C) :
    IsIso (δ F A (𝟙_ C)) ↔ IsIso (F.obj A ◁ η F) := by
  have : IsIso (δ F A (𝟙_ C) ≫ F.obj A ◁ η F ≫ (ρ_ (F.obj A)).hom) := by
    rw [right_unitality_hom]
    infer_instance
  rw [← isIso_comp_right_iff _ (ρ_ (F.obj A)).hom]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (δ F A (𝟙_ C)) _,
    fun _ ↦ IsIso.of_isIso_comp_right _ (F.obj A ◁ η F ≫ (ρ_ (F.obj A)).hom)⟩

/-- Invertibility of an oplax tensor comparison extends across a colimit when the functor and
left tensoring preserve that colimit. -/
theorem isIso_δ_of_isColimit_right {J : Type*} [Category* J] (K : J ⥤ C)
    (c : Cocone K) (hc : IsColimit c) (A : C)
    [PreservesColimit K (tensorLeft A ⋙ F)]
    [PreservesColimit K (F ⋙ tensorLeft (F.obj A))]
    (h : ∀ j, IsIso (δ F A (K.obj j))) : IsIso (δ F A c.pt) :=
  TauCeti.isIso_app_coconePt_of_forall_isIso_app (F.oplaxCommTensorLeft A) hc h

/-- The unit comparison of an oplax monoidal functor carries the image of the left unitor
`λ_ X` to the left unitor of the target: for any `g : F.obj X ⟶ Y`, the composite
`F.obj (𝟙_ C ⊗ X) ⟶ 𝟙_ D ⊗ Y ⟶ Y` through `η F ⊗ₘ g` is `F.map (λ_ X).hom ≫ g`. -/
@[reassoc]
theorem δ_comp_η_tensorHom_comp_leftUnitor_hom {X : C} {Y : D} (g : F.obj X ⟶ Y) :
    δ F (𝟙_ C) X ≫ (η F ⊗ₘ g) ≫ (λ_ Y).hom = F.map (λ_ X).hom ≫ g := by
  rw [δ_comp_η_tensorHom_assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]

end OplaxMonoidal

namespace LaxMonoidal

section Composition

universe v₃ u₃

variable {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

/-- Equality of tensor comparisons for two lax monoidal structures on a functor is preserved
by postcomposition with a lax monoidal functor. -/
lemma comp_μ_congr (F : C ⥤ D) (G : D ⥤ E) [G.LaxMonoidal]
    (L₁ L₂ : F.LaxMonoidal) (X Y : C)
    (h : @μ _ _ _ _ _ _ F L₁ X Y = @μ _ _ _ _ _ _ F L₂ X Y) :
    (letI := L₁; μ (F ⋙ G) X Y) = (letI := L₂; μ (F ⋙ G) X Y) := by
  simp only [comp_μ]
  rw [h]

end Composition

open MonoidalCategory

/-- The unit comparison of a lax monoidal functor is determined by its tensor comparison at
`(𝟙_ C, 𝟙_ C)`. -/
theorem ε_eq_of_μ_eq {F : C ⥤ D} {L₁ L₂ : F.LaxMonoidal}
    (hμ : @μ _ _ _ _ _ _ F L₁ (𝟙_ C) (𝟙_ C) = @μ _ _ _ _ _ _ F L₂ (𝟙_ C) (𝟙_ C)) :
    @ε _ _ _ _ _ _ F L₁ = @ε _ _ _ _ _ _ F L₂ := by
  have h : @Functor.monObjObj _ _ _ _ _ _ F L₁ (𝟙_ C) _ =
      @Functor.monObjObj _ _ _ _ _ _ F L₂ (𝟙_ C) _ :=
    MonObj.ext _ _ (by simp [hμ])
  simpa using congrArg (fun M : MonObj (F.obj (𝟙_ C)) ↦ M.one) h

/-- Transport a lax monoidal structure along a natural isomorphism of functors. This is the lax
analogue of Mathlib's `CategoryTheory.Functor.Monoidal.transport`. -/
@[instance_reducible]
def transport {F G : C ⥤ D} [F.LaxMonoidal] (i : F ≅ G) : G.LaxMonoidal :=
  ofTensorHom (ε F ≫ i.hom.app (𝟙_ C))
    (fun X Y ↦ (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ F X Y ≫ i.hom.app (X ⊗ Y))
    (fun f g ↦ by
      rw [tensorHom_comp_tensorHom_assoc, i.inv.naturality, i.inv.naturality,
        ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, i.hom.naturality, Category.assoc,
        Category.assoc])
    (fun X Y Z ↦ by
      simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id_app,
        Category.comp_id, Category.id_comp, ← i.hom.naturality,
        ← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
        LaxMonoidal.associativity_assoc, associator_naturality_assoc])
    (fun X ↦ by
      simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id_app,
        Category.comp_id, Category.id_comp, ← i.hom.naturality]
      rw [tensorHom_def', Category.assoc, ← LaxMonoidal.left_unitality_assoc,
        leftUnitor_naturality_assoc, Iso.inv_hom_id_app, Category.comp_id])
    (fun X ↦ by
      simp only [tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id_app,
        Category.comp_id, Category.id_comp, ← i.hom.naturality]
      rw [tensorHom_def, Category.assoc, ← LaxMonoidal.right_unitality_assoc,
        rightUnitor_naturality_assoc, Iso.inv_hom_id_app, Category.comp_id])

/-- The unit of the transported lax monoidal structure. -/
@[reassoc]
lemma transport_ε {F G : C ⥤ D} [F.LaxMonoidal] (i : F ≅ G) : letI := transport i
    ε G = ε F ≫ i.hom.app (𝟙_ C) :=
  (rfl)

/-- The tensorator of the transported lax monoidal structure. -/
@[reassoc]
lemma transport_μ {F G : C ⥤ D} [F.LaxMonoidal] (i : F ≅ G) (X Y : C) : letI := transport i
    μ G X Y = (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ F X Y ≫ i.hom.app (X ⊗ Y) :=
  (rfl)

/-- The unit comparison `𝟙_ D ⟶ F.obj (𝟙_ C)` of a lax monoidal functor `F` is a split monomorphism
if the unit object is a retract of an object `F.obj X`. The unit law of `F` gives the retraction. -/
theorem isSplitMono_ε_of_retract (F : C ⥤ D) [F.LaxMonoidal] {X : C}
    (r : Retract (𝟙_ D) (F.obj X)) : IsSplitMono (ε F) :=
  .mk' ⟨(λ_ _).inv ≫ r.i ▷ _ ≫ μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom ≫ r.r, by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      ← reassoc_of% (right_unitality F X), rightUnitor_naturality_assoc, r.retract,
      Category.comp_id, ← unitors_equal, Iso.inv_hom_id]⟩

end LaxMonoidal

namespace OplaxMonoidal

open MonoidalCategory

section Retract

variable {F G : C ⥤ D} [F.OplaxMonoidal]

/-- An oplax monoidal structure on a retract `G` of an oplax monoidal functor `F`, given by
`e : Retract G F`, provided the idempotent `e.r ≫ e.i` of `F` does not change the counit `η F`
and the comultiplication `δ F` followed by `e.r ⊗ e.r`.  The counit of `G` is `e.i ≫ η F`
(`CategoryTheory.Functor.OplaxMonoidal.ofRetract_η`) and its comultiplication is
`e.i ≫ δ F ≫ (e.r ⊗ e.r)` (`CategoryTheory.Functor.OplaxMonoidal.ofRetract_δ`). -/
@[instance_reducible]
def ofRetract (e : Retract G F)
    (hδ : ∀ X Y : C, e.r.app (X ⊗ Y) ≫ e.i.app (X ⊗ Y) ≫ δ F X Y ≫ (e.r.app X ⊗ₘ e.r.app Y) =
      δ F X Y ≫ (e.r.app X ⊗ₘ e.r.app Y))
    (hη : e.r.app (𝟙_ C) ≫ e.i.app (𝟙_ C) ≫ η F = η F) : G.OplaxMonoidal where
  η := e.i.app (𝟙_ C) ≫ η F
  δ X Y := e.i.app (X ⊗ Y) ≫ δ F X Y ≫ (e.r.app X ⊗ₘ e.r.app Y)
  δ_natural_left f X' := by
    rw [Category.assoc, Category.assoc, tensorHom_comp_whiskerRight, ← e.r.naturality,
      ← whiskerRight_comp_tensorHom, δ_natural_left_assoc, e.i.naturality_assoc]
  δ_natural_right X' f := by
    rw [Category.assoc, Category.assoc, tensorHom_comp_whiskerLeft, ← e.r.naturality,
      ← whiskerLeft_comp_tensorHom, δ_natural_right_assoc, e.i.naturality_assoc]
  oplax_associativity X Y Z := by
    -- the idempotent `e.r ≫ e.i` created between the two comultiplications is absorbed by `hδ`
    have hl : (e.r.app (X ⊗ Y) ⊗ₘ e.r.app Z) ≫
        (e.i.app (X ⊗ Y) ≫ δ F X Y ≫ (e.r.app X ⊗ₘ e.r.app Y)) ▷ G.obj Z =
          (δ F X Y ▷ F.obj Z) ≫ ((e.r.app X ⊗ₘ e.r.app Y) ⊗ₘ e.r.app Z) := by
      rw [tensorHom_comp_whiskerRight, hδ, whiskerRight_comp_tensorHom]
    have hr : (e.r.app X ⊗ₘ e.r.app (Y ⊗ Z)) ≫
        G.obj X ◁ (e.i.app (Y ⊗ Z) ≫ δ F Y Z ≫ (e.r.app Y ⊗ₘ e.r.app Z)) =
          (F.obj X ◁ δ F Y Z) ≫ (e.r.app X ⊗ₘ (e.r.app Y ⊗ₘ e.r.app Z)) := by
      rw [tensorHom_comp_whiskerLeft, hδ, whiskerLeft_comp_tensorHom]
    simp only [Category.assoc]
    rw [reassoc_of% hl, associator_naturality, associativity_assoc, ← e.i.naturality_assoc, hr]
  oplax_left_unitality X := by
    have h : (e.r.app (𝟙_ C) ⊗ₘ e.r.app X) ≫ (e.i.app (𝟙_ C) ≫ η F) ▷ G.obj X =
        (η F ▷ F.obj X) ≫ (𝟙_ D ◁ e.r.app X) := by
      rw [tensorHom_comp_whiskerRight, hη, tensorHom_def]
    simp only [Category.assoc]
    rw [h, e.i.naturality_assoc, ← left_unitality_assoc]
    simp [← NatTrans.comp_app_assoc]
  oplax_right_unitality X := by
    have h : (e.r.app X ⊗ₘ e.r.app (𝟙_ C)) ≫ G.obj X ◁ (e.i.app (𝟙_ C) ≫ η F) =
        (F.obj X ◁ η F) ≫ (e.r.app X ▷ 𝟙_ D) := by
      rw [tensorHom_comp_whiskerLeft, hη, tensorHom_def']
    simp only [Category.assoc]
    rw [h, e.i.naturality_assoc, ← right_unitality_assoc]
    simp [← NatTrans.comp_app_assoc]

variable (e : Retract G F)
  (hδ : ∀ X Y : C, e.r.app (X ⊗ Y) ≫ e.i.app (X ⊗ Y) ≫ δ F X Y ≫ (e.r.app X ⊗ₘ e.r.app Y) =
    δ F X Y ≫ (e.r.app X ⊗ₘ e.r.app Y))
  (hη : e.r.app (𝟙_ C) ≫ e.i.app (𝟙_ C) ≫ η F = η F)

/-- The counit of the oplax monoidal structure on a retract. -/
@[reassoc]
lemma ofRetract_η : letI := ofRetract e hδ hη
    η G = e.i.app (𝟙_ C) ≫ η F :=
  (rfl)

/-- The comultiplication of the oplax monoidal structure on a retract. -/
@[reassoc]
lemma ofRetract_δ (X Y : C) : letI := ofRetract e hδ hη
    δ G X Y = e.i.app (X ⊗ Y) ≫ δ F X Y ≫ (e.r.app X ⊗ₘ e.r.app Y) :=
  (rfl)

end Retract

end OplaxMonoidal

section Pi

universe v₃ u₃

open MonoidalCategory

variable (C) in
/-- The tensor product of a monoidal category, as a functor on pairs of objects written as families
indexed by `Fin 2`. This is `MonoidalCategory.tensor` with `Fin 2 → C` in place of `C × C`. -/
abbrev _root_.CategoryTheory.MonoidalCategory.piTensor : (∀ _ : Fin 2, C) ⥤ C where
  obj x := x 0 ⊗ x 1
  map φ := φ 0 ⊗ₘ φ 1
  map_id _ := id_tensorHom_id _ _
  map_comp _ _ := (tensorHom_comp_tensorHom _ _ _ _).symm

variable (F : C ⥤ D) [F.Monoidal]

/-- The tensorators `μ` of a monoidal functor, as a natural isomorphism of functors on families
indexed by `Fin 2`. This is `Functor.Monoidal.μNatIso` with `Fin 2 → C` in place of `C × C`. -/
-- The body is exposed so that the components reduce to those of `F`: the coherence equations of a
-- pseudofunctor with monoidal fibres are stated in terms of the latter.
@[expose, simps!]
def Monoidal.μPiNatIso : Functor.pi (fun _ : Fin 2 ↦ F) ⋙ piTensor D ≅ piTensor C ⋙ F :=
  NatIso.ofComponents (fun x ↦ Monoidal.μIso F (x 0) (x 1))
    (fun φ ↦ LaxMonoidal.μ_natural F (φ 0) (φ 1))

/-- The unit comparison `ε` of a monoidal functor, as an isomorphism of constant functors. -/
-- The body is exposed for the same reason as that of `μPiNatIso`.
@[expose, simps!]
def Monoidal.εConstNatIso (S : Type u₃) [Category.{v₃} S] :
    (Functor.const S).obj (𝟙_ D) ≅ (Functor.const S).obj (𝟙_ C) ⋙ F :=
  NatIso.ofComponents (fun _ ↦ Monoidal.εIso F) (fun _ ↦ by simp)

end Pi

namespace Monoidal

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A strong monoidal functor `F` carries the morphism `X ⟶ Y' ⊗ X' ⊗ Z` that inserts
`c : 𝟙_ C ⟶ Y ⊗ Z` to the right of `X` and applies `b : X ⊗ Y ⟶ Y' ⊗ X'` to the morphism of the
same shape built from the images of `c` and `b`, conjugated by the unit and tensorators of `F`. For
`c` a coevaluation and `b` a half-braiding this is the component of the unit of induction into the
centre. -/
theorem map_insert_comp_δ_comp_whiskerLeft_δ (F : C ⥤ D) [F.Monoidal] {X X' Y Y' Z : C}
    (c : 𝟙_ C ⟶ Y ⊗ Z) (b : X ⊗ Y ⟶ Y' ⊗ X') :
    F.map ((ρ_ X).inv ≫ X ◁ c ≫ (α_ X Y Z).inv ≫ b ▷ Z ≫ (α_ Y' X' Z).hom) ≫
        δ F Y' (X' ⊗ Z) ≫ F.obj Y' ◁ δ F X' Z =
      (ρ_ (F.obj X)).inv ≫ F.obj X ◁ (ε F ≫ F.map c ≫ δ F Y Z) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
          (μ F X Y ≫ F.map b ≫ δ F Y' X') ▷ F.obj Z ≫ (α_ _ _ _).hom := by
  simp only [Functor.map_comp, map_rightUnitor_inv, map_whiskerLeft, map_associator_inv,
    map_whiskerRight, map_associator, Category.assoc, μ_δ_assoc, whiskerLeft_μ_δ,
    Category.comp_id, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

end Monoidal

section FullyFaithful

open MonoidalCategory

variable {F : C ⥤ D} [F.LaxMonoidal]

/-- For a fully faithful lax monoidal functor `F` with invertible tensorator `μ F X Y`, morphisms
`X ⊗ Y ⟶ Z` correspond to morphisms `F.obj X ⊗ F.obj Y ⟶ F.obj Z`, by `e ↦ μ F X Y ≫ F.map e`. -/
noncomputable def FullyFaithful.tensorHomEquiv (hF : F.FullyFaithful) {X Y Z : C}
    [IsIso (LaxMonoidal.μ F X Y)] :
    (X ⊗ Y ⟶ Z) ≃ (F.obj X ⊗ F.obj Y ⟶ F.obj Z) :=
  hF.homEquiv.trans (asIso (LaxMonoidal.μ F X Y)).homFromEquiv.symm

/-- `Functor.FullyFaithful.tensorHomEquiv` takes `e` to `μ F X Y ≫ F.map e`. -/
@[simp]
theorem FullyFaithful.tensorHomEquiv_apply (hF : F.FullyFaithful) {X Y Z : C}
    [IsIso (LaxMonoidal.μ F X Y)] (e : X ⊗ Y ⟶ Z) :
    hF.tensorHomEquiv e = LaxMonoidal.μ F X Y ≫ F.map e :=
  (rfl)

/-- The inverse of `Functor.FullyFaithful.tensorHomEquiv` takes a morphism `e` to the preimage
of `inv (μ F X Y) ≫ e`. -/
@[simp]
theorem FullyFaithful.tensorHomEquiv_symm_apply (hF : F.FullyFaithful) {X Y Z : C}
    [IsIso (LaxMonoidal.μ F X Y)] (e : F.obj X ⊗ F.obj Y ⟶ F.obj Z) :
    hF.tensorHomEquiv.symm e = hF.preimage (CategoryTheory.inv (LaxMonoidal.μ F X Y) ≫ e) :=
  (rfl)

end FullyFaithful

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

section TensorIso

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.LaxMonoidal]
  (X Y : D) [IsIso (adj.counit.app X)] [IsIso (adj.counit.app Y)]
  [IsIso (μ F (G.obj X) (G.obj Y))]

/-- The tensor of two objects with invertible counits is the left adjoint applied
to the tensor of their right-adjoint images, provided its tensorator is invertible there.
This abstracts the construction of `TauCeti.Almost.Module.tensorIsoElements` in
`TauCeti.RingTheory.Almost.Monoidal` (Scholze, *Perfectoid spaces*, Proposition 4.5). -/
noncomputable def tensorIsoOfIsIsoCounit : X ⊗ Y ≅ F.obj (G.obj X ⊗ G.obj Y) :=
  (asIso (adj.counit.app X) ⊗ᵢ asIso (adj.counit.app Y)).symm ≪≫
    asIso (μ F (G.obj X) (G.obj Y))

/-- The tensor comparison first applies the inverse counits and then the lax tensorator. -/
@[simp, reassoc]
theorem tensorIsoOfIsIsoCounit_hom :
    (adj.tensorIsoOfIsIsoCounit X Y).hom =
      (inv (adj.counit.app X) ⊗ₘ inv (adj.counit.app Y)) ≫ μ F (G.obj X) (G.obj Y) := by
  simp only [tensorIsoOfIsIsoCounit, Iso.trans_hom, Iso.symm_hom, tensorIso_inv,
    asIso_inv, asIso_hom]

/-- The inverse tensor comparison first applies the inverse tensorator and then the counits. -/
@[simp, reassoc]
theorem tensorIsoOfIsIsoCounit_inv :
    (adj.tensorIsoOfIsIsoCounit X Y).inv =
      inv (μ F (G.obj X) (G.obj Y)) ≫ (adj.counit.app X ⊗ₘ adj.counit.app Y) := by
  simp only [tensorIsoOfIsIsoCounit, Iso.trans_inv, Iso.symm_inv, tensorIso_hom,
    asIso_inv, asIso_hom]

variable {X Y} in
/-- The inverse tensor comparison commutes with the tensor product of two morphisms. -/
@[reassoc]
theorem tensorIsoOfIsIsoCounit_inv_naturality {X' Y' : D}
    [IsIso (adj.counit.app X')] [IsIso (adj.counit.app Y')]
    [IsIso (μ F (G.obj X') (G.obj Y'))] (f : X ⟶ X') (g : Y ⟶ Y') :
    F.map (G.map f ⊗ₘ G.map g) ≫ (adj.tensorIsoOfIsIsoCounit X' Y').inv =
      (adj.tensorIsoOfIsIsoCounit X Y).inv ≫ (f ⊗ₘ g) := by
  have hμ : F.map (G.map f ⊗ₘ G.map g) ≫ inv (μ F (G.obj X') (G.obj Y')) =
      inv (μ F (G.obj X) (G.obj Y)) ≫ (F.map (G.map f) ⊗ₘ F.map (G.map g)) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, μ_natural]
  have hcounit := NatTrans.tensor_naturality adj.counit adj.counit f g
  simp only [Functor.comp_map, Functor.id_map] at hcounit
  simp only [adj.tensorIsoOfIsIsoCounit_inv, Category.assoc, reassoc_of% hμ, hcounit]

end TensorIso

section Conjugate

variable {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ C} (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂)
  [F₁.OplaxMonoidal] [F₂.OplaxMonoidal] [G₁.LaxMonoidal] [G₂.LaxMonoidal]
  [adj₁.IsMonoidal] [adj₂.IsMonoidal] {σ : F₂ ⟶ F₁} {τ : G₁ ⟶ G₂}

/-- A natural transformation between left adjoints whose conjugate `τ` is compatible with the unit
comparisons of the lax monoidal right adjoints is compatible with the unit comparisons of the oplax
monoidal left adjoints. If `τ` is a monoidal natural transformation, then `hτ` is
`NatTrans.IsMonoidal.unit`. -/
@[reassoc]
theorem app_tensorUnit_comp_η_of_conjugateEquiv (h : conjugateEquiv adj₁ adj₂ σ = τ)
    (hτ : ε G₁ ≫ τ.app (𝟙_ D) = ε G₂) :
    σ.app (𝟙_ C) ≫ η F₁ = η F₂ := by
  -- The transpose of `σ` along the units is `τ`.
  have hσ : adj₂.unit.app (𝟙_ C) ≫ G₂.map (σ.app _) = adj₁.unit.app _ ≫ τ.app _ := by
    rw [← unit_conjugateEquiv, h]
  apply (adj₂.homEquiv _ _).injective
  simp only [homEquiv_unit, Functor.map_comp, reassoc_of% hσ, ← τ.naturality,
    unit_app_unit_comp_map_η_assoc, hτ, unit_app_unit_comp_map_η]

/-- A natural transformation between left adjoints whose conjugate `τ` is compatible with the tensor
comparisons of the lax monoidal right adjoints at `(F₁.obj X, F₁.obj Y)` is compatible with the
tensor comparisons of the oplax monoidal left adjoints at `(X, Y)`. If `τ` is a monoidal natural
transformation, then `hτ` is `NatTrans.IsMonoidal.tensor`. -/
@[reassoc]
theorem app_tensor_comp_δ_of_conjugateEquiv (h : conjugateEquiv adj₁ adj₂ σ = τ) (X Y : C)
    (hτ : μ G₁ (F₁.obj X) (F₁.obj Y) ≫ τ.app (F₁.obj X ⊗ F₁.obj Y) =
      (τ.app (F₁.obj X) ⊗ₘ τ.app (F₁.obj Y)) ≫ μ G₂ (F₁.obj X) (F₁.obj Y)) :
    σ.app (X ⊗ Y) ≫ δ F₁ X Y = δ F₂ X Y ≫ (σ.app X ⊗ₘ σ.app Y) := by
  -- The transpose of `σ` along the units is `τ`.
  have hσ (Z : C) : adj₂.unit.app Z ≫ G₂.map (σ.app Z) = adj₁.unit.app Z ≫ τ.app _ := by
    rw [← unit_conjugateEquiv, h]
  apply (adj₂.homEquiv _ _).injective
  simp only [homEquiv_unit, Functor.map_comp, reassoc_of% hσ, ← τ.naturality,
    unit_app_tensor_comp_map_δ_assoc, hτ, ← μ_natural,
    tensorHom_comp_tensorHom_assoc, hσ]

end Conjugate

section Transpose

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.OplaxMonoidal] [G.LaxMonoidal]
  [adj.IsMonoidal]

/-- Along a monoidal adjunction, the transpose of a morphism out of `F (𝟙_ C)` that factors
through the oplax unit `η F` factors through the lax unit `ε G`. -/
theorem homEquiv_η_comp {N : D} (u : 𝟙_ D ⟶ N) :
    adj.homEquiv _ _ (η F ≫ u) = ε G ≫ G.map u := by
  simp [homEquiv_unit, unit_app_unit_comp_map_η_assoc]

/-- Along a monoidal adjunction, the transpose of a morphism out of `F (M₁ ⊗ M₂)` that factors
through the oplax tensor comparison `δ F` and a tensor product of morphisms is the tensor product
of the transposes followed by the lax tensor comparison `μ G`. -/
theorem homEquiv_δ_comp_tensorHom_comp {M₁ M₂ : C} {N₁ N₂ N : D} (φ₁ : F.obj M₁ ⟶ N₁)
    (φ₂ : F.obj M₂ ⟶ N₂) (n : N₁ ⊗ N₂ ⟶ N) :
    adj.homEquiv _ _ (δ F M₁ M₂ ≫ (φ₁ ⊗ₘ φ₂) ≫ n) =
      (adj.homEquiv _ _ φ₁ ⊗ₘ adj.homEquiv _ _ φ₂) ≫ μ G N₁ N₂ ≫ G.map n := by
  simp [homEquiv_unit, unit_app_tensor_comp_map_δ_assoc, ← μ_natural_assoc,
    tensorHom_comp_tensorHom_assoc]

/-- Along a monoidal adjunction, the oplax tensor comparison of the left adjoint is the mate of the
lax tensor comparison of the right adjoint. For the oplax structure
`CategoryTheory.Adjunction.leftAdjointOplaxMonoidal` this is the definition. -/
@[reassoc]
theorem δ_eq_map_comp_counit_app (X Y : C) :
    δ F X Y = F.map ((adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ μ G _ _) ≫ adj.counit.app _ := by
  rw [← adj.unit_app_tensor_comp_map_δ X Y]
  simp

/-- Along a monoidal adjunction, the transpose of the oplax tensor comparison followed by
the counit on the second factor is the unit followed by the right adjoint's lax product.
No exact pairing or dualizability is required. -/
theorem homEquiv_δ_comp_whiskerLeft_counit (M : C) (N : D) :
    adj.homEquiv _ _ (δ F M (G.obj N) ≫ F.obj M ◁ adj.counit.app N) =
      adj.unit.app M ▷ G.obj N ≫ μ G (F.obj M) N := by
  have h := adj.homEquiv_δ_comp_tensorHom_comp (𝟙 (F.obj M)) (adj.counit.app N)
    (𝟙 (F.obj M ⊗ N))
  dsimp only [Functor.id_obj] at h
  have hc : adj.homEquiv (G.obj N) N (adj.counit.app N) = 𝟙 _ := by
    rw [← adj.homEquiv_symm_id, Equiv.apply_symm_apply]
  rw [G.map_id, Category.comp_id] at h
  simpa only [Functor.id_obj, id_tensorHom, Category.comp_id, adj.homEquiv_id, hc,
    tensorHom_id] using h

omit [F.OplaxMonoidal] [adj.IsMonoidal] in
/-- Right-whiskering the adjunction unit and then applying the right adjoint's lax product
is natural in the first factor.
This requires only the lax monoidal structure on the right adjoint. -/
@[reassoc]
theorem unit_app_whiskerRight_comp_μ_naturality_left {M M' : C} (f : M ⟶ M') (N : D) :
    f ▷ G.obj N ≫ (adj.unit.app M' ▷ G.obj N ≫ μ G (F.obj M') N) =
      (adj.unit.app M ▷ G.obj N ≫ μ G (F.obj M) N) ≫ G.map (F.map f ▷ N) := by
  rw [Category.assoc, ← comp_whiskerRight_assoc, ← adj.unit_naturality f,
    comp_whiskerRight_assoc, μ_natural_left]

end Transpose

section Doctrinal

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.LaxMonoidal] [G.LaxMonoidal]

/-- If the counit of an adjunction between lax monoidal functors is compatible with the
tensorators at `(F.obj X, F.obj Y)`, then the tensorator `μ F X Y` of the left adjoint is a split
monomorphism, split by the mate of the tensorator of the right adjoint. -/
theorem μ_comp_homEquiv_symm_tensorHom_unit_comp_μ {X Y : C}
    (hcounit : μ F (G.obj (F.obj X)) (G.obj (F.obj Y)) ≫ F.map (μ G (F.obj X) (F.obj Y)) ≫
        adj.counit.app (F.obj X ⊗ F.obj Y) =
      (adj.counit.app (F.obj X) ⊗ₘ adj.counit.app (F.obj Y))) :
    μ F X Y ≫ (adj.homEquiv _ _).symm ((adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ μ G _ _) = 𝟙 _ := by
  rw [homEquiv_counit, F.map_comp, Category.assoc, ← μ_natural_assoc]
  simp [hcounit]

/-- If the unit of an adjunction between lax monoidal functors is compatible with the
tensorators at `(X, Y)`, then the mate of the tensorator of the right adjoint is a section of the
tensorator `μ F X Y` of the left adjoint. -/
theorem homEquiv_symm_tensorHom_unit_comp_μ_comp_μ {X Y : C}
    (hunit : adj.unit.app (X ⊗ Y) =
      (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ μ G _ _ ≫ G.map (μ F X Y)) :
    (adj.homEquiv _ _).symm ((adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ μ G _ _) ≫ μ F X Y = 𝟙 _ := by
  apply (adj.homEquiv _ _).injective
  rw [homEquiv_naturality_right, Equiv.apply_symm_apply, Category.assoc, ← hunit]
  simp [homEquiv_unit]

/-- **Doctrinal adjunction** for tensorators: if the unit and the counit of an adjunction
between lax monoidal functors are compatible with the tensorators at `(X, Y)` and
`(F.obj X, F.obj Y)`, then the tensorator `μ F X Y` of the left adjoint is invertible. Its inverse
is computed by `inv_μ_eq_homEquiv_symm`. -/
theorem isIso_μ_of_unit_of_counit {X Y : C}
    (hunit : adj.unit.app (X ⊗ Y) =
      (adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ μ G _ _ ≫ G.map (μ F X Y))
    (hcounit : μ F (G.obj (F.obj X)) (G.obj (F.obj Y)) ≫ F.map (μ G (F.obj X) (F.obj Y)) ≫
        adj.counit.app (F.obj X ⊗ F.obj Y) =
      (adj.counit.app (F.obj X) ⊗ₘ adj.counit.app (F.obj Y))) :
    IsIso (μ F X Y) :=
  ⟨_, μ_comp_homEquiv_symm_tensorHom_unit_comp_μ adj hcounit,
    homEquiv_symm_tensorHom_unit_comp_μ_comp_μ adj hunit⟩

/-- If the counit of an adjunction between lax monoidal functors is compatible with the
tensorators at `(F.obj X, F.obj Y)`, and the tensorator `μ F X Y` of the left adjoint is already
known to be invertible, then its inverse is the mate of the tensorator of the right adjoint, that
is, the tensor comparison of the oplax monoidal structure
`CategoryTheory.Adjunction.leftAdjointOplaxMonoidal`. Counit compatibility alone only makes the mate
a retraction of `μ F X Y` (`μ_comp_homEquiv_symm_tensorHom_unit_comp_μ`); with unit compatibility as
well, invertibility follows (`isIso_μ_of_unit_of_counit`). -/
theorem inv_μ_eq_homEquiv_symm {X Y : C} [IsIso (μ F X Y)]
    (hcounit : μ F (G.obj (F.obj X)) (G.obj (F.obj Y)) ≫ F.map (μ G (F.obj X) (F.obj Y)) ≫
        adj.counit.app (F.obj X ⊗ F.obj Y) =
      (adj.counit.app (F.obj X) ⊗ₘ adj.counit.app (F.obj Y))) :
    inv (μ F X Y) = (adj.homEquiv _ _).symm ((adj.unit.app X ⊗ₘ adj.unit.app Y) ≫ μ G _ _) :=
  IsIso.inv_eq_of_hom_inv_id (μ_comp_homEquiv_symm_tensorHom_unit_comp_μ adj hcounit)

end Doctrinal

end CategoryTheory.Adjunction

universe v₃ u₃

namespace CategoryTheory

open CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

section MonoidalUnit

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- An adjunction from a strong monoidal functor to a lax monoidal functor is monoidal as soon as
its unit is a monoidal natural transformation. -/
theorem Adjunction.isMonoidal_of_isMonoidal_unit {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Monoidal] [G.LaxMonoidal] [NatTrans.IsMonoidal adj.unit] : adj.IsMonoidal where
  leftAdjoint_ε := by
    have h := NatTrans.IsMonoidal.unit (τ := adj.unit)
    rw [Functor.LaxMonoidal.id_ε, Category.id_comp, Functor.LaxMonoidal.comp_ε] at h
    rw [h, Category.assoc, ← G.map_comp, Functor.Monoidal.ε_η, G.map_id, Category.comp_id]
  leftAdjoint_μ X Y := by
    have h := NatTrans.IsMonoidal.tensor (τ := adj.unit) (G.obj X) (G.obj Y)
    rw [Functor.LaxMonoidal.id_μ, Category.id_comp, Functor.LaxMonoidal.comp_μ] at h
    rw [reassoc_of% h, ← G.map_comp, Functor.Monoidal.μ_δ_assoc,
      ← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc]
    simp

/-- An equivalence whose functor and inverse are strong monoidal is a monoidal equivalence as
soon as its unit is a monoidal natural transformation. -/
theorem Equivalence.isMonoidal_of_isMonoidal_unit (e : C ≌ D) [e.functor.Monoidal]
    [e.inverse.Monoidal] [NatTrans.IsMonoidal e.unit] : e.IsMonoidal :=
  have : NatTrans.IsMonoidal e.toAdjunction.unit := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  e.toAdjunction.isMonoidal_of_isMonoidal_unit

end MonoidalUnit

section InverseComparisons

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable (e : C ≌ D) [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- The inverse of the tensorator of the inverse of a monoidal equivalence, in terms of the
tensorator of its functor. This is `Adjunction.δ_eq_map_comp_counit_app` for the adjunction
`e.symm.toAdjunction : e.inverse ⊣ e.functor`. -/
@[reassoc]
theorem Equivalence.δ_inverse_eq (X Y : D) :
    δ e.inverse X Y =
      e.inverse.map ((e.counitInv.app X ⊗ₘ e.counitInv.app Y) ≫ μ e.functor _ _) ≫
        e.unitInv.app (e.inverse.obj X ⊗ e.inverse.obj Y) :=
  e.symm.toAdjunction.δ_eq_map_comp_counit_app X Y

end InverseComparisons

/-- Precomposition by a lax monoidal functor, on bundled lax monoidal functors and
monoidal natural transformations. -/
-- The body is exposed so that `(F.precomposeLaxMonoidal).obj G` reduces to
-- `LaxMonoidalFunctor.of (F ⋙ G.toFunctor)` and automorphism-group maps typecheck directly.
@[expose]
def Functor.precomposeLaxMonoidal (F : C ⥤ D) [F.LaxMonoidal] :
    LaxMonoidalFunctor D E ⥤ LaxMonoidalFunctor C E where
  obj G := .of (F ⋙ G.toFunctor)
  map α := ⟨Functor.whiskerLeft F α.hom, NatTrans.IsMonoidal.whiskerLeft α.hom⟩

/-- Precomposition leaves the underlying functor equal to the ordinary composite. -/
@[simp]
theorem Functor.precomposeLaxMonoidal_obj_toFunctor (F : C ⥤ D) [F.LaxMonoidal]
    (G : LaxMonoidalFunctor D E) :
    ((F.precomposeLaxMonoidal).obj G).toFunctor = F ⋙ G.toFunctor :=
  (rfl)

open MonoidalCategory Functor.LaxMonoidal in
/-- Precomposition composes the tensor comparisons. -/
@[simp, reassoc]
theorem Functor.precomposeLaxMonoidal_obj_μ (F : C ⥤ D) [F.LaxMonoidal]
    (G : LaxMonoidalFunctor D E) (X Y : C) :
    μ ((F.precomposeLaxMonoidal).obj G).toFunctor X Y =
      μ G.toFunctor (F.obj X) (F.obj Y) ≫ G.map (μ F X Y) :=
  (rfl)

open MonoidalCategory Functor.LaxMonoidal in
/-- Precomposition composes the unit comparisons. -/
@[simp, reassoc]
theorem Functor.precomposeLaxMonoidal_obj_ε (F : C ⥤ D) [F.LaxMonoidal]
    (G : LaxMonoidalFunctor D E) :
    ε ((F.precomposeLaxMonoidal).obj G).toFunctor =
      ε G.toFunctor ≫ G.map (ε F) :=
  (rfl)

/-- Precomposition acts on a monoidal natural transformation by ordinary left whiskering. -/
@[simp]
theorem Functor.precomposeLaxMonoidal_map_hom_app (F : C ⥤ D) [F.LaxMonoidal]
    {G G' : LaxMonoidalFunctor D E} (α : G ⟶ G') (X : C) :
    ((F.precomposeLaxMonoidal).map α).hom.app X = α.hom.app (F.obj X) :=
  (rfl)

/-- The canonical isomorphism `e.inverse ⋙ e.functor ⋙ F ≅ F` is monoidal if the counit of the
equivalence `e` is. -/
instance Equivalence.isMonoidal_invFunIdAssoc_hom (e : C ≌ D)
    [e.functor.LaxMonoidal] [e.inverse.LaxMonoidal] [NatTrans.IsMonoidal e.counit]
    (F : D ⥤ E) [F.LaxMonoidal] : NatTrans.IsMonoidal (e.invFunIdAssoc F).hom := by
  have h : (e.invFunIdAssoc F).hom = (Functor.associator e.inverse e.functor F).inv ≫
      Functor.whiskerRight e.counit F ≫ F.leftUnitor.hom := by
    ext X
    simp
  rw [h]
  infer_instance

/-- The canonical isomorphism `e.functor ⋙ e.inverse ⋙ F ≅ F` is monoidal if the unit of the
equivalence `e` is. -/
instance Equivalence.isMonoidal_funInvIdAssoc_hom (e : C ≌ D)
    [e.functor.LaxMonoidal] [e.inverse.LaxMonoidal] [NatTrans.IsMonoidal e.unit]
    (F : C ⥤ E) [F.LaxMonoidal] : NatTrans.IsMonoidal (e.funInvIdAssoc F).hom := by
  have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  have h : (e.funInvIdAssoc F).hom = (Functor.associator e.functor e.inverse F).inv ≫
      Functor.whiskerRight e.unitIso.inv F ≫ F.leftUnitor.hom := by
    ext X
    simp
  rw [h]
  infer_instance

/-- An equivalence of lax monoidal functors with monoidal counit identifies a lax monoidal functor
with its round-trip precomposition. This is the monoidal version of the inverse of
`Equivalence.invFunIdAssoc`. -/
def Equivalence.laxMonoidalRoundTripIso (e : C ≌ D)
    [e.functor.LaxMonoidal] [e.inverse.LaxMonoidal] [NatTrans.IsMonoidal e.counit]
    (F : LaxMonoidalFunctor D E) :
    F ≅ LaxMonoidalFunctor.of (e.inverse ⋙ (e.functor ⋙ F.toFunctor)) :=
  (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (.of (e.inverse ⋙ (e.functor ⋙ F.toFunctor))) F
    (e.invFunIdAssoc F.toFunctor) (e.isMonoidal_invFunIdAssoc_hom F.toFunctor)).symm

/-- The round-trip comparison is induced by the inverse counit of the equivalence. -/
@[simp]
theorem Equivalence.laxMonoidalRoundTripIso_hom_app (e : C ≌ D)
    [e.functor.LaxMonoidal] [e.inverse.LaxMonoidal] [NatTrans.IsMonoidal e.counit]
    (F : LaxMonoidalFunctor D E) (X : D) :
    (e.laxMonoidalRoundTripIso F).hom.hom.app X = F.map (e.counitIso.inv.app X) := by
  -- Unfolds `laxMonoidalRoundTripIso` and `LaxMonoidalFunctor.isoMk`.
  change (e.invFunIdAssoc F.toFunctor).inv.app X = _
  exact e.invFunIdAssoc_inv_app F.toFunctor X

/-- The inverse of the round-trip comparison is induced by the counit of the equivalence. -/
@[simp]
theorem Equivalence.laxMonoidalRoundTripIso_inv_app (e : C ≌ D)
    [e.functor.LaxMonoidal] [e.inverse.LaxMonoidal] [NatTrans.IsMonoidal e.counit]
    (F : LaxMonoidalFunctor D E) (X : D) :
    (e.laxMonoidalRoundTripIso F).inv.hom.app X = F.map (e.counitIso.hom.app X) := by
  -- Unfolds `laxMonoidalRoundTripIso` and `LaxMonoidalFunctor.isoMk`.
  change (e.invFunIdAssoc F.toFunctor).hom.app X = _
  exact e.invFunIdAssoc_hom_app F.toFunctor X

/-- The round-trip comparison is natural in the lax monoidal functor. -/
theorem Equivalence.laxMonoidalRoundTripIso_naturality (e : C ≌ D)
    [e.functor.LaxMonoidal] [e.inverse.LaxMonoidal] [NatTrans.IsMonoidal e.counit]
    {F G : LaxMonoidalFunctor D E} (f : F ⟶ G) (X : D) :
    f.hom.app X ≫ (e.laxMonoidalRoundTripIso G).hom.hom.app X =
      (e.laxMonoidalRoundTripIso F).hom.hom.app X ≫
        f.hom.app (e.functor.obj (e.inverse.obj X)) := by
  rw [Equivalence.laxMonoidalRoundTripIso_hom_app,
    Equivalence.laxMonoidalRoundTripIso_hom_app]
  exact (f.hom.naturality (e.counitIso.inv.app X)).symm

section PrecomposeEquivalence

variable (e : C ≌ D) [e.functor.LaxMonoidal] [e.inverse.LaxMonoidal]
  [NatTrans.IsMonoidal e.unit] [NatTrans.IsMonoidal e.counit]

/-- Precomposition by an equivalence of lax monoidal functors with monoidal unit and counit (in
particular, a monoidal equivalence) is an equivalence on lax monoidal functors. The inverse
precomposes by the inverse equivalence. The unit is the round-trip comparison
`Equivalence.laxMonoidalRoundTripIso`, and the counit is the monoidal version of
`Equivalence.funInvIdAssoc`. -/
-- The body is exposed so that the composites of the two functors reduce to round-trip
-- precompositions; the component formulas of the unit and the counit are stated in terms of these.
@[expose]
def Equivalence.precomposeLaxMonoidalEquivalence :
    LaxMonoidalFunctor D E ≌ LaxMonoidalFunctor C E where
  functor := e.functor.precomposeLaxMonoidal
  inverse := e.inverse.precomposeLaxMonoidal
  unitIso := NatIso.ofComponents (fun F ↦ e.laxMonoidalRoundTripIso F) fun f ↦ by
    ext X
    exact e.laxMonoidalRoundTripIso_naturality f X
  counitIso := NatIso.ofComponents
    (fun F ↦ @LaxMonoidalFunctor.isoMk _ _ _ _ _ _ (.of (e.functor ⋙ (e.inverse ⋙ F.toFunctor))) F
      (e.funInvIdAssoc F.toFunctor) (e.isMonoidal_funInvIdAssoc_hom F.toFunctor)) fun {F G} f ↦ by
    ext X
    -- Unfolds the composite in `LaxMonoidalFunctor C E`, the two precompositions on morphisms and
    -- `LaxMonoidalFunctor.isoMk`.
    change f.hom.app (e.inverse.obj (e.functor.obj X)) ≫ (e.funInvIdAssoc G.toFunctor).hom.app X =
      (e.funInvIdAssoc F.toFunctor).hom.app X ≫ f.hom.app X
    rw [e.funInvIdAssoc_hom_app, e.funInvIdAssoc_hom_app]
    exact (f.hom.naturality (e.unitInv.app X)).symm
  functor_unitIso_comp F := by
    ext X
    -- Unfolds the composite in `LaxMonoidalFunctor C E`, the precomposition functor on morphisms,
    -- the two `NatIso.ofComponents`, and `LaxMonoidalFunctor.isoMk` in the counit.
    change (e.laxMonoidalRoundTripIso F).hom.hom.app (e.functor.obj X) ≫
      (e.funInvIdAssoc (e.functor ⋙ F.toFunctor)).hom.app X = 𝟙 (F.obj (e.functor.obj X))
    rw [e.laxMonoidalRoundTripIso_hom_app, e.funInvIdAssoc_hom_app]
    -- Unfolds the objects and the morphism map of `e.functor ⋙ F.toFunctor`.
    change F.map (e.counitInv.app (e.functor.obj X)) ≫ F.map (e.functor.map (e.unitInv.app X)) =
      𝟙 (F.obj (e.functor.obj X))
    rw [← F.map_comp, e.counitInv_functor_comp]
    exact F.map_id _

/-- The forward functor of monoidal precomposition is precomposition by the given functor. -/
@[simp]
theorem Equivalence.precomposeLaxMonoidalEquivalence_functor :
    (e.precomposeLaxMonoidalEquivalence (E := E)).functor =
      e.functor.precomposeLaxMonoidal :=
  (rfl)

/-- The inverse functor of monoidal precomposition is precomposition by the inverse functor. -/
@[simp]
theorem Equivalence.precomposeLaxMonoidalEquivalence_inverse :
    (e.precomposeLaxMonoidalEquivalence (E := E)).inverse =
      e.inverse.precomposeLaxMonoidal :=
  (rfl)

/-- The unit of monoidal precomposition has the components of the round-trip comparison
`Equivalence.laxMonoidalRoundTripIso`, induced by the inverse counit of the equivalence. -/
@[simp]
theorem Equivalence.precomposeLaxMonoidalEquivalence_unitIso_hom_app_hom_app
    (F : LaxMonoidalFunctor D E) (X : D) :
    ((e.precomposeLaxMonoidalEquivalence (E := E)).unitIso.hom.app F).hom.app X =
      F.map (e.counitIso.inv.app X) := by
  -- Unfolds `precomposeLaxMonoidalEquivalence` and `NatIso.ofComponents`.
  change (e.laxMonoidalRoundTripIso F).hom.hom.app X = _
  exact e.laxMonoidalRoundTripIso_hom_app F X

/-- The inverse of the unit of monoidal precomposition has the components of the inverse
round-trip comparison, induced by the counit of the equivalence. -/
@[simp]
theorem Equivalence.precomposeLaxMonoidalEquivalence_unitIso_inv_app_hom_app
    (F : LaxMonoidalFunctor D E) (X : D) :
    ((e.precomposeLaxMonoidalEquivalence (E := E)).unitIso.inv.app F).hom.app X =
      F.map (e.counitIso.hom.app X) := by
  -- Unfolds `precomposeLaxMonoidalEquivalence` and `NatIso.ofComponents`.
  change (e.laxMonoidalRoundTripIso F).inv.hom.app X = _
  exact e.laxMonoidalRoundTripIso_inv_app F X

/-- The counit of monoidal precomposition has the components of `Equivalence.funInvIdAssoc`, induced
by the inverse unit of the equivalence. -/
@[simp]
theorem Equivalence.precomposeLaxMonoidalEquivalence_counitIso_hom_app_hom_app
    (F : LaxMonoidalFunctor C E) (X : C) :
    ((e.precomposeLaxMonoidalEquivalence (E := E)).counitIso.hom.app F).hom.app X =
      F.map (e.unitIso.inv.app X) := by
  -- Unfolds `precomposeLaxMonoidalEquivalence`, `NatIso.ofComponents` and
  -- `LaxMonoidalFunctor.isoMk`.
  change (e.funInvIdAssoc F.toFunctor).hom.app X = _
  exact e.funInvIdAssoc_hom_app F.toFunctor X

/-- The inverse of the counit of monoidal precomposition has the components of the inverse of
`Equivalence.funInvIdAssoc`, induced by the unit of the equivalence. -/
@[simp]
theorem Equivalence.precomposeLaxMonoidalEquivalence_counitIso_inv_app_hom_app
    (F : LaxMonoidalFunctor C E) (X : C) :
    ((e.precomposeLaxMonoidalEquivalence (E := E)).counitIso.inv.app F).hom.app X =
      F.map (e.unitIso.hom.app X) := by
  -- Unfolds `precomposeLaxMonoidalEquivalence`, `NatIso.ofComponents` and
  -- `LaxMonoidalFunctor.isoMk`.
  change (e.funInvIdAssoc F.toFunctor).inv.app X = _
  exact e.funInvIdAssoc_inv_app F.toFunctor X

end PrecomposeEquivalence

/-- Precomposition by a strong monoidal functor that is an equivalence is an equivalence on lax
monoidal functors. -/
instance Functor.isEquivalence_precomposeLaxMonoidal (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] :
    (F.precomposeLaxMonoidal (E := E)).IsEquivalence :=
  letI : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  letI := F.asEquivalence.inverseMonoidal
  (F.asEquivalence.precomposeLaxMonoidalEquivalence (E := E)).isEquivalence_functor

end CategoryTheory

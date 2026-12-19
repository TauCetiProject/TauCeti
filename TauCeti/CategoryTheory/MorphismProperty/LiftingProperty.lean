/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Lifting properties of images of morphism properties

The right lifting property against a union of classes of morphisms is the intersection of the
right lifting properties against each class (`MorphismProperty.rlp_iSup`).

For an adjunction `F ⊣ G`, a morphism `p` has the right lifting property against the image
`T.strictMap F` of a class `T` exactly when `G.map p` has the right lifting property against
`T` (`CategoryTheory.Adjunction.rlp_strictMap`). Dually, `F` carries maps with the left lifting
property against a class `P` to maps with the left lifting property against every class whose
image under `G` lies in `P` (`CategoryTheory.Adjunction.strictMap_llp_le_llp`).

These are the formal steps that transfer generating cofibrations along a left adjoint, as in the
construction of projective model structures on diagram categories or on module categories. The
image of a small class of morphisms is small (`MorphismProperty.isSmall_strictMap`), so such
transferred generators remain admissible for the small object argument.

## References

* P. S. Hirschhorn, *Model categories and their localizations*, Mathematical Surveys and
  Monographs 99, American Mathematical Society, 2003, Section 11.3.
-/

public section

universe w v v' u u'

namespace CategoryTheory

/-- Transport lifting problems along an isomorphism of right arrows, restricting
the bottom maps to lie over a fixed map into the base. -/
theorem CommSq.hasLift_iff_of_arrow_iso_right_over {C : Type u} [Category.{v} C]
    {U V U' V' K L X : C} (i : L ⟶ K)
    {r : U ⟶ V} {r' : U' ⟶ V'} (e : Arrow.mk r ≅ Arrow.mk r')
    (q : V' ⟶ X) (v : K ⟶ X) :
    (∀ ⦃a b⦄ (w : CommSq a i r' b), b ≫ q = v → w.HasLift) ↔
      ∀ ⦃a b⦄ (w : CommSq a i r b), b ≫ e.hom.right ≫ q = v → w.HasLift := by
  have eh : e.hom.left ≫ r' = r ≫ e.hom.right := Arrow.w e.hom
  have ei : e.inv.left ≫ r = r' ≫ e.inv.right := Arrow.w e.inv
  constructor
  · intro H a b w hb
    have z : CommSq (a ≫ e.hom.left) i r' (b ≫ e.hom.right) :=
      ⟨by rw [Category.assoc, eh, ← Category.assoc, w.w, Category.assoc]⟩
    have := H z (by rw [Category.assoc, hb])
    exact ⟨⟨⟨z.lift ≫ e.inv.left, by rw [← Category.assoc, z.fac_left]; simp,
      by rw [Category.assoc, ei, ← Category.assoc, z.fac_right]; simp⟩⟩⟩
  · intro H a b w hb
    have z : CommSq (a ≫ e.inv.left) i r (b ≫ e.inv.right) :=
      ⟨by rw [Category.assoc, ei, ← Category.assoc, w.w, Category.assoc]⟩
    have := H z (by simp [hb])
    exact ⟨⟨⟨z.lift ≫ e.hom.left, by rw [← Category.assoc, z.fac_left]; simp,
      by rw [Category.assoc, eh, ← Category.assoc, z.fac_right]; simp⟩⟩⟩


variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace MorphismProperty

/-- If `p` is a split epimorphism and `p ≫ q` lifts against `W`, then `q` lifts against `W`. -/
lemma rlp_of_precomp_of_isSplitEpi (W : MorphismProperty C) {X Y Z : C} {p : X ⟶ Y}
    {q : Y ⟶ Z} [IsSplitEpi p] (hpq : W.rlp (p ≫ q)) : W.rlp q := by
  intro A B i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have sq' : CommSq (a ≫ section_ p) i (p ≫ q) b := ⟨by simp [sq.w]⟩
  have := hpq i hi
  exact ⟨⟨{ l := sq'.lift ≫ p
            fac_left := by rw [sq'.fac_left_assoc]; simp
            fac_right := by rw [Category.assoc, sq'.fac_right] }⟩⟩

/-- The right lifting property against a union of classes is the intersection of the right
lifting properties against each class. -/
@[simp]
lemma rlp_iSup {ι : Sort*} (T : ι → MorphismProperty C) :
    (⨆ i, T i).rlp = ⨅ i, (T i).rlp :=
  gc_llp_rlp.u_iInf

/-- The image of a family of morphisms is the family of their images. -/
lemma strictMap_ofHoms {ι : Type*} {A B : ι → C} (f : ∀ i, A i ⟶ B i) (F : C ⥤ D) :
    (ofHoms f).strictMap F = ofHoms (fun i ↦ F.map (f i)) := by
  ext X Y g
  constructor
  · rintro ⟨⟨i⟩⟩
    exact ⟨i⟩
  · rintro ⟨i⟩
    exact ⟨⟨i⟩⟩

/-- The image of a small class of morphisms is small. -/
instance isSmall_strictMap (T : MorphismProperty C) [IsSmall.{w} T] (F : C ⥤ D) :
    IsSmall.{w} (T.strictMap F) := by
  obtain ⟨ι, A, B, f, rfl⟩ := (isSmall_iff_eq_ofHoms.{w} T).1 inferInstance
  rw [strictMap_ofHoms]
  infer_instance

end MorphismProperty

namespace Adjunction

open MorphismProperty

variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- A morphism has the right lifting property against the images under a left adjoint `F` of
the morphisms of `T` exactly when its image under the right adjoint has the right lifting
property against `T`. -/
lemma rlp_strictMap (T : MorphismProperty C) :
    (T.strictMap F).rlp = T.rlp.inverseImage G := by
  ext X Y p
  constructor
  · intro hp A B i hi
    exact (adj.hasLiftingProperty_iff i p).1 (hp _ ⟨hi⟩)
  · rintro hp _ _ _ ⟨hi⟩
    exact (adj.hasLiftingProperty_iff _ p).2 (hp _ hi)

/-- A left adjoint `F` carries maps with the left lifting property against `P` to maps with the
left lifting property against every class `W` whose image under the right adjoint lies in `P`. -/
lemma strictMap_llp_le_llp {P : MorphismProperty C} {W : MorphismProperty D}
    (h : W ≤ P.inverseImage G) : P.llp.strictMap F ≤ W.llp := by
  rintro _ _ _ ⟨hi⟩ X Y p hp
  exact (adj.hasLiftingProperty_iff _ p).2 (hi _ (h _ hp))

end Adjunction

end CategoryTheory

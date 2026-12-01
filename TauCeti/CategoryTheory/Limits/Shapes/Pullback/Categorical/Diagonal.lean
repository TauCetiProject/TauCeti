/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# The diagonal of a functor into its categorical self-pullback

For a functor `F : A ⥤ B`, the diagonal `CategoricalPullback.diag F : A ⥤ F ⊡ F` sends `a` to
`(a, a, 𝟙 (F a))` and a morphism `f` to `(f, f)`. It detects how far `F` is from being fully
faithful:

* it is always faithful;
* it is full exactly when `F` is faithful: two morphisms `f g : a ⟶ a'` with `F f = F g` form a
  morphism `(f, g)` between diagonal objects;
* it is essentially surjective exactly when every isomorphism `F a ≅ F a'` is the image of an
  isomorphism `a ≅ a'`.

Hence, when `B` is a groupoid, the diagonal is an equivalence exactly when `F` is fully faithful.
Applied fibrewise to a morphism of stacks in groupoids, this is the statement that a morphism is
fully faithful exactly when its relative diagonal is an equivalence (Stacks, Lemma 100.8.4).

## Main declarations

* `CategoryTheory.Limits.CategoricalPullback.diag`: the diagonal functor `A ⥤ F ⊡ F`.
* `CategoryTheory.Limits.CategoricalPullback.full_diag_iff`,
  `CategoryTheory.Limits.CategoricalPullback.essSurj_diag_iff`: fullness and essential
  surjectivity of the diagonal.
* `CategoryTheory.Limits.CategoricalPullback.isEquivalence_diag_iff`: the diagonal is an
  equivalence exactly when `F` is faithful and surjective on isomorphisms.
* `CategoryTheory.Limits.CategoricalPullback.isEquivalence_diag_iff_of_isGroupoid`: over a
  groupoid, the diagonal is an equivalence exactly when `F` is fully faithful.

## References

* [Stacks Project, Lemma 100.8.4](https://stacks.math.columbia.edu/tag/04XE)
-/

public section

namespace CategoryTheory.Limits.CategoricalPullback

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B] (F : A ⥤ B)

/-- The diagonal functor `A ⥤ F ⊡ F` of a functor `F : A ⥤ B`: an object `a` goes to
`(a, a, 𝟙 (F a))` and a morphism `f` to `(f, f)`. -/
-- This is reducible so that the components of the image of an object, such as
-- `((diag F).obj a).fst`, are reducibly `a`: morphisms between diagonal objects are then built and
-- rewritten directly from morphisms of `A` and their images under `F`.
@[simps]
abbrev diag : A ⥤ F ⊡ F where
  obj a := ⟨a, a, Iso.refl _⟩
  map f := ⟨f, f, by simp⟩

/-- The diagonal is faithful: a morphism `(f, f)` determines `f`. -/
instance faithful_diag : (diag F).Faithful where
  map_injective h := congrArg Hom.fst h

/-- The diagonal is full exactly when `F` is faithful. -/
theorem full_diag_iff : (diag F).Full ↔ F.Faithful := by
  refine ⟨fun _ ↦ ⟨fun {a a'} f g h ↦ ?_⟩, fun _ ↦ ⟨fun {a a'} m ↦ ?_⟩⟩
  · -- Two morphisms with the same image form a morphism between diagonal objects.
    obtain ⟨p, hp⟩ := (diag F).map_surjective (X := a) (Y := a')
      ⟨f, g, by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, h]⟩
    exact (congrArg Hom.fst hp).symm.trans (congrArg Hom.snd hp)
  · have hw := m.w
    rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp] at hw
    exact ⟨m.fst, Hom.ext rfl (F.map_injective hw)⟩

/-- The diagonal is essentially surjective exactly when every isomorphism `F a ≅ F a'` is the
image under `F` of an isomorphism `a ≅ a'`. -/
theorem essSurj_diag_iff :
    (diag F).EssSurj ↔
      ∀ a a' : A, Function.Surjective (fun b : a ≅ a' ↦ F.mapIso b) := by
  refine ⟨fun _ a a' e ↦ ?_, fun h ↦ ⟨fun x ↦ ?_⟩⟩
  · -- An object `(a, a', e)` isomorphic to `(z, z, 𝟙)` gives `a ≅ z ≅ a'` lifting `e`.
    let i := (diag F).objObjPreimageIso (⟨a, a', e⟩ : F ⊡ F)
    refine ⟨⟨i.inv.fst ≫ i.hom.snd, i.inv.snd ≫ i.hom.fst, ?_, ?_⟩, Iso.ext ?_⟩
    · rw [Category.assoc, ← comp_snd_assoc, i.hom_inv_id, id_snd, Category.id_comp, ← comp_fst,
        i.inv_hom_id, id_fst]
    · rw [Category.assoc, ← comp_fst_assoc, i.hom_inv_id, id_fst, Category.id_comp, ← comp_snd,
        i.inv_hom_id, id_snd]
    · -- The compatibility of `i.hom` reads `F (i.hom.fst) ≫ e = F (i.hom.snd)`.
      have hw := i.hom.w
      rw [Iso.refl_hom, Category.id_comp] at hw
      rw [Functor.mapIso_hom, Functor.map_comp, ← hw, ← Functor.map_comp_assoc, ← comp_fst,
        i.inv_hom_id, id_fst, Functor.map_id, Category.id_comp]
  · obtain ⟨b, hb⟩ := h x.fst x.snd x.iso
    exact ⟨x.fst, ⟨mkIso (Iso.refl _) b (by rw [← hb]; simp)⟩⟩

/-- The diagonal is an equivalence exactly when `F` is faithful and every isomorphism
`F a ≅ F a'` is the image under `F` of an isomorphism `a ≅ a'`. -/
theorem isEquivalence_diag_iff :
    (diag F).IsEquivalence ↔
      F.Faithful ∧ ∀ a a' : A, Function.Surjective (fun b : a ≅ a' ↦ F.mapIso b) := by
  rw [← full_diag_iff, ← essSurj_diag_iff]
  exact ⟨fun h ↦ ⟨h.full, h.essSurj⟩, fun ⟨_, _⟩ ↦ { }⟩

/-- When `B` is a groupoid, the diagonal `A ⥤ F ⊡ F` is an equivalence exactly when `F` is fully
faithful. -/
theorem isEquivalence_diag_iff_of_isGroupoid [IsGroupoid B] :
    (diag F).IsEquivalence ↔ F.Full ∧ F.Faithful := by
  rw [isEquivalence_diag_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨⟨fun {a a'} g ↦ ?_⟩, inferInstance⟩,
    fun ⟨_, _⟩ ↦ ⟨inferInstance, fun _ _ e ↦ ⟨F.preimageIso e, Iso.ext (by simp)⟩⟩⟩
  -- Over a groupoid every morphism `g : F a ⟶ F a'` is an isomorphism, hence the image of one.
  obtain ⟨b, hb⟩ := h a a' (asIso g)
  exact ⟨b.hom, congrArg Iso.hom hb⟩

end CategoryTheory.Limits.CategoricalPullback

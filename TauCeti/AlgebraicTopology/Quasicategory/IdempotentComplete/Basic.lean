/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.CategoryTheory.Idempotents.Walking
import TauCeti.AlgebraicTopology.Quasicategory.CategoricalFibration.Core

/-!
# Idempotent complete quasicategories

An idempotent of a quasicategory `X` is homotopy coherent: it is a map to `X` from the nerve of the
walking idempotent, not only an edge `e` with `e ≫ e` homotopic to `e`. It splits when it extends to
the nerve of the Karoubi envelope of the walking idempotent, which is the walking split idempotent.
The quasicategory `X` is idempotent complete when every idempotent splits
(`SSet.IsIdempotentComplete`).

The definition asks for a strict extension. An extension up to equivalence is enough, since
restriction of functors along a monomorphism is a categorical fibration. So idempotent completeness
passes to retracts up to equivalence, it is invariant under categorical equivalences, and for the
nerve of a category it is the idempotent completeness of the category.

## Main declarations

* `SSet.IsIdempotentComplete`: idempotent complete simplicial sets, used for quasicategories.
* `CategoryTheory.Retract.isIdempotentComplete`: a retract of an idempotent complete simplicial set
  is idempotent complete.
* `SSet.QCat.isIdempotentComplete_iff_nonempty_iso`: an extension up to equivalence is enough.
* `SSet.QCat.IsCategoricalEquivalence.isIdempotentComplete_iff`: invariance under categorical
  equivalences.
* `SSet.isIdempotentComplete_nerve_iff`: the nerve of a category is idempotent complete exactly when
  the category is.

## References

* J. Lurie, *Higher Topos Theory*, §4.4.5.
-/

public section

universe u

open CategoryTheory Idempotents Simplicial

namespace SSet

/-- A simplicial set `X`, usually a quasicategory, is *idempotent complete* when every
homotopy-coherent idempotent of `X`, that is every map to `X` from the nerve of the walking
idempotent, extends to the nerve of the walking split idempotent. The walking split idempotent is
the Karoubi envelope of the walking idempotent. -/
@[mk_iff]
class IsIdempotentComplete (X : SSet.{u}) : Prop where
  /-- Every homotopy-coherent idempotent splits. -/
  exists_nerveMap_toKaroubi_comp_eq (F : nerve WalkingIdempotent.{u} ⟶ X) :
    ∃ G : nerve (Karoubi WalkingIdempotent.{u}) ⟶ X, nerveMap (toKaroubi _) ≫ G = F

/-- A retract of an idempotent complete simplicial set is idempotent complete. For retracts up to
equivalence of quasicategories, see `SSet.QCat.isIdempotentComplete_of_iso_id`. -/
theorem _root_.CategoryTheory.Retract.isIdempotentComplete {X Y : SSet.{u}} (h : Retract X Y)
    [Y.IsIdempotentComplete] : X.IsIdempotentComplete where
  exists_nerveMap_toKaroubi_comp_eq F := by
    obtain ⟨G, hG⟩ := IsIdempotentComplete.exists_nerveMap_toKaroubi_comp_eq (F ≫ h.i)
    exact ⟨G ≫ h.r, by rw [reassoc_of% hG, h.retract, Category.comp_id]⟩

/-- The nerve of the inclusion of a category into its Karoubi envelope is a monomorphism. -/
instance mono_nerveMap_toKaroubi (C : Type u) [Category.{u} C] : Mono (nerveMap (toKaroubi C)) :=
  (toKaroubi C).mono_nerveMap fun _ _ h ↦ congrArg Karoubi.X h

namespace QCat

/-- **Splittings up to equivalence are enough.** A quasicategory is idempotent complete exactly when
every homotopy-coherent idempotent extends, up to equivalence, to the walking split idempotent. -/
theorem isIdempotentComplete_iff_nonempty_iso {X : QCat.{u}} :
    X.obj.IsIdempotentComplete ↔
      ∀ F : (⟨nerve WalkingIdempotent.{u}, inferInstance⟩ : QCat.{u}) ⟶ X,
        ∃ G : (⟨nerve (Karoubi WalkingIdempotent.{u}), inferInstance⟩ : QCat.{u}) ⟶ X,
          Nonempty (ObjectProperty.homMk (nerveMap (toKaroubi _)) ≫ G ≅ F) := by
  refine ⟨fun h F ↦ ?_, fun h ↦ ⟨fun F ↦ ?_⟩⟩
  · obtain ⟨G, hG⟩ := h.exists_nerveMap_toKaroubi_comp_eq F.hom
    exact ⟨ObjectProperty.homMk G, ⟨eqToIso (ObjectProperty.hom_ext _ hG)⟩⟩
  · obtain ⟨G, ⟨α⟩⟩ := h (ObjectProperty.homMk F)
    obtain ⟨e, he, -⟩ := exists_isEquivalence_of_iso α
    obtain ⟨G', -, -, hG'⟩ := exists_comp_eq_of_isEquivalence (nerveMap (toKaroubi _)) G.hom e he
    exact ⟨G', hG'⟩

/-- A retract, up to equivalence, of an idempotent complete quasicategory is idempotent
complete. -/
theorem isIdempotentComplete_of_iso_id {X Y : QCat.{u}} (s : Y ⟶ X) (r : X ⟶ Y) (e : s ≫ r ≅ 𝟙 Y)
    [X.obj.IsIdempotentComplete] : Y.obj.IsIdempotentComplete := by
  refine isIdempotentComplete_iff_nonempty_iso.2 fun F ↦ ?_
  obtain ⟨G, ⟨α⟩⟩ := isIdempotentComplete_iff_nonempty_iso.1 ‹X.obj.IsIdempotentComplete› (F ≫ s)
  exact ⟨G ≫ r, ⟨(Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso α r ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso F e ≪≫ Bicategory.rightUnitor F⟩⟩

/-- **Idempotent completeness is invariant under categorical equivalences.** -/
theorem IsCategoricalEquivalence.isIdempotentComplete_iff {X Y : QCat.{u}} {f : X ⟶ Y}
    (hf : IsCategoricalEquivalence f) :
    X.obj.IsIdempotentComplete ↔ Y.obj.IsIdempotentComplete := by
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  exact ⟨fun _ ↦ isIdempotentComplete_of_iso_id e.inv e.hom e.counit,
    fun _ ↦ isIdempotentComplete_of_iso_id e.hom e.inv e.unit.symm⟩

end QCat

/-- **The nerve of a category is idempotent complete exactly when the category is.** -/
@[simp]
theorem isIdempotentComplete_nerve_iff {C : Type u} [Category.{u} C] :
    (nerve C).IsIdempotentComplete ↔ CategoryTheory.IsIdempotentComplete C := by
  rw [isIdempotentComplete_iff_forall_walkingIdempotent.{u}]
  refine ⟨fun h F ↦ ?_, fun h ↦
    (QCat.isIdempotentComplete_iff_nonempty_iso (X := ⟨nerve C, inferInstance⟩)).2 fun F ↦ ?_⟩
  · obtain ⟨G, hG⟩ := h.exists_nerveMap_toKaroubi_comp_eq (nerveMap F)
    obtain ⟨G, rfl⟩ := nerveFunctor.{u, u}.map_surjective
      (X := Cat.of (Karoubi WalkingIdempotent.{u})) (Y := Cat.of C) G
    rw [nerveFunctor_map, ← Functor.nerveMap_comp] at hG
    exact ⟨G.toFunctor, ⟨eqToIso (TauCeti.nerveMap_injective hG)⟩⟩
  · obtain ⟨F', hF⟩ := nerveFunctor.{u, u}.map_surjective
      (X := Cat.of WalkingIdempotent.{u}) (Y := Cat.of C) F.hom
    obtain ⟨G, ⟨α⟩⟩ := h F'.toFunctor
    rw [nerveFunctor_map] at hF
    exact ⟨ObjectProperty.homMk (nerveMap G),
      ⟨eqToIso (ObjectProperty.hom_ext _ (Functor.nerveMap_comp _ _).symm) ≪≫ α.nerveMap ≪≫
        eqToIso (ObjectProperty.hom_ext _ hF)⟩⟩

/-- The nerve of an idempotent complete category is idempotent complete. -/
instance isIdempotentComplete_nerve {C : Type u} [Category.{u} C]
    [CategoryTheory.IsIdempotentComplete C] : (nerve C).IsIdempotentComplete :=
  isIdempotentComplete_nerve_iff.2 inferInstance

end SSet

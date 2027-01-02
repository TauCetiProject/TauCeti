/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Small

/-!
# Smallness properties of inserters

The projection from an inserter is faithful, so local smallness passes from its codomain to the
inserter. Small and essentially small classes of underlying objects likewise lift to their inverse
images in the inserter when the target category is locally small; in particular the inserter is
essentially small when `K` is. The two instances for classes of objects are modelled on Joël Riou's
instances for comma categories in `Mathlib/CategoryTheory/ObjectProperty/Comma.lean`.
-/

public section

namespace CategoryTheory.Inserter

universe w v₁ v₂ u₁ u₂

variable {K : Type u₁} {L : Type u₂} [Category.{v₁} K] [Category.{v₂} L]
  {F G : K ⥤ L}

/-- The inserter is locally small if `K` is, since its projection to `K` is faithful. -/
instance locallySmall_inserter [LocallySmall.{w} K] : LocallySmall.{w} (Inserter F G) :=
  locallySmall_of_faithful (Inserter.proj F G)

/-- If `P` is a small class of objects of `K` and `L` is locally small, then the objects of the
inserter with underlying object in `P` form a small class. -/
instance small_inverseImage_proj (P : ObjectProperty K) [ObjectProperty.Small.{w} P]
    [LocallySmall.{w} L] :
    ObjectProperty.Small.{w} (P.inverseImage (Inserter.proj F G)) :=
  small_of_surjective
    (α := Σ X : Subtype P, F.obj X.val ⟶ G.obj X.val)
    (f := fun ⟨X, f⟩ ↦ ⟨Inserter.mk (obj := X.val) f, X.property⟩)
    (fun E ↦ ⟨⟨⟨E.val.obj, E.property⟩, E.val.hom⟩, rfl⟩)

/-- If `P` is an essentially small class of objects of `K` and `L` is locally small, then the
objects of the inserter with underlying object in `P` form an essentially small class. -/
instance essentiallySmall_inverseImage_proj (P : ObjectProperty K)
    [ObjectProperty.EssentiallySmall.{w} P]
    [LocallySmall.{w} L] :
    ObjectProperty.EssentiallySmall.{w} (P.inverseImage (Inserter.proj F G)) := by
  obtain ⟨Q, _, -, hQ'⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} P
  refine ⟨Q.inverseImage (Inserter.proj F G), inferInstance, fun E hE ↦ ?_⟩
  obtain ⟨X, hX, ⟨e⟩⟩ := hQ' E.obj hE
  exact ⟨Inserter.mk (obj := X) (F.map e.inv ≫ E.hom ≫ G.map e.hom),
    hX, ⟨Inserter.mkIso e⟩⟩

/-- The inserter of two functors from an essentially small category to a locally small one is
essentially small. -/
instance essentiallySmall_inserter [EssentiallySmall.{w} K] [LocallySmall.{w} L] :
    EssentiallySmall.{w} (Inserter F G) :=
  (essentiallySmall_iff_objectPropertyEssentiallySmall_top _).2 <|
    .of_le (Q := (⊤ : ObjectProperty K).inverseImage (Inserter.proj F G)) fun _ _ ↦ trivial

end CategoryTheory.Inserter

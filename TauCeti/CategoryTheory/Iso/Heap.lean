/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.Algebra.Heap.Translation

/-!
# The heap of isomorphisms between two objects

The isomorphisms between two objects `X` and `Y` of a category form a heap, with operation
`heap f g h = f ∘ g⁻¹ ∘ h`. No isomorphism is distinguished, and the heap is empty when `X` and
`Y` are not isomorphic.

When `X` and `Y` are isomorphic, the left translation group of this heap is `Aut Y`: the class of
a pair `(f, g)` corresponds to `f ∘ g⁻¹`, and an automorphism of `Y` acts by composition after an
isomorphism. The inverse `f ↦ f⁻¹` identifies the opposite heap with the heap of isomorphisms from
`Y` to `X`, so the right translation group is `Aut X`. A chosen isomorphism `e` identifies the
pointed group at `e` with `Aut Y` by `f ↦ f ∘ e⁻¹`. A functor induces a map of heaps.

The tensor isomorphisms between two fibre functors are an example, for a category of monoidal
functors.

## Main declarations

* the instance `Heap (X ≅ Y)`, with `CategoryTheory.Iso.heap_def`;
* `CategoryTheory.Functor.mapIsoHeapHom`: the map of heaps induced by a functor;
* `CategoryTheory.Iso.symmHeapHom`: the inverse, as a map out of the opposite heap;
* `CategoryTheory.Iso.translationEquivAut`: the left translation group of `X ≅ Y` is `Aut Y`;
* `CategoryTheory.Iso.pointedGroupEquivAut`: the pointed group at `e : X ≅ Y` is `Aut Y`.

## References

* A. Huber and S. Müller-Stach, *On the relation between Nori motives and Kontsevich periods*,
  Appendix A.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open TauCeti TauCeti.Heap MulOpposite

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {X Y : C}

namespace Iso

/-- The isomorphisms between two objects form a heap, with operation `f ∘ g⁻¹ ∘ h`. -/
instance : Heap (X ≅ Y) where
  heap f g h := h ≪≫ g.symm ≪≫ f
  heap_assoc f g h k l := by ext; simp
  heap_self_left f g := by ext; simp
  heap_self_right f g := by ext; simp

/-- The heap operation on isomorphisms is `f ∘ g⁻¹ ∘ h`. -/
theorem heap_def (f g h : X ≅ Y) : heap f g h = h ≪≫ g.symm ≪≫ f :=
  (rfl)

@[simp]
theorem heap_hom (f g h : X ≅ Y) : (heap f g h).hom = h.hom ≫ g.inv ≫ f.hom :=
  (rfl)

@[simp]
theorem heap_inv (f g h : X ≅ Y) : (heap f g h).inv = f.inv ≫ g.hom ≫ h.inv := by
  simp [heap_def]

/-- Inversion is a map of heaps from the opposite heap of `X ≅ Y` to `Y ≅ X`. -/
def symmHeapHom (X Y : C) : HeapHom (X ≅ Y)ᵐᵒᵖ (Y ≅ X) where
  toFun f := (MulOpposite.unop f).symm
  map_heap' f g h := by ext; simp

@[simp]
theorem symmHeapHom_apply (f : (X ≅ Y)ᵐᵒᵖ) : symmHeapHom X Y f = (MulOpposite.unop f).symm :=
  (rfl)

end Iso

/-- A functor induces a map of heaps on isomorphisms. -/
def Functor.mapIsoHeapHom (F : C ⥤ D) (X Y : C) : HeapHom (X ≅ Y) (F.obj X ≅ F.obj Y) where
  toFun := F.mapIso
  map_heap' f g h := by ext; simp

@[simp]
theorem Functor.mapIsoHeapHom_apply (F : C ⥤ D) (f : X ≅ Y) :
    F.mapIsoHeapHom X Y f = F.mapIso f :=
  (rfl)

namespace Iso

section Translation

variable [Nonempty (X ≅ Y)]

/-- The left translation group of the heap of isomorphisms from `X` to `Y` is `Aut Y`: the class of
the pair `(f, g)` corresponds to `f ∘ g⁻¹`. -/
noncomputable def translationEquivAut : Translation (X ≅ Y) ≃* Aut Y where
  toFun := Translation.lift (fun f g ↦ .of (g.symm ≪≫ f)) fun f g h ↦ by ext; simp
  invFun α := Translation.mk (Classical.arbitrary (X ≅ Y) ≪≫ α.asIso) (Classical.arbitrary _)
  left_inv t := by
    induction t using Translation.ind with
    | mk f g =>
      rw [Translation.lift_mk, Translation.mk_eq_mk_iff]
      ext; simp
  right_inv α := by
    rw [Translation.lift_mk]
    ext; simp
  map_mul' s t := by
    induction s using Translation.ind
    induction t using Translation.ind
    rw [Translation.mk_mul_mk, Translation.lift_mk, Translation.lift_mk, Translation.lift_mk]
    ext; simp

@[simp]
theorem translationEquivAut_mk (f g : X ≅ Y) :
    translationEquivAut (Translation.mk f g) = .of (g.symm ≪≫ f) :=
  Translation.lift_mk _ _ _ _

/-- The inverse of the identification with `Aut Y` can be computed with any isomorphism `g`. -/
theorem translationEquivAut_symm_apply (g : X ≅ Y) (α : Aut Y) :
    translationEquivAut.symm α = Translation.mk (g ≪≫ α.asIso) g := by
  rw [MulEquiv.symm_apply_eq, translationEquivAut_mk]
  ext; simp

/-- A left translation acts by composition with the corresponding automorphism of `Y`. -/
theorem translation_smul (t : Translation (X ≅ Y)) (f : X ≅ Y) :
    t • f = f ≪≫ (translationEquivAut t).asIso := by
  induction t using Translation.ind
  ext; simp

end Translation

/-- The pointed group at an isomorphism `e : X ≅ Y` is `Aut Y`, by `f ↦ f ∘ e⁻¹`. -/
noncomputable def pointedGroupEquivAut (e : X ≅ Y) : PointedGroup e ≃* Aut Y :=
  have : Nonempty (X ≅ Y) := ⟨e⟩
  (pointedGroupEquivTranslation e).trans translationEquivAut

@[simp]
theorem pointedGroupEquivAut_apply (e : X ≅ Y) (f : PointedGroup e) :
    pointedGroupEquivAut e f = .of (e.symm ≪≫ f.ofPointedGroup) := by
  have : Nonempty (X ≅ Y) := ⟨e⟩
  simp [pointedGroupEquivAut]

@[simp]
theorem ofPointedGroup_pointedGroupEquivAut_symm (e : X ≅ Y) (α : Aut Y) :
    ((pointedGroupEquivAut e).symm α).ofPointedGroup = e ≪≫ α.asIso := by
  obtain ⟨f, rfl⟩ := (pointedGroupEquivAut e).surjective α
  rw [MulEquiv.symm_apply_apply, pointedGroupEquivAut_apply]
  ext; simp

end Iso

end CategoryTheory

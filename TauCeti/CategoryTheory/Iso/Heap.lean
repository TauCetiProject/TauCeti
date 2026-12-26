/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Heap.Translation
public import TauCeti.CategoryTheory.Aut.Torsor

/-!
# The heap of isomorphisms between two objects

The isomorphisms between two objects `X` and `Y` of a category form a heap, with operation
`heap f g h = f ∘ g⁻¹ ∘ h`. No isomorphism is distinguished, and the heap is empty when `X` and
`Y` are not isomorphic.

When `X` and `Y` are isomorphic, `X ≅ Y` is a torsor under `Aut Y`, which acts by composition after
an isomorphism (`CategoryTheory.Aut.instTorsorIso`). The left translation group of the heap is
`Aut Y` with this action: the class of a pair `(f, g)` corresponds to `f /ₛ g = f ∘ g⁻¹`. The
inverse `f ↦ f⁻¹` identifies the opposite heap with the heap of isomorphisms from `Y` to `X`, so
the right translation group is `Aut X`: the class of `(f, g)` corresponds to `f⁻¹ ∘ g`, and an
automorphism of `X` acts by composition with its inverse before an isomorphism. A chosen
isomorphism `e` identifies the pointed group at `e` with `Aut Y` by `f ↦ f /ₛ e`. A functor induces
a map of heaps.

The tensor isomorphisms between two fibre functors are an example, for a category of monoidal
functors.

## Main declarations

* the instance `Heap (X ≅ Y)`, with `CategoryTheory.Iso.heap_def`; in terms of the action
  of `Aut Y` it is `heap f g h = (f /ₛ g) • h` (`CategoryTheory.Iso.heap_eq_sdiv_smul`);
* `CategoryTheory.Functor.mapIsoHeapHom`: the map of heaps induced by a functor;
* `CategoryTheory.Iso.symmHeapHom`: the inverse, as a map out of the opposite heap; it is
  bijective (`CategoryTheory.Iso.symmHeapHom_bijective`);
* `CategoryTheory.Iso.translationEquivAut`: if `X ≅ Y` is nonempty, its left translation group is
  `Aut Y`;
* `CategoryTheory.Iso.rightTranslationEquivAut`: if `X ≅ Y` is nonempty, its right translation
  group, the left translation group of the opposite heap, is `Aut X`;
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

/-- The morphism underlying `heap f g h` is `h`, then `g⁻¹`, then `f`. -/
@[simp]
theorem heap_hom (f g h : X ≅ Y) : (heap f g h).hom = h.hom ≫ g.inv ≫ f.hom :=
  (rfl)

/-- The inverse of `heap f g h` is `f⁻¹`, then `g`, then `h⁻¹`. -/
@[simp]
theorem heap_inv (f g h : X ≅ Y) : (heap f g h).inv = f.inv ≫ g.hom ≫ h.inv := by
  simp [heap_def]

/-- The heap operation is the translation of `h` by the automorphism `f /ₛ g` of `Y`. -/
theorem heap_eq_sdiv_smul (f g h : X ≅ Y) : heap f g h = (f /ₛ g : Aut Y) • h := by
  ext; simp

/-- Inversion is a map of heaps from the opposite heap of `X ≅ Y` to `Y ≅ X`. -/
def symmHeapHom (X Y : C) : HeapHom (X ≅ Y)ᵐᵒᵖ (Y ≅ X) where
  toFun f := (MulOpposite.unop f).symm
  map_heap' f g h := by ext; simp

/-- The map `symmHeapHom` sends an isomorphism to its inverse. -/
@[simp]
theorem symmHeapHom_apply (f : (X ≅ Y)ᵐᵒᵖ) : symmHeapHom X Y f = (MulOpposite.unop f).symm :=
  (rfl)

/-- Inversion identifies the opposite heap of `X ≅ Y` with the heap `Y ≅ X`. -/
theorem symmHeapHom_bijective : Function.Bijective (symmHeapHom X Y) :=
  Iso.symm_bijective.comp MulOpposite.unop_bijective

end Iso

/-- A functor induces a map of heaps on isomorphisms. -/
def Functor.mapIsoHeapHom (F : C ⥤ D) (X Y : C) : HeapHom (X ≅ Y) (F.obj X ≅ F.obj Y) where
  toFun := F.mapIso
  map_heap' f g h := by ext; simp

/-- The map of heaps induced by `F` is `F.mapIso`. -/
@[simp]
theorem Functor.mapIsoHeapHom_apply (F : C ⥤ D) (f : X ≅ Y) :
    F.mapIsoHeapHom X Y f = F.mapIso f :=
  (rfl)

namespace Iso

section Translation

variable [Nonempty (X ≅ Y)]

/-- The left translation group of the heap of isomorphisms from `X` to `Y` is `Aut Y`: the class of
the pair `(f, g)` corresponds to `f /ₛ g = f ∘ g⁻¹`. -/
noncomputable def translationEquivAut : Translation (X ≅ Y) ≃* Aut Y where
  toFun := Translation.lift (fun f g ↦ f /ₛ g) fun f g h ↦ by
    rw [heap_eq_sdiv_smul, Aut.smul_sdiv_iso]
  invFun α := Translation.mk (α • Classical.arbitrary (X ≅ Y)) (Classical.arbitrary _)
  left_inv t := by
    induction t using Translation.ind with
    | mk f g => simp only [Translation.lift_mk, ← heap_eq_sdiv_smul, Translation.mk_heap]
  right_inv α := by rw [Translation.lift_mk, Aut.smul_sdiv_iso]
  map_mul' s t := by
    induction s using Translation.ind
    induction t using Translation.ind
    simp only [Translation.mk_mul_mk, Translation.lift_mk, heap_eq_sdiv_smul, smul_sdiv_assoc]

/-- The class of `(f, g)` corresponds to the automorphism `f /ₛ g` of `Y`. -/
@[simp]
theorem translationEquivAut_mk (f g : X ≅ Y) :
    translationEquivAut (Translation.mk f g) = f /ₛ g :=
  Translation.lift_mk _ _ _ _

/-- The inverse of the identification with `Aut Y` can be computed with any isomorphism `g`. -/
theorem translationEquivAut_symm_apply (g : X ≅ Y) (α : Aut Y) :
    translationEquivAut.symm α = Translation.mk (α • g) g := by
  rw [MulEquiv.symm_apply_eq, translationEquivAut_mk, Aut.smul_sdiv_iso]

/-- A left translation acts as the corresponding automorphism of `Y`, by composition after an
isomorphism. -/
theorem translation_smul (t : Translation (X ≅ Y)) (f : X ≅ Y) :
    t • f = translationEquivAut t • f := by
  rw [Translation.smul_eq_iff_eq_mk, ← translationEquivAut_symm_apply, MulEquiv.symm_apply_apply]

/-- The right translation group of the heap of isomorphisms from `X` to `Y`, that is, the left
translation group of the opposite heap, is `Aut X`: the class of the pair `(f, g)` corresponds to
`f⁻¹ ∘ g`. -/
noncomputable def rightTranslationEquivAut : Translation (X ≅ Y)ᵐᵒᵖ ≃* Aut X :=
  have : Nonempty (Y ≅ X) := .map Iso.symm ‹_›
  have : Nonempty (X ≅ Y)ᵐᵒᵖ := .map op ‹_›
  .ofBijective ((translationEquivAut (X := Y) (Y := X)).toMonoidHom.comp
      (Translation.map (symmHeapHom X Y))) <| by
    refine translationEquivAut.bijective.comp ⟨fun s t h ↦ ?_, fun t ↦ ?_⟩
    · induction s using Translation.ind
      induction t using Translation.ind
      rw [Translation.map_mk, Translation.map_mk, Translation.mk_eq_mk_iff,
        ← HeapHom.map_heap] at h
      exact Translation.mk_eq_mk_iff.mpr (symmHeapHom_bijective.injective h)
    · induction t using Translation.ind with
      | mk f g => exact ⟨Translation.mk (op f.symm) (op g.symm), by simp⟩

/-- The class of `(op f, op g)` corresponds to the automorphism `f⁻¹ ∘ g` of `X`. -/
@[simp]
theorem rightTranslationEquivAut_mk (f g : X ≅ Y) :
    rightTranslationEquivAut (Translation.mk (op f) (op g)) = .of (g ≪≫ f.symm) := by
  have : Nonempty (Y ≅ X) := ⟨f.symm⟩
  have : Nonempty (X ≅ Y)ᵐᵒᵖ := ⟨op f⟩
  ext; simp [rightTranslationEquivAut]

/-- The inverse of the identification with `Aut X` can be computed with any isomorphism `g`. -/
theorem rightTranslationEquivAut_symm_apply (g : X ≅ Y) (α : Aut X) :
    rightTranslationEquivAut.symm α = Translation.mk (op (op α⁻¹ • g)) (op g) := by
  rw [MulEquiv.symm_apply_eq, rightTranslationEquivAut_mk]
  simp

/-- A right translation acts by composition with the inverse of the corresponding automorphism of
`X` before an isomorphism. -/
theorem rightTranslation_smul (t : Translation (X ≅ Y)ᵐᵒᵖ) (f : X ≅ Y) :
    t • op f = op (op (rightTranslationEquivAut t)⁻¹ • f) := by
  rw [Translation.smul_eq_iff_eq_mk, ← rightTranslationEquivAut_symm_apply,
    MulEquiv.symm_apply_apply]

end Translation

/-- The pointed group at an isomorphism `e : X ≅ Y` is `Aut Y`, by `f ↦ f /ₛ e = f ∘ e⁻¹`. -/
noncomputable def pointedGroupEquivAut (e : X ≅ Y) : PointedGroup e ≃* Aut Y :=
  have : Nonempty (X ≅ Y) := ⟨e⟩
  (pointedGroupEquivTranslation e).trans translationEquivAut

/-- The automorphism of `Y` that corresponds to `f` is `f /ₛ e`. -/
@[simp]
theorem pointedGroupEquivAut_apply (e : X ≅ Y) (f : PointedGroup e) :
    pointedGroupEquivAut e f = f.ofPointedGroup /ₛ e := by
  have : Nonempty (X ≅ Y) := ⟨e⟩
  simp [pointedGroupEquivAut]

/-- The point that corresponds to an automorphism `α` of `Y` is `α • e`. -/
@[simp]
theorem ofPointedGroup_pointedGroupEquivAut_symm (e : X ≅ Y) (α : Aut Y) :
    ((pointedGroupEquivAut e).symm α).ofPointedGroup = α • e := by
  have : Nonempty (X ≅ Y) := ⟨e⟩
  simp [pointedGroupEquivAut, translation_smul]

end Iso

end CategoryTheory

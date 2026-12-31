/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Opposites

/-!
# Heaps and their pointed groups

A heap is a type with a ternary operation `heap x y z`, which in a group is `x * y⁻¹ * z`. It is
a group that has forgotten its identity element. The empty type is a heap, and so is the set of
isomorphisms between two isomorphic objects, which contains no preferred element. Heaps are the
point-free form of torsors: the tensor isomorphisms between two fibre functors form a heap before
any of them is chosen.

The axioms are para-associativity `heap (heap x y z) u v = heap x y (heap z u v)` and the
Mal'cev identities `heap x x y = y` and `heap x y y = x`. The middle para-associativity
`heap x (heap u z y) v = heap x y (heap z u v)`, often listed among the axioms, follows from
these (`TauCeti.Heap.heap_heap_middle`).

A chosen point `e` makes a heap a group, with product `heap x e y`, unit `e` and inverse
`heap e x e`, and this group recovers the heap as `x * y⁻¹ * z`. Changing the point from `e` to
`f` gives the group isomorphism `x ↦ heap x e f`, and these isomorphisms compose:
`heap (heap x e f) f g = heap x e g`.

## Main definitions

* `TauCeti.Heap`: a ternary operation satisfying para-associativity and the Mal'cev identities.
* `TauCeti.HeapHom`: maps preserving the ternary operation.
* `TauCeti.Heap.ofGroup`: the heap `x * y⁻¹ * z` of a group.
* `TauCeti.Heap.PointedGroup e`: the heap with the group structure determined by the point `e`.
* `TauCeti.Heap.pointedGroupEquiv e f`: the change-of-point isomorphism.
* The opposite heap on `αᵐᵒᵖ`, with `heap x y z` given by `heap z y x` in `α`.

## Main results

* `TauCeti.Heap.heap_heap_middle`: the middle para-associativity.
* `TauCeti.Heap.toPointedGroup_heap`: the pointed group recovers the heap.
* `TauCeti.Heap.pointedGroupEquiv_trans`: change-of-point isomorphisms compose.

## References

* R. Baer, *Zur Einführung des Scharbegriffs*, J. Reine Angew. Math. 160 (1929), 199–207.
* A. Huber and S. Müller-Stach, *On the relation between Nori motives and Kontsevich periods*,
  Appendix A.
-/

public section

namespace TauCeti

universe u

/-- A heap: a ternary operation `heap x y z`, to be thought of as `x * y⁻¹ * z`, which is
para-associative and satisfies the Mal'cev identities. The empty type is allowed. -/
@[ext]
class Heap (α : Type u) where
  /-- The ternary operation of a heap; in a group it is `x * y⁻¹ * z`. -/
  heap : α → α → α → α
  /-- Para-associativity. -/
  heap_assoc (x y z u v : α) : heap (heap x y z) u v = heap x y (heap z u v)
  /-- The left Mal'cev identity. -/
  heap_self_left (x y : α) : heap x x y = y
  /-- The right Mal'cev identity. -/
  heap_self_right (x y : α) : heap x y y = x

namespace Heap

attribute [simp] heap_assoc heap_self_left heap_self_right

variable {α β γ : Type*}

section Heap

variable [Heap α]

/-- Cancellation of a repeated middle variable in a right-nested heap operation. -/
@[simp]
theorem heap_heap_cancel (x y z w : α) : heap x y (heap y z w) = heap x z w := by
  rw [← heap_assoc, heap_self_right]

/-- The middle para-associativity, a consequence of the other heap axioms. -/
@[simp]
theorem heap_heap_middle (x y z u v : α) : heap x (heap u z y) v = heap x y (heap z u v) := by
  have h : heap (heap u z y) y (heap z u v) = v := by simp
  rw [← heap_heap_cancel x (heap u z y) y, h]

/-- The translation `z ↦ heap x y z` is injective. -/
theorem heap_right_injective (x y : α) : Function.Injective (heap x y) := fun z w h => by
  simpa using congrArg (heap y x) h

/-- The translation `x ↦ heap x y z` is injective. -/
theorem heap_left_injective (y z : α) : Function.Injective fun x => heap x y z := fun x w h => by
  simpa using congrArg (fun t => heap t z y) h

end Heap

/-- The heap of a group, with `heap x y z = x * y⁻¹ * z`. This is not an instance, so that the
heap of `Gᵐᵒᵖ` is not ambiguous. -/
abbrev ofGroup (G : Type*) [Group G] : Heap G where
  heap x y z := x * y⁻¹ * z
  heap_assoc x y z u v := by simp only [mul_assoc]
  heap_self_left x y := by simp
  heap_self_right x y := by simp

/-- The heap operation of a group is `x * y⁻¹ * z`. -/
theorem ofGroup_heap {G : Type*} [Group G] (x y z : G) :
    @heap G (ofGroup G) x y z = x * y⁻¹ * z :=
  (rfl)

section Opposite

variable [Heap α]

open MulOpposite

/-- The opposite heap, with the order of the three arguments reversed. It is the heap whose
left translations are the right translations of `α`. -/
instance : Heap αᵐᵒᵖ where
  heap x y z := op (heap (unop z) (unop y) (unop x))
  heap_assoc x y z u v := by simp
  heap_self_left x y := by simp
  heap_self_right x y := by simp

@[simp]
theorem op_heap (x y z : α) : op (heap x y z) = heap (op z) (op y) (op x) :=
  (rfl)

@[simp]
theorem unop_heap (x y z : αᵐᵒᵖ) : unop (heap x y z) = heap (unop z) (unop y) (unop x) :=
  (rfl)

end Opposite

/-- The heap `α` with a chosen point `e`, as a separate type carrying the group structure in
which `e` is the unit. -/
@[ext]
structure PointedGroup (e : α) where
  /-- The element of the pointed group given by an element of the heap. -/
  toPointedGroup ::
  /-- The element of the heap underlying an element of the pointed group. -/
  ofPointedGroup : α

namespace PointedGroup

variable {e : α}

@[simp]
theorem ofPointedGroup_toPointedGroup (x : α) :
    (toPointedGroup x : PointedGroup e).ofPointedGroup = x :=
  (rfl)

@[simp]
theorem toPointedGroup_ofPointedGroup (x : PointedGroup e) : toPointedGroup x.ofPointedGroup = x :=
  (rfl)

/-- Distinct elements of the heap give distinct elements of the pointed group. -/
theorem toPointedGroup_injective : Function.Injective (toPointedGroup : α → PointedGroup e) :=
  fun _ _ h => congrArg ofPointedGroup h

/-- The identification of the pointed group with the underlying heap. -/
def equiv (e : α) : PointedGroup e ≃ α where
  toFun := ofPointedGroup
  invFun := toPointedGroup
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equiv_apply (x : PointedGroup e) : equiv e x = x.ofPointedGroup :=
  (rfl)

@[simp]
theorem equiv_symm_apply (x : α) : (equiv e).symm x = toPointedGroup x :=
  (rfl)

instance : One (PointedGroup e) := ⟨toPointedGroup e⟩

@[simp]
theorem ofPointedGroup_one : (1 : PointedGroup e).ofPointedGroup = e :=
  (rfl)

variable [Heap α]

instance : Mul (PointedGroup e) :=
  ⟨fun x y => toPointedGroup (heap x.ofPointedGroup e y.ofPointedGroup)⟩

instance : Inv (PointedGroup e) := ⟨fun x => toPointedGroup (heap e x.ofPointedGroup e)⟩

@[simp]
theorem ofPointedGroup_mul (x y : PointedGroup e) :
    (x * y).ofPointedGroup = heap x.ofPointedGroup e y.ofPointedGroup :=
  (rfl)

@[simp]
theorem ofPointedGroup_inv (x : PointedGroup e) :
    x⁻¹.ofPointedGroup = heap e x.ofPointedGroup e :=
  (rfl)

/-- The group of a pointed heap: `x * y = heap x e y`, with unit `e` and inverse `heap e x e`. -/
instance : Group (PointedGroup e) where
  mul_assoc x y z := by ext; simp
  one_mul x := by ext; simp
  mul_one x := by ext; simp
  inv_mul_cancel x := by ext; simp

/-- The pointed group recovers the heap: `heap x y z = x * y⁻¹ * z` for every choice of point. -/
theorem toPointedGroup_heap (x y z : α) :
    (toPointedGroup (heap x y z) : PointedGroup e) =
      toPointedGroup x * (toPointedGroup y)⁻¹ * toPointedGroup z := by
  ext; simp

end PointedGroup

open PointedGroup

section PointChange

variable [Heap α]

/-- Changing the chosen point from `e` to `f`: the group isomorphism `x ↦ heap x e f`. -/
def pointedGroupEquiv (e f : α) : PointedGroup e ≃* PointedGroup f where
  toFun x := toPointedGroup (heap x.ofPointedGroup e f)
  invFun x := toPointedGroup (heap x.ofPointedGroup f e)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp

@[simp]
theorem ofPointedGroup_pointedGroupEquiv (e f : α) (x : PointedGroup e) :
    (pointedGroupEquiv e f x).ofPointedGroup = heap x.ofPointedGroup e f :=
  (rfl)

@[simp]
theorem pointedGroupEquiv_symm (e f : α) :
    (pointedGroupEquiv e f).symm = pointedGroupEquiv f e :=
  (rfl)

@[simp]
theorem pointedGroupEquiv_self (e : α) : pointedGroupEquiv e e = MulEquiv.refl _ := by
  ext; simp

/-- The change-of-point isomorphisms satisfy the cocycle law
`heap (heap x e f) f g = heap x e g`. -/
@[simp]
theorem pointedGroupEquiv_trans (e f g : α) :
    (pointedGroupEquiv e f).trans (pointedGroupEquiv f g) = pointedGroupEquiv e g := by
  ext; simp

end PointChange

end Heap

/-- A map of heaps: a function preserving the ternary operation. -/
structure HeapHom (α β : Type*) [Heap α] [Heap β] where
  /-- The underlying function. -/
  toFun : α → β
  /-- The function preserves the heap operation. -/
  map_heap' (x y z : α) : toFun (Heap.heap x y z) = Heap.heap (toFun x) (toFun y) (toFun z)

namespace HeapHom

open Heap

variable {α β γ : Type*} [Heap α] [Heap β] [Heap γ]

instance : FunLike (HeapHom α β) α β where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk (f : α → β) (h) : ⇑(⟨f, h⟩ : HeapHom α β) = f :=
  (rfl)

@[simp]
theorem map_heap (f : HeapHom α β) (x y z : α) : f (heap x y z) = heap (f x) (f y) (f z) :=
  f.map_heap' x y z

@[ext]
theorem ext {f g : HeapHom α β} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

variable (α) in
/-- The identity map of a heap. -/
protected def id : HeapHom α α := ⟨id, fun _ _ _ => rfl⟩

@[simp]
theorem coe_id : ⇑(HeapHom.id α) = id :=
  (rfl)

/-- The composite of two maps of heaps. -/
def comp (g : HeapHom β γ) (f : HeapHom α β) : HeapHom α γ :=
  ⟨g ∘ f, fun x y z => by simp⟩

@[simp]
theorem coe_comp (g : HeapHom β γ) (f : HeapHom α β) : ⇑(g.comp f) = g ∘ f :=
  (rfl)

@[simp]
theorem id_comp (f : HeapHom α β) : (HeapHom.id β).comp f = f :=
  (rfl)

@[simp]
theorem comp_id (f : HeapHom α β) : f.comp (HeapHom.id α) = f :=
  (rfl)

end HeapHom

end TauCeti

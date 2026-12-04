/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.CategoryTheory.Yoneda

/-!
# Representations of subfunctors

This file records the compatibility of a representing equivalence with the underlying functor
when the represented presheaf is a subfunctor. A subfunctor equal to the range of a monomorphism
is isomorphic to its source (`CategoryTheory.Subfunctor.isoOfRangeEq`). For subfunctors of a
representable presheaf `yoneda.obj (op A)` on `Dᵒᵖ`, inclusion and equality are tested on the
points `A ⟶ B`, and membership in the range of `yoneda.map q.op` is factorization through `q`.
-/

public section

open CategoryTheory

universe u v w

namespace CategoryTheory.Subfunctor

/-- Mapping in a subfunctor sends an element to the image of its underlying value. -/
@[simp]
theorem toFunctor_map_val {C : Type u} [Category.{v} C] {F : C ⥤ Type w}
    (G : Subfunctor F) {X Y : C} (f : X ⟶ Y) (x : G.toFunctor.obj X) :
    (G.toFunctor.map f x).val = F.map f x.val := rfl

/-- If `F.map f x` lies in a subfunctor, so does `F.map (f ≫ g) x`. -/
theorem map_comp_mem {C : Type u} [Category.{v} C] {F : C ⥤ Type w} (G : Subfunctor F)
    {X Y Z : C} {x : F.obj X} {f : X ⟶ Y} (g : Y ⟶ Z) (h : F.map f x ∈ G.obj Y) :
    F.map (f ≫ g) x ∈ G.obj Z := by
  rw [F.map_comp, types_comp_apply]
  exact G.map g h

/-- Mapping the element `F.map f x` of a subfunctor along `g` gives `F.map (f ≫ g) x`. -/
theorem toFunctor_map_mk {C : Type u} [Category.{v} C] {F : C ⥤ Type w} (G : Subfunctor F)
    {X Y Z : C} {x : F.obj X} {f : X ⟶ Y} (g : Y ⟶ Z) (h : F.map f x ∈ G.obj Y) :
    G.toFunctor.map g ⟨F.map f x, h⟩ = ⟨F.map (f ≫ g) x, G.map_comp_mem g h⟩ :=
  Subtype.ext ((toFunctor_map_val G g _).trans (F.map_comp_apply f g x).symm)

section Range

variable {C : Type u} [Category.{v} C] {F F' : C ⥤ Type w}

/-- A subfunctor which is the range of a monomorphism is isomorphic to its source. -/
noncomputable def isoOfRangeEq (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    F' ≅ G.toFunctor :=
  asIso (toRange p) ≪≫
    { hom := homOfLe h.le
      inv := homOfLe h.ge
      hom_inv_id := by rw [← cancel_mono (range p).ι]; simp [homOfLe_ι]
      inv_hom_id := by rw [← cancel_mono G.ι]; simp [homOfLe_ι] }

/-- The isomorphism `isoOfRangeEq` is compatible with the inclusion of the subfunctor. -/
@[reassoc (attr := simp)]
theorem isoOfRangeEq_hom_ι (p : F' ⟶ F) [Mono p] {G : Subfunctor F} (h : range p = G) :
    (isoOfRangeEq p h).hom ≫ G.ι = p := by
  simp [isoOfRangeEq, homOfLe_ι, toRange_ι]

end Range

section Yoneda

variable {D : Type u} [Category.{v} D] {A : D}

/-- Subfunctors of `yoneda.obj (op A)` are compared on their points `A ⟶ B`. -/
theorem le_iff_forall_op_mem {G G' : Subfunctor (yoneda.obj (Opposite.op A))} :
    G ≤ G' ↔ ∀ (B : D) (φ : A ⟶ B),
      φ.op ∈ G.obj (Opposite.op (Opposite.op B)) → φ.op ∈ G'.obj (Opposite.op (Opposite.op B)) :=
  ⟨fun h _ _ hφ ↦ h _ hφ, fun h B φ hφ ↦ h B.unop.unop φ.unop hφ⟩

/-- Subfunctors of `yoneda.obj (op A)` are equal when they have the same points `A ⟶ B`. -/
theorem eq_iff_forall_op_mem {G G' : Subfunctor (yoneda.obj (Opposite.op A))} :
    G = G' ↔ ∀ (B : D) (φ : A ⟶ B),
      φ.op ∈ G.obj (Opposite.op (Opposite.op B)) ↔ φ.op ∈ G'.obj (Opposite.op (Opposite.op B)) := by
  simp only [le_antisymm_iff, le_iff_forall_op_mem]
  exact ⟨fun h B φ ↦ ⟨h.1 B φ, h.2 B φ⟩, fun h ↦ ⟨fun B φ ↦ (h B φ).1, fun B φ ↦ (h B φ).2⟩⟩

/-- A point `A ⟶ B` lies in the range of `yoneda.map q.op` exactly when it factors through
`q`. -/
theorem mem_range_yoneda_map_op_iff {A' : D} (q : A ⟶ A') {B : D} (φ : A ⟶ B) :
    φ.op ∈ (range (yoneda.map q.op)).obj (Opposite.op (Opposite.op B)) ↔
      ∃ ψ : A' ⟶ B, q ≫ ψ = φ := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ.unop, Quiver.Hom.op_inj hψ⟩, fun ⟨ψ, hψ⟩ ↦ ⟨ψ.op, ?_⟩⟩
  simp [← hψ]

/-- The action of `yoneda.obj (op A)` on a morphism, read on underlying arrows `A ⟶ B`. -/
theorem unop_yoneda_obj_op_map {B C : Dᵒᵖᵒᵖ} (i : B ⟶ C)
    (φ : (yoneda.obj (Opposite.op A)).obj B) :
    ((yoneda.obj (Opposite.op A)).map i φ).unop = φ.unop ≫ i.unop.unop := by
  simp only [yoneda_obj_map, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, unop_comp]

/-- On `yoneda.obj (op A)` over `Dᵒᵖ`, restricting the point `φ.op` along `ψ.op.op` gives
`(φ ≫ ψ).op`. -/
theorem yoneda_obj_op_map_op_op {B C : D} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (yoneda.obj (Opposite.op A)).map ψ.op.op φ.op = (φ ≫ ψ).op := by
  simp [yoneda_obj_map]

/-- A point `φ : A' ⟶ B` lies in the preimage of `G` along `yoneda.map ψ.op` exactly when
`ψ ≫ φ` lies in `G`. -/
theorem op_mem_preimage_yoneda_map_op_iff {A' : D} (ψ : A ⟶ A')
    (G : Subfunctor (yoneda.obj (Opposite.op A))) {B : D} (φ : A' ⟶ B) :
    φ.op ∈ (G.preimage (yoneda.map ψ.op)).obj (Opposite.op (Opposite.op B)) ↔
      (ψ ≫ φ).op ∈ G.obj (Opposite.op (Opposite.op B)) := by
  simp only [preimage_obj, Set.mem_preimage, yoneda_map_app, TypeCat.hom_ofHom,
    TypeCat.Fun.coe_mk, op_comp]

end Yoneda

end CategoryTheory.Subfunctor

namespace CategoryTheory.Functor.RepresentableBy

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type w} {G : Subfunctor F} {Y : C}

/-- The element classified by a composite in a represented subfunctor is the corresponding
restriction of the underlying element. -/
theorem homEquiv_comp_val (e : G.toFunctor.RepresentableBy Y) {X X' : C}
    (f : X ⟶ X') (g : X' ⟶ Y) :
    (e.homEquiv (f ≫ g)).val = F.map f.op (e.homEquiv g).val := by
  simpa only [Subfunctor.toFunctor_map_val] using congrArg Subtype.val (e.homEquiv_comp f g)

end CategoryTheory.Functor.RepresentableBy

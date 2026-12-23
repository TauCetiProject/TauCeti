/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import TauCeti.CategoryTheory.ComposableArrows.Basic

/-!
# Strings of composable arrows of the category of elements of a presheaf

For a presheaf `F : Cᵒᵖ ⥤ Type*`, an arrow of `F.Elementsᵒᵖ` from `(c, x)` to `(d, y)` is an arrow
`α : c ⟶ d` of `C` with `F(α) y = x`. So the source is determined by the target and the arrow of
`C`, and a string of `n` composable arrows of `F.Elementsᵒᵖ` is the same as a string
`c₀ ⟶ ⋯ ⟶ c_n` of `C` with an element of `F(c_n)`
(`CategoryTheory.Functor.Elements.composableArrowsOpEquiv`), naturally in `F`. In particular, for a
map of presheaves `α : F ⟶ G`, a string of `G.Elementsᵒᵖ` lifts to `F.Elementsᵒᵖ` as soon as its
last object does (`CategoryTheory.Functor.Elements.exists_mapComposableArrows_obj_eq`).
-/

public section

open Opposite

universe w v u

namespace CategoryTheory.Functor.Elements

variable {C : Type u} [Category.{v} C] {F G : Cᵒᵖ ⥤ Type w} {n : ℕ}

/-- The string of `F.Elementsᵒᵖ` with underlying string `d` of `C` whose last object is the element
`y`: its `i`-th object is the restriction of `y` along the composite of `d` from `i` to the end. -/
-- The objects must reduce, so that the maps have their stated sources and targets.
@[expose, simps]
def composableArrowsOpMk (d : ComposableArrows C n) (y : F.obj (op d.right)) :
    ComposableArrows F.Elementsᵒᵖ n where
  obj i := op (.mk (F.map (d.map (homOfLE (Fin.le_last i))).op y))
  map {i j} f := (homMk (d.map f).op (by
    dsimp only
    rw [← Functor.map_comp_apply, ← op_comp, ← d.map_comp]
    exact congr(F.map (d.map $(Subsingleton.elim _ _)).op y))).op
  map_id i := Quiver.Hom.unop_inj (hom_ext (by exact congrArg Quiver.Hom.op (d.map_id i)))
  map_comp f g := Quiver.Hom.unop_inj (hom_ext (by exact congrArg Quiver.Hom.op (d.map_comp f g)))

/-- A string of `F.Elementsᵒᵖ` is determined by its underlying string of `C` and its last
element. -/
lemma composableArrowsOpMk_right (s : ComposableArrows F.Elementsᵒᵖ n) :
    composableArrowsOpMk (((π F).leftOp.mapComposableArrows n).obj s) s.right.unop.val = s := by
  have h (i : Fin (n + 1)) : (composableArrowsOpMk (((π F).leftOp.mapComposableArrows n).obj s)
      s.right.unop.val).obj i = s.obj i :=
    unop_injective (congrArg Functor.Elements.mk
      (s.map (homOfLE (Fin.le_last i))).unop.map_val)
  refine CategoryTheory.Functor.ext h fun i j f ↦ Quiver.Hom.unop_inj (hom_ext ?_)
  simp only [composableArrowsOpMk_map, unop_comp, eqToHom_unop, comp_hom, eqToHom_hom]
  -- Both `eqToHom` are identities: the two strings have the same objects of `C` by definition.
  exact ((Category.comp_id (𝟙 _ ≫ (s.map f).unop.hom)).trans (Category.id_comp _)).symm

/-- The last element of the string with last element `y` is `y`. -/
lemma composableArrowsOpMk_right_unop (d : ComposableArrows C n) (y : F.obj (op d.right)) :
    (composableArrowsOpMk d y).right.unop = .mk y := by
  refine congrArg Functor.Elements.mk (?_ : F.map (d.map (homOfLE _)).op y = y)
  have h : d.map (homOfLE (Fin.le_last (Fin.last n))) = 𝟙 _ :=
    (congrArg d.map (Subsingleton.elim _ _)).trans (d.map_id _)
  rw [h]
  exact F.map_id_apply _ _

variable (F n) in
/-- A string of `n` composable arrows of `F.Elementsᵒᵖ` is a string `c₀ ⟶ ⋯ ⟶ c_n` of composable
arrows of `C` with an element of `F(c_n)`. -/
def composableArrowsOpEquiv :
    ComposableArrows F.Elementsᵒᵖ n ≃ Σ d : ComposableArrows C n, F.obj (op d.right) where
  toFun s := ⟨((π F).leftOp.mapComposableArrows n).obj s, s.right.unop.val⟩
  invFun p := composableArrowsOpMk p.1 p.2
  left_inv := composableArrowsOpMk_right
  right_inv p := Sigma.ext rfl (heq_of_eq
    (eq_of_heq (Functor.Elements.mk.inj (composableArrowsOpMk_right_unop p.1 p.2)).2))

@[simp]
lemma composableArrowsOpEquiv_apply (s : ComposableArrows F.Elementsᵒᵖ n) :
    composableArrowsOpEquiv F n s =
      ⟨((π F).leftOp.mapComposableArrows n).obj s, s.right.unop.val⟩ :=
  (rfl)

@[simp]
lemma composableArrowsOpEquiv_symm_apply (p : Σ d : ComposableArrows C n, F.obj (op d.right)) :
    (composableArrowsOpEquiv F n).symm p = composableArrowsOpMk p.1 p.2 :=
  (rfl)

/-- The description of the strings of `F.Elementsᵒᵖ` is natural in `F`: a map of presheaves keeps
the underlying string of `C` and acts on the last element. -/
lemma composableArrowsOpEquiv_mapComposableArrows_obj (α : F ⟶ G)
    (s : ComposableArrows F.Elementsᵒᵖ n) :
    composableArrowsOpEquiv G n ((α.mapElements.op.mapComposableArrows n).obj s) =
      Sigma.map id (fun d ↦ α.app (op d.right)) (composableArrowsOpEquiv F n s) :=
  (rfl)

/-- A map of presheaves sends the string with underlying string `d` and last element `y` to the
string with underlying string `d` and last element the image of `y`. -/
lemma mapComposableArrows_obj_composableArrowsOpMk (α : F ⟶ G) (d : ComposableArrows C n)
    (y : F.obj (op d.right)) :
    (α.mapElements.op.mapComposableArrows n).obj (composableArrowsOpMk d y) =
      composableArrowsOpMk d (α.app _ y) := by
  apply (composableArrowsOpEquiv G n).injective
  rw [composableArrowsOpEquiv_mapComposableArrows_obj, ← composableArrowsOpEquiv_symm_apply ⟨d, y⟩,
    Equiv.apply_symm_apply, ← composableArrowsOpEquiv_symm_apply ⟨d, _⟩, Equiv.apply_symm_apply]
  rfl

/-- For a map of presheaves `α : F ⟶ G`, a string of `G.Elementsᵒᵖ` whose last object is the image
of an element `x` of `F` is the image of a string of `F.Elementsᵒᵖ` with last object `x`. -/
lemma exists_mapComposableArrows_obj_eq (α : F ⟶ G) (t : ComposableArrows G.Elementsᵒᵖ n)
    (x : F.obj t.right.unop.obj) (hx : α.app _ x = t.right.unop.val) :
    ∃ s : ComposableArrows F.Elementsᵒᵖ n,
      (α.mapElements.op.mapComposableArrows n).obj s = t ∧ s.right.unop = .mk x := by
  refine ⟨composableArrowsOpMk (((π G).leftOp.mapComposableArrows n).obj t) x, ?_,
    composableArrowsOpMk_right_unop _ _⟩
  rw [mapComposableArrows_obj_composableArrowsOpMk]
  exact (congrArg _ hx).trans (composableArrowsOpMk_right t)

/-- A levelwise injective map of presheaves induces an injective map on the strings of the opposites
of the categories of elements. -/
lemma injective_mapComposableArrows_obj {α : F ⟶ G}
    (hα : ∀ X, Function.Injective (α.app X)) :
    Function.Injective (α.mapElements.op.mapComposableArrows n).obj := by
  intro s t h
  replace h := congrArg (composableArrowsOpEquiv G n) h
  rw [composableArrowsOpEquiv_mapComposableArrows_obj,
    composableArrowsOpEquiv_mapComposableArrows_obj] at h
  exact (composableArrowsOpEquiv F n).injective
    (Function.injective_id.sigma_map (fun d ↦ hα (op d.right)) h)

end CategoryTheory.Functor.Elements

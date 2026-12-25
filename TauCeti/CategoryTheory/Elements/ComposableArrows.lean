/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.ComposableArrows.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Elements

/-!
# Strings of composable arrows of the category of elements of a presheaf

For a presheaf `F : Cᵒᵖ ⥤ Type*`, an arrow of `F.Elementsᵒᵖ` from `(c, x)` to `(d, y)` is an arrow
`α : c ⟶ d` of `C` with `F(α) y = x`. So the source is determined by the target and the arrow of
`C`, and a string of `n` composable arrows of `F.Elementsᵒᵖ` is the same as a string
`c₀ ⟶ ⋯ ⟶ c_n` of `C` with an element of `F(c_n)`
(`CategoryTheory.Functor.composableArrowsElementsOpEquiv`), naturally in `F`. In particular, for a
map of presheaves `α : F ⟶ G`, a string of `G.Elementsᵒᵖ` lifts to `F.Elementsᵒᵖ` as soon as its
last object does (`CategoryTheory.NatTrans.exists_mapElements_mapComposableArrows_obj_eq`).
-/

public section

open Opposite

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {F G : Cᵒᵖ ⥤ Type w} {n : ℕ}

namespace ComposableArrows

/-- The string of `F.Elementsᵒᵖ` with underlying string `d` of `C` whose last object is the element
`y`: its `i`-th object is the restriction of `y` along the composite of `d` from `i` to the end. -/
-- The objects must reduce, so that the maps have their stated sources and targets.
@[expose, simps]
def elementsOpMk (d : ComposableArrows C n) (y : F.obj (op d.right)) :
    ComposableArrows F.Elementsᵒᵖ n where
  obj i := op (.mk (F.map (d.map (homOfLE (Fin.le_last i))).op y))
  map {i j} f := (Functor.Elements.homMk (d.map f).op (by
    dsimp only
    rw [← Functor.map_comp_apply, ← op_comp]
    exact congr(F.map (Quiver.Hom.op $(d.map_comp _ _)) y).symm)).op
  map_id i := Quiver.Hom.unop_inj
    (Functor.Elements.hom_ext (by exact congrArg Quiver.Hom.op (d.map_id i)))
  map_comp f g := Quiver.Hom.unop_inj
    (Functor.Elements.hom_ext (by exact congrArg Quiver.Hom.op (d.map_comp f g)))

/-- The underlying string of `C` of the string with underlying string `d` is `d`. -/
@[simp]
lemma mapComposableArrows_πOp_obj_elementsOpMk (d : ComposableArrows C n)
    (y : F.obj (op d.right)) :
    ((Functor.Elements.πOp F).mapComposableArrows n).obj (d.elementsOpMk y) = d :=
  (rfl)

/-- A string of `F.Elementsᵒᵖ` is determined by its underlying string of `C` and its last
element. -/
@[simp]
lemma elementsOpMk_eta (s : ComposableArrows F.Elementsᵒᵖ n) :
    elementsOpMk (((Functor.Elements.πOp F).mapComposableArrows n).obj s)
      s.right.unop.val = s := by
  have h (i : Fin (n + 1)) :
      (elementsOpMk (((Functor.Elements.πOp F).mapComposableArrows n).obj s)
        s.right.unop.val).obj i = s.obj i :=
    unop_injective (congrArg Functor.Elements.mk
      (s.map (homOfLE (Fin.le_last i))).unop.map_val)
  refine CategoryTheory.Functor.ext h fun i j f ↦
    Quiver.Hom.unop_inj (Functor.Elements.hom_ext ?_)
  simp only [elementsOpMk_map, unop_comp, eqToHom_unop, Functor.Elements.comp_hom,
    Functor.Elements.eqToHom_hom]
  -- Both `eqToHom` are identities: the two strings have the same objects of `C` by definition.
  exact ((Category.comp_id (𝟙 _ ≫ (s.map f).unop.hom)).trans (Category.id_comp _)).symm

/-- The last element of the string with last element `y` is `y`. -/
lemma elementsOpMk_right_unop (d : ComposableArrows C n) (y : F.obj (op d.right)) :
    (elementsOpMk d y).right.unop = .mk y := by
  refine congrArg Functor.Elements.mk (?_ : F.map (d.map (homOfLE _)).op y = y)
  exact congr(F.map (Quiver.Hom.op $(d.map_id _)) y).trans (F.map_id_apply _ _)

end ComposableArrows

namespace Functor

variable (F n) in
/-- A string of `n` composable arrows of `F.Elementsᵒᵖ` is a string `c₀ ⟶ ⋯ ⟶ c_n` of composable
arrows of `C` with an element of `F(c_n)`. -/
-- The underlying string must reduce, so that the last element has its stated type.
@[expose]
def composableArrowsElementsOpEquiv :
    ComposableArrows F.Elementsᵒᵖ n ≃ Σ d : ComposableArrows C n, F.obj (op d.right) where
  toFun s := ⟨((Elements.πOp F).mapComposableArrows n).obj s, s.right.unop.val⟩
  invFun p := p.1.elementsOpMk p.2
  left_inv s := s.elementsOpMk_eta
  right_inv p := Sigma.ext rfl (heq_of_eq
    (eq_of_heq (Elements.mk.inj (p.1.elementsOpMk_right_unop p.2)).2))

variable (F) in
-- Not `@[simp]`: unfolding the equivalence would hide its cancellation with its inverse.
lemma composableArrowsElementsOpEquiv_apply (s : ComposableArrows F.Elementsᵒᵖ n) :
    F.composableArrowsElementsOpEquiv n s =
      ⟨((Elements.πOp F).mapComposableArrows n).obj s, s.right.unop.val⟩ :=
  (rfl)

variable (F) in
-- Not `@[simp]`: unfolding the inverse would hide its cancellation with the equivalence.
lemma composableArrowsElementsOpEquiv_symm_apply
    (p : Σ d : ComposableArrows C n, F.obj (op d.right)) :
    (F.composableArrowsElementsOpEquiv n).symm p = p.1.elementsOpMk p.2 :=
  (rfl)

variable (F) in
/-- The string with underlying string `d` and last element `y` corresponds to the pair of `d` and
`y`. -/
@[simp]
lemma composableArrowsElementsOpEquiv_elementsOpMk (d : ComposableArrows C n)
    (y : F.obj (op d.right)) :
    F.composableArrowsElementsOpEquiv n (d.elementsOpMk y) = ⟨d, y⟩ :=
  (F.composableArrowsElementsOpEquiv n).apply_symm_apply ⟨d, y⟩

variable (F) in
/-- The underlying string of `C` of a string of `F.Elementsᵒᵖ`. -/
@[simp]
lemma composableArrowsElementsOpEquiv_apply_fst (s : ComposableArrows F.Elementsᵒᵖ n) :
    (F.composableArrowsElementsOpEquiv n s).1 =
      ((Elements.πOp F).mapComposableArrows n).obj s :=
  (rfl)

variable (F) in
/-- The last element of a string of `F.Elementsᵒᵖ`. -/
@[simp]
lemma composableArrowsElementsOpEquiv_apply_snd (s : ComposableArrows F.Elementsᵒᵖ n) :
    (F.composableArrowsElementsOpEquiv n s).2 = s.right.unop.val :=
  (rfl)

variable (F) in
/-- The objects of the string of `F.Elementsᵒᵖ` given by a string of `C` and a last element are the
restrictions of this element. -/
@[simp]
lemma composableArrowsElementsOpEquiv_symm_apply_obj
    (p : Σ d : ComposableArrows C n, F.obj (op d.right)) (i : Fin (n + 1)) :
    ((F.composableArrowsElementsOpEquiv n).symm p).obj i =
      op (.mk (F.map (p.1.map (homOfLE (Fin.le_last i))).op p.2)) :=
  (rfl)

end Functor

namespace NatTrans

/-- The description of the strings of `F.Elementsᵒᵖ` is natural in `F`: a map of presheaves keeps
the underlying string of `C` and acts on the last element. -/
lemma composableArrowsElementsOpEquiv_mapComposableArrows_obj (α : F ⟶ G)
    (s : ComposableArrows F.Elementsᵒᵖ n) :
    G.composableArrowsElementsOpEquiv n ((α.mapElements.op.mapComposableArrows n).obj s) =
      Sigma.map id (fun d ↦ α.app (op d.right)) (F.composableArrowsElementsOpEquiv n s) :=
  (rfl)

/-- A map of presheaves sends the string with underlying string `d` and last element `y` to the
string with underlying string `d` and last element the image of `y`. -/
@[simp]
lemma mapComposableArrows_obj_elementsOpMk (α : F ⟶ G) (d : ComposableArrows C n)
    (y : F.obj (op d.right)) :
    (α.mapElements.op.mapComposableArrows n).obj (d.elementsOpMk y) =
      d.elementsOpMk (α.app _ y) := by
  apply (G.composableArrowsElementsOpEquiv n).injective
  rw [composableArrowsElementsOpEquiv_mapComposableArrows_obj,
    F.composableArrowsElementsOpEquiv_elementsOpMk, G.composableArrowsElementsOpEquiv_elementsOpMk]
  simp only [Sigma.map_mk, id_eq]

/-- For a map of presheaves `α : F ⟶ G`, a string of `G.Elementsᵒᵖ` whose last object is the image
of an element `x` of `F` is the image of a string of `F.Elementsᵒᵖ` with last object `x`. -/
lemma exists_mapElements_mapComposableArrows_obj_eq (α : F ⟶ G)
    (t : ComposableArrows G.Elementsᵒᵖ n) (x : F.obj t.right.unop.obj)
    (hx : α.app _ x = t.right.unop.val) :
    ∃ s : ComposableArrows F.Elementsᵒᵖ n,
      (α.mapElements.op.mapComposableArrows n).obj s = t ∧ s.right.unop = .mk x := by
  refine ⟨(((Functor.Elements.πOp G).mapComposableArrows n).obj t).elementsOpMk x, ?_,
    ComposableArrows.elementsOpMk_right_unop _ _⟩
  rw [mapComposableArrows_obj_elementsOpMk]
  exact (congrArg _ hx).trans t.elementsOpMk_eta

/-- A levelwise injective map of presheaves induces an injective map on the strings of the opposites
of the categories of elements. -/
lemma injective_mapElements_mapComposableArrows_obj (α : F ⟶ G)
    (hα : ∀ X, Function.Injective (α.app X)) :
    Function.Injective (α.mapElements.op.mapComposableArrows n).obj := by
  intro s t h
  replace h := congrArg (G.composableArrowsElementsOpEquiv n) h
  rw [composableArrowsElementsOpEquiv_mapComposableArrows_obj,
    composableArrowsElementsOpEquiv_mapComposableArrows_obj] at h
  exact (F.composableArrowsElementsOpEquiv n).injective
    (Function.injective_id.sigma_map (fun d ↦ hα (op d.right)) h)

end NatTrans

end CategoryTheory

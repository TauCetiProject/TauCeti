/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Maps to the nerve of a preorder

The nerve of a preorder `P` is thin: an `n`-simplex is a monotone chain of `n + 1` elements of
`P`, determined by its vertices. Accordingly, a map of simplicial sets `X ⟶ nerve P` is the same as
a map `g : X _⦋0⦌ → P` on vertices that is monotone along the edges of `X`, in the sense that
`g x ≤ g y` whenever `X` has an edge from `x` to `y`. A simplex of `X` is sent to the chain of the
values of `g` at its vertices.

This describes, for instance, the maps from a join to the nerve of a preorder, where a cone point
is sent to an upper bound.

## Main declarations

* `CategoryTheory.nerve.homOfVertex`: the map `X ⟶ nerve P` given by a map on vertices that is
  monotone along edges.
* `CategoryTheory.nerve.homEquivOfPreorder`: maps `X ⟶ nerve P` correspond to maps on vertices
  that are monotone along edges.
* `CategoryTheory.nerve.hom_ext_of_preorder`: maps to the nerve of a preorder agree when they agree
  on vertices.
* `CategoryTheory.nerve.range_nerveMap_subtype`: the diagram in `nerve P` given by the inclusion of
  a subset `s` of `P` has the elements of `s` as vertices.
* `CategoryTheory.nerve.small_sigma`: the simplices of the nerve of a small preorder form a small
  type.
-/

public section

open CategoryTheory Opposite Simplicial

universe w u

namespace CategoryTheory.nerve

variable {X : SSet.{u}} {P : Type u} [Preorder P]

/-- The map to the nerve of a preorder given by a map on vertices that is monotone along edges:
a simplex goes to the chain of the values at its vertices. -/
def homOfVertex (g : X _⦋0⦌ → P) (hg : ∀ ⦃x y⦄, X.Edge x y → g x ≤ g y) : X ⟶ nerve P where
  app n := ↾fun s ↦ (SSet.monotone_map_const g hg s).functor
  naturality n m f := by
    ext s i
    exact congrArg g (SSet.map_const_map f s i)

/-- The `i`-th vertex of the image of a simplex `s` under `homOfVertex g hg` is the value of `g`
at the `i`-th vertex of `s`. -/
@[simp]
lemma homOfVertex_app_obj (g : X _⦋0⦌ → P) (hg : ∀ ⦃x y⦄, X.Edge x y → g x ≤ g y)
    {n : SimplexCategoryᵒᵖ} (s : X.obj n) (i : Fin (n.unop.len + 1)) :
    ((homOfVertex g hg).app n s).obj i = g (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op s) :=
  (rfl)

@[simp]
lemma nerveEquiv_homOfVertex_app (g : X _⦋0⦌ → P) (hg : ∀ ⦃x y⦄, X.Edge x y → g x ≤ g y)
    (x : X _⦋0⦌) : nerveEquiv ((homOfVertex g hg).app _ x) = g x := by
  rw [nerveEquiv, Equiv.coe_fn_mk, homOfVertex_app_obj,
    Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ _) (𝟙 _), op_id]
  simp

/-- A map to the nerve of a preorder is monotone along edges on vertices. -/
lemma le_of_edge (f : X ⟶ nerve P) {x y : X _⦋0⦌} (e : X.Edge x y) :
    nerveEquiv (f.app _ x) ≤ nerveEquiv (f.app _ y) :=
  (nerve.homEquiv (e.map f)).le

/-- Maps to the nerve of a preorder agree when they agree on vertices. -/
lemma hom_ext_of_preorder {f f' : X ⟶ nerve P}
    (h : ∀ x : X _⦋0⦌, nerveEquiv (f.app _ x) = nerveEquiv (f'.app _ x)) : f = f' := by
  ext n s : 4
  apply nerve.ext_of_isThin
  funext i
  -- The `i`-th vertex of the image of `s` is the image of the `i`-th vertex of `s`.
  have hf := congrArg nerveEquiv (f.naturality_apply (SimplexCategory.const ⦋0⦌ n.unop i).op s)
  have hf' := congrArg nerveEquiv (f'.naturality_apply (SimplexCategory.const ⦋0⦌ n.unop i).op s)
  exact hf.symm.trans ((h _).trans hf')

/-- Maps from a simplicial set `X` to the nerve of a preorder `P` correspond to maps
`X _⦋0⦌ → P` on vertices that are monotone along the edges of `X`. -/
def homEquivOfPreorder :
    (X ⟶ nerve P) ≃ {g : X _⦋0⦌ → P // ∀ ⦃x y⦄, X.Edge x y → g x ≤ g y} where
  toFun f := ⟨fun x ↦ nerveEquiv (f.app _ x), fun _ _ e ↦ le_of_edge f e⟩
  invFun g := homOfVertex g.val g.property
  left_inv _ := hom_ext_of_preorder fun x ↦ nerveEquiv_homOfVertex_app _ _ x
  right_inv g := Subtype.ext (funext fun x ↦ nerveEquiv_homOfVertex_app g.val g.property x)

@[simp]
lemma homEquivOfPreorder_apply_coe (f : X ⟶ nerve P) (x : X _⦋0⦌) :
    (homEquivOfPreorder f).val x = nerveEquiv (f.app _ x) :=
  (rfl)

lemma homEquivOfPreorder_symm_apply (g : {g : X _⦋0⦌ → P // ∀ ⦃x y⦄, X.Edge x y → g x ≤ g y}) :
    homEquivOfPreorder.symm g = homOfVertex g.val g.property :=
  (rfl)

/-- The inclusion of a subset `s` of `P` induces a map `nerve s ⟶ nerve P` whose values on vertices
are the elements of `s`. -/
lemma range_nerveMap_subtype (s : Set P) :
    (Set.range fun v : (nerve s) _⦋0⦌ ↦
      nerveEquiv ((nerveMap (Subtype.val_monotone (· ∈ s)).functor).app _ v)) = s := by
  have key (v : (nerve s) _⦋0⦌) : nerveEquiv
      ((nerveMap (Subtype.val_monotone (· ∈ s)).functor).app _ v) = (nerveEquiv v).val := by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
    rw [nerveMap_app_nerveEquiv_symm, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Monotone.functor_obj]
  simp only [key]
  exact (nerveEquiv.surjective.range_comp Subtype.val).trans Subtype.range_coe

variable (P) in
/-- The simplices of the nerve of a `w`-small preorder form a `w`-small type, since a simplex is
determined by its vertices. -/
instance small_sigma [Small.{w} P] : Small.{w} (Σ n : ℕ, (nerve P) _⦋n⦌) :=
  have (n : ℕ) : Small.{w} ((nerve P) _⦋n⦌) :=
    small_of_injective (f := fun x : (nerve P) _⦋n⦌ ↦ x.obj) fun _ _ ↦ nerve.ext_of_isThin
  inferInstance

@[simp] theorem representableBy_homEquiv_obj {m n : ℕ} {α : Type u} [Preorder α]
    (e : α ≃o Fin (n + 1)) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (objEquiv ((representableBy α e).homEquiv θ)).obj i = e.symm (θ.toOrderHom i) := by
  -- Unfolds `nerve.representableBy`, `SimplexCategory.homEquivFunctor`, and `homEquivOrderHom`.
  rw [objEquiv_eq]
  dsimp [representableBy, SimplexCategory.homEquivFunctor, SimplexCategory.homEquivOrderHom]
  rfl

@[simp] theorem representableBy_homEquiv_const_zero {n : ℕ} {α : Type u} [Preorder α]
    (e : α ≃o Fin (n + 1)) (i : Fin (n + 1)) :
    (representableBy α e).homEquiv (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) =
      objEquiv.symm (nerveEquiv.symm (e.symm i)) :=
  objEquiv.injective <| ComposableArrows.ext
    (fun j ↦ by
      fin_cases j
      rw [representableBy_homEquiv_obj, Equiv.apply_symm_apply, nerveEquiv_symm_obj]
      rfl)
    (fun _ _ ↦ Subsingleton.elim _ _)

end CategoryTheory.nerve

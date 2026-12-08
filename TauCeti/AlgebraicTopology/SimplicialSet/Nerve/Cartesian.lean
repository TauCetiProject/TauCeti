/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# The cartesian nerve of a category with two classes of morphisms

Let `C` be a category and `E₁`, `E₂` two classes of morphisms of `C`. A *cartesian grid* is a
functor `F : ι × κ ⥤ C` out of a product of two preorders that sends the morphisms
`(i, j) ⟶ (i', j)` into `E₁`, the morphisms `(i, j) ⟶ (i, j')` into `E₂`, and every rectangle
with corners `(i, j)`, `(i, j')`, `(i', j)`, `(i', j')` to a pullback square
`F (i, j) = F (i, j') ×_{F (i', j')} F (i', j)`.

The *cartesian nerve* `δ*₂N(C)^cart_{E₁,E₂}` of Liu and Zheng is the simplicial set whose
`n`-simplices are the cartesian grids `[n] × [n] ⥤ C`, a monotone map `θ : [m] → [n]` acting by
precomposition with `θ × θ`. Restricting a grid to the diagonal `i ↦ (i, i)` is a map of
simplicial sets `cartesianNerveToNerve` to the nerve of `C`. Liu and Zheng prove that it is a
categorical equivalence when `C` has pullbacks, `E₁` and `E₂` contain the identities, are stable
under base change and right cancellative, and every morphism factors as a morphism of `E₂`
followed by one of `E₁` (for instance proper maps and open immersions of schemes, by Nagata
compactification). A functor out of the nerve of `C` can then be built from data on the grids,
where the two classes of morphisms are handled separately; this is how six-functor formalisms
are assembled from an exceptional pushforward defined separately on open immersions and on
proper maps.

This file defines these objects and describes their low-dimensional simplices and their
functoriality. When `E₁` and `E₂` contain the identities, the vertices of the cartesian nerve are
the objects of `C`, and the map to the nerve is a bijection on vertices. An edge is a pullback
square whose horizontal sides lie in `E₂` and whose vertical sides lie in `E₁`, and the map to the
nerve sends it to the composite of its top and right sides. A functor that preserves pullbacks and
carries `E₁` and `E₂` into classes `E₁'` and `E₂'` induces a map of cartesian nerves, compatibly
with the map to the nerve.

## Main declarations

* `TauCeti.IsCartesianGrid E₁ E₂ F`: the functor `F : ι × κ ⥤ C` is a cartesian grid.
* `TauCeti.cartesianNerve C E₁ E₂`: the cartesian nerve.
* `TauCeti.cartesianNerveToNerve C E₁ E₂`: restriction to the diagonal, a map to `nerve C`.
* `TauCeti.cartesianNerve.vertexEquiv`, `TauCeti.cartesianNerveToNerve_app_zero_bijective`: the
  vertices are the objects of `C`.
* `TauCeti.cartesianNerve.square`, `TauCeti.cartesianNerve.square_injective`: an edge is
  determined by its square.
* `TauCeti.cartesianNerve.edgeEquiv`, `TauCeti.cartesianNerveToNerve_app_one`: the edges are the
  pullback squares with sides in `E₁` and `E₂`, sent to the composite of two sides.
* `TauCeti.cartesianNerveMap`: the map of cartesian nerves induced by a functor, with
  `TauCeti.cartesianNerveMap_comp_cartesianNerveToNerve` its compatibility with `nerveMap`.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294, the simplicial
  set before (0.1), the map (0.2) and Corollary 0.2.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe u v w w'

namespace TauCeti

section IsCartesianGrid

variable {C : Type u} [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- A functor `F : ι × κ ⥤ C` out of a product of two preorders is an `(E₁, E₂)`-cartesian grid if
it sends every morphism `(i, j) ⟶ (i', j)` into `E₁`, every morphism `(i, j) ⟶ (i, j')` into `E₂`,
and every rectangle with corners `(i, j)`, `(i, j')`, `(i', j)` and `(i', j')`, for `i ≤ i'` and
`j ≤ j'`, to a pullback square `F (i, j) = F (i, j') ×_{F (i', j')} F (i', j)`. -/
structure IsCartesianGrid {ι : Type w} {κ : Type w'} [Preorder ι] [Preorder κ] (F : ι × κ ⥤ C) :
    Prop where
  /-- The morphisms in the first direction lie in `E₁`. -/
  fst_mem : ∀ ⦃i i' : ι⦄ (hi : i ≤ i') (j : κ),
    E₁ (F.map ((homOfLE hi, 𝟙 j) : ((i, j) : ι × κ) ⟶ (i', j)))
  /-- The morphisms in the second direction lie in `E₂`. -/
  snd_mem : ∀ (i : ι) ⦃j j' : κ⦄ (hj : j ≤ j'),
    E₂ (F.map ((𝟙 i, homOfLE hj) : ((i, j) : ι × κ) ⟶ (i, j')))
  /-- Every rectangle is a pullback square. -/
  isPullback : ∀ ⦃i i' : ι⦄ ⦃j j' : κ⦄ (hi : i ≤ i') (hj : j ≤ j'),
    IsPullback (F.map ((𝟙 i, homOfLE hj) : ((i, j) : ι × κ) ⟶ (i, j')))
      (F.map ((homOfLE hi, 𝟙 j) : ((i, j) : ι × κ) ⟶ (i', j)))
      (F.map ((homOfLE hi, 𝟙 j') : ((i, j') : ι × κ) ⟶ (i', j')))
      (F.map ((𝟙 i', homOfLE hj) : ((i', j) : ι × κ) ⟶ (i', j')))

variable {E₁ E₂} {ι : Type w} {κ : Type w'} [Preorder ι] [Preorder κ]

namespace IsCartesianGrid

/-- Cartesian grids are stable under reindexing along monotone maps in both directions. -/
lemma prod_comp {ι' : Type*} {κ' : Type*} [Preorder ι'] [Preorder κ'] {F : ι × κ ⥤ C}
    (hF : IsCartesianGrid E₁ E₂ F) {f : ι' → ι} {g : κ' → κ} (hf : Monotone f) (hg : Monotone g) :
    IsCartesianGrid E₁ E₂ (hf.functor.prod hg.functor ⋙ F) where
  fst_mem _ _ hi j := hF.fst_mem (hf hi) (g j)
  snd_mem i _ _ hj := hF.snd_mem (f i) (hg hj)
  isPullback _ _ _ _ hi hj := hF.isPullback (hf hi) (hg hj)

/-- A functor that preserves pullbacks and carries `E₁` and `E₂` into `E₁'` and `E₂'` sends
`(E₁, E₂)`-cartesian grids to `(E₁', E₂')`-cartesian grids. -/
lemma map {D : Type*} [Category* D] {E₁' E₂' : MorphismProperty D} {F : ι × κ ⥤ C}
    (hF : IsCartesianGrid E₁ E₂ F) (G : C ⥤ D) [PreservesLimitsOfShape WalkingCospan G]
    (h₁ : E₁ ≤ E₁'.inverseImage G) (h₂ : E₂ ≤ E₂'.inverseImage G) :
    IsCartesianGrid E₁' E₂' (F ⋙ G) where
  fst_mem _ _ hi j := h₁ _ (hF.fst_mem hi j)
  snd_mem i _ _ hj := h₂ _ (hF.snd_mem i hj)
  isPullback _ _ _ _ hi hj := (hF.isPullback hi hj).map G

/-- When `E₁` and `E₂` contain the identities, it suffices to check the conditions of a cartesian
grid for strict inequalities: the degenerate morphisms are identities and the degenerate
rectangles have two identity sides. -/
lemma of_lt {ι : Type w} {κ : Type w'} [PartialOrder ι] [PartialOrder κ]
    [E₁.ContainsIdentities] [E₂.ContainsIdentities] {F : ι × κ ⥤ C}
    (fst_mem : ∀ ⦃i i' : ι⦄ (hi : i < i') (j : κ),
      E₁ (F.map ((homOfLE hi.le, 𝟙 j) : ((i, j) : ι × κ) ⟶ (i', j))))
    (snd_mem : ∀ (i : ι) ⦃j j' : κ⦄ (hj : j < j'),
      E₂ (F.map ((𝟙 i, homOfLE hj.le) : ((i, j) : ι × κ) ⟶ (i, j'))))
    (isPullback : ∀ ⦃i i' : ι⦄ ⦃j j' : κ⦄ (hi : i < i') (hj : j < j'),
      IsPullback (F.map ((𝟙 i, homOfLE hj.le) : ((i, j) : ι × κ) ⟶ (i, j')))
        (F.map ((homOfLE hi.le, 𝟙 j) : ((i, j) : ι × κ) ⟶ (i', j)))
        (F.map ((homOfLE hi.le, 𝟙 j') : ((i, j') : ι × κ) ⟶ (i', j')))
        (F.map ((𝟙 i', homOfLE hj.le) : ((i', j) : ι × κ) ⟶ (i', j')))) :
    IsCartesianGrid E₁ E₂ F where
  fst_mem i i' hi j := by
    obtain rfl | hi := hi.eq_or_lt
    · simpa only [homOfLE_refl, ← prod_id', F.map_id] using E₁.id_mem (F.obj (i, j))
    · exact fst_mem hi j
  snd_mem i j j' hj := by
    obtain rfl | hj := hj.eq_or_lt
    · simpa only [homOfLE_refl, ← prod_id', F.map_id] using E₂.id_mem (F.obj (i, j))
    · exact snd_mem i hj
  isPullback i i' j j' hi hj := by
    obtain rfl | hi := hi.eq_or_lt
    · simpa only [homOfLE_refl, ← prod_id', F.map_id] using
        IsPullback.id_vert (F.map ((𝟙 i, homOfLE hj) : ((i, j) : ι × κ) ⟶ (i, j')))
    obtain rfl | hj := hj.eq_or_lt
    · simpa only [homOfLE_refl, ← prod_id', F.map_id] using
        IsPullback.id_horiz (F.map ((homOfLE hi.le, 𝟙 j) : ((i, j) : ι × κ) ⟶ (i', j)))
    · exact isPullback hi hj

end IsCartesianGrid

/-- A constant functor is a cartesian grid when `E₁` and `E₂` contain the identities: all its
morphisms are identities, and a square of identities is a pullback square. -/
lemma isCartesianGrid_const [E₁.ContainsIdentities] [E₂.ContainsIdentities] (X : C) :
    IsCartesianGrid E₁ E₂ ((Functor.const (ι × κ)).obj X) where
  fst_mem _ _ _ _ := E₁.id_mem X
  snd_mem _ _ _ _ := E₂.id_mem X
  isPullback _ _ _ _ _ _ := IsPullback.id_vert (𝟙 X)

end IsCartesianGrid

variable (C : Type u) [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- The cartesian nerve `δ*₂N(C)^cart_{E₁,E₂}` of a category `C` with classes of morphisms `E₁` and
`E₂`: its `n`-simplices are the `(E₁, E₂)`-cartesian grids `F : [n] × [n] ⥤ C`, and a monotone
map `θ : [m] → [n]` acts by precomposition with `θ × θ`. -/
@[expose]
def cartesianNerve : SSet.{max u v} where
  obj n := {F : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) ⥤ C // IsCartesianGrid E₁ E₂ F}
  map θ := TypeCat.ofHom fun F =>
    ⟨θ.unop.toOrderHom.monotone.functor.prod θ.unop.toOrderHom.monotone.functor ⋙ F.val,
      F.property.prod_comp θ.unop.toOrderHom.monotone θ.unop.toOrderHom.monotone⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map from the cartesian nerve to the nerve of `C`, restricting a grid `[n] × [n] ⥤ C` along
the diagonal `i ↦ (i, i)`. -/
@[expose]
def cartesianNerveToNerve : cartesianNerve C E₁ E₂ ⟶ nerve C where
  app _ := TypeCat.ofHom fun F => Functor.diag _ ⋙ F.val
  naturality _ _ _ := rfl

variable {C E₁ E₂}

@[simp]
lemma cartesianNerve_map_apply_coe {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (F : (cartesianNerve C E₁ E₂).obj m) :
    ((cartesianNerve C E₁ E₂).map θ F).val =
      θ.unop.toOrderHom.monotone.functor.prod θ.unop.toOrderHom.monotone.functor ⋙ F.val :=
  (rfl)

@[simp]
lemma cartesianNerveToNerve_app_apply {n : SimplexCategoryᵒᵖ}
    (F : (cartesianNerve C E₁ E₂).obj n) :
    (cartesianNerveToNerve C E₁ E₂).app n F = Functor.diag _ ⋙ F.val :=
  (rfl)

namespace cartesianNerve

section Vertex

variable [E₁.ContainsIdentities] [E₂.ContainsIdentities]

/-- When `E₁` and `E₂` contain the identities, the vertices of the cartesian nerve are the objects
of `C`: a grid `[0] × [0] ⥤ C` is the constant grid at its unique value. -/
def vertexEquiv : (cartesianNerve C E₁ E₂) _⦋0⦌ ≃ C where
  toFun F := F.val.obj (0, 0)
  invFun X := ⟨(Functor.const _).obj X, isCartesianGrid_const X⟩
  left_inv F := by
    refine Subtype.ext (CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_)
    · obtain ⟨i, j⟩ := x
      fin_cases i; fin_cases j
      rfl
    · obtain ⟨i, j⟩ := x
      obtain ⟨i', j'⟩ := y
      fin_cases i; fin_cases j; fin_cases i'; fin_cases j'
      obtain rfl : f = 𝟙 _ := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      simp only [CategoryTheory.Functor.map_id, eqToHom_refl, Category.id_comp]
      rfl
  right_inv _ := rfl

@[simp]
lemma vertexEquiv_apply (F : (cartesianNerve C E₁ E₂) _⦋0⦌) :
    vertexEquiv F = F.val.obj (0, 0) :=
  (rfl)

@[simp]
lemma vertexEquiv_symm_apply_coe (X : C) :
    (vertexEquiv.symm X : (cartesianNerve C E₁ E₂) _⦋0⦌).val = (Functor.const _).obj X :=
  (rfl)

end Vertex

section Edge

/-- The commutative square of `C` underlying an edge `F : [1] × [1] ⥤ C` of the cartesian nerve,
with corners `F (0, 0)`, `F (0, 1)`, `F (1, 0)` and `F (1, 1)`: its top and bottom sides are the
morphisms `(i, 0) ⟶ (i, 1)`, which lie in `E₂`, and its left and right sides the morphisms
`(0, j) ⟶ (1, j)`, which lie in `E₁`. -/
def square (F : (cartesianNerve C E₁ E₂) _⦋1⦌) : Square C where
  f₁₂ := F.val.map ((𝟙 0, homOfLE (Fin.zero_le 1)) : ((0, 0) : Fin 2 × Fin 2) ⟶ (0, 1))
  f₁₃ := F.val.map ((homOfLE (Fin.zero_le 1), 𝟙 0) : ((0, 0) : Fin 2 × Fin 2) ⟶ (1, 0))
  f₂₄ := F.val.map ((homOfLE (Fin.zero_le 1), 𝟙 1) : ((0, 1) : Fin 2 × Fin 2) ⟶ (1, 1))
  f₃₄ := F.val.map ((𝟙 1, homOfLE (Fin.zero_le 1)) : ((1, 0) : Fin 2 × Fin 2) ⟶ (1, 1))
  fac := by
    rw [← F.val.map_comp, ← F.val.map_comp]
    exact congrArg F.val.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

/-- The square of an edge of the cartesian nerve is a pullback square whose top and bottom sides lie
in `E₂` and whose left and right sides lie in `E₁`. -/
lemma square_spec (F : (cartesianNerve C E₁ E₂) _⦋1⦌) :
    E₂ (square F).f₁₂ ∧ E₁ (square F).f₁₃ ∧ E₁ (square F).f₂₄ ∧ E₂ (square F).f₃₄ ∧
      (square F).IsPullback :=
  ⟨F.property.snd_mem _ _, F.property.fst_mem _ _, F.property.fst_mem _ _,
    F.property.snd_mem _ _, F.property.isPullback _ _⟩

/-- The grid `[1] × [1] ⥤ C` with a given square: the first coordinate selects the top or bottom
side of the square, and the second coordinate the left or right corner of that side. -/
private def ofSquare (sq : Square C) : Fin 2 × Fin 2 ⥤ C :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    (ComposableArrows.homMk₁ (F := .mk₁ sq.f₁₂) (G := .mk₁ sq.f₃₄) sq.f₁₃ sq.f₂₄ sq.fac))

/-- A grid `[1] × [1] ⥤ C` is recovered from its square. -/
private lemma ofSquare_square (F : (cartesianNerve C E₁ E₂) _⦋1⦌) :
    ofSquare (square F) = F.val := by
  refine CategoryTheory.Functor.hext (fun x => ?_) fun x y f => ?_
  · obtain ⟨i, j⟩ := x
    fin_cases i <;> fin_cases j <;> rfl
  · obtain ⟨i, j⟩ := x
    obtain ⟨i', j'⟩ := y
    obtain ⟨f, g⟩ := f
    have hi := leOfHom f
    have hj := leOfHom g
    -- Of the sixteen pairs of objects, the seven without a morphism between them are discarded.
    -- On the other nine, both functors send the morphism to an identity or to a side of the
    -- square, and morphisms of `Fin 2 × Fin 2` with the same ends are equal.
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> simp at hi hj
    all_goals
      refine heq_of_eq ?_
      simp only [ofSquare, square, Functor.uncurry_obj_obj, Functor.uncurry_obj_map,
        ComposableArrows.mk₁_obj, ComposableArrows.mk₁_map, ComposableArrows.Mk₁.obj,
        ComposableArrows.Mk₁.map, ComposableArrows.homMk₁_app, NatTrans.id_app, Category.id_comp,
        Category.comp_id, prod_comp, ← CategoryTheory.Functor.map_comp, Fin.isValue, Fin.mk_one,
        Fin.zero_eta, Nat.reduceAdd]
      first
        | exact congrArg F.val.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        | exact (F.val.map_id _).symm.trans
            (congrArg F.val.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))

/-- An edge of the cartesian nerve is determined by its square. -/
lemma square_injective : Function.Injective (square (C := C) (E₁ := E₁) (E₂ := E₂)) :=
  fun F G h => Subtype.ext (by rw [← ofSquare_square F, ← ofSquare_square G, h])

private lemma isCartesianGrid_ofSquare [E₁.ContainsIdentities] [E₂.ContainsIdentities]
    {sq : Square C} (h : E₂ sq.f₁₂ ∧ E₁ sq.f₁₃ ∧ E₁ sq.f₂₄ ∧ E₂ sq.f₃₄ ∧ sq.IsPullback) :
    IsCartesianGrid E₁ E₂ (ofSquare sq) := by
  obtain ⟨h₁₂, h₁₃, h₂₄, h₃₄, h⟩ := h
  refine .of_lt (fun i i' hi j => ?_) (fun i j j' hj => ?_) (fun i i' j j' hi hj => ?_)
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by omega
    fin_cases j <;> simpa [ofSquare]
  · obtain ⟨rfl, rfl⟩ : j = 0 ∧ j' = 1 := by omega
    fin_cases i <;> simpa [ofSquare]
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by omega
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ j' = 1 := by omega
    simpa [ofSquare, Square.IsPullback] using h

variable [E₁.ContainsIdentities] [E₂.ContainsIdentities]

/-- When `E₁` and `E₂` contain the identities, the edges of the cartesian nerve are the pullback
squares whose top and bottom sides lie in `E₂` and whose left and right sides lie in `E₁`. -/
def edgeEquiv : (cartesianNerve C E₁ E₂) _⦋1⦌ ≃
    {sq : Square C // E₂ sq.f₁₂ ∧ E₁ sq.f₁₃ ∧ E₁ sq.f₂₄ ∧ E₂ sq.f₃₄ ∧ sq.IsPullback} where
  toFun F := ⟨square F, square_spec F⟩
  invFun sq := ⟨ofSquare sq.val, isCartesianGrid_ofSquare sq.property⟩
  left_inv F := Subtype.ext (ofSquare_square F)
  right_inv sq := by
    obtain ⟨⟨f₁₂, f₁₃, f₂₄, f₃₄, fac⟩, h⟩ := sq
    refine Subtype.ext ?_
    simp [square, ofSquare]

@[simp]
lemma edgeEquiv_apply_coe (F : (cartesianNerve C E₁ E₂) _⦋1⦌) : (edgeEquiv F).val = square F :=
  (rfl)

@[simp]
lemma square_edgeEquiv_symm_apply
    (sq : {sq : Square C // E₂ sq.f₁₂ ∧ E₁ sq.f₁₃ ∧ E₁ sq.f₂₄ ∧ E₂ sq.f₃₄ ∧ sq.IsPullback}) :
    square (edgeEquiv.symm sq) = sq.val :=
  congrArg Subtype.val (edgeEquiv.apply_symm_apply sq)

/-- The source of an edge of the cartesian nerve is the top left corner of its square. -/
lemma vertexEquiv_δ_one (F : (cartesianNerve C E₁ E₂) _⦋1⦌) :
    vertexEquiv ((cartesianNerve C E₁ E₂).δ 1 F) = (square F).X₁ :=
  (rfl)

/-- The target of an edge of the cartesian nerve is the bottom right corner of its square. -/
lemma vertexEquiv_δ_zero (F : (cartesianNerve C E₁ E₂) _⦋1⦌) :
    vertexEquiv ((cartesianNerve C E₁ E₂).δ 0 F) = (square F).X₄ :=
  (rfl)

end Edge

end cartesianNerve

/-- The vertex of the nerve given by a vertex of the cartesian nerve is its value at `(0, 0)`. -/
lemma nerveEquiv_cartesianNerveToNerve_app_zero (F : (cartesianNerve C E₁ E₂) _⦋0⦌) :
    nerveEquiv ((cartesianNerveToNerve C E₁ E₂).app (op ⦋0⦌) F) = F.val.obj (0, 0) :=
  (rfl)

/-- When `E₁` and `E₂` contain the identities, the map from the cartesian nerve to the nerve is a
bijection on vertices, both sides having the objects of `C` as vertices. -/
lemma cartesianNerveToNerve_app_zero_bijective [E₁.ContainsIdentities] [E₂.ContainsIdentities] :
    Function.Bijective ((cartesianNerveToNerve C E₁ E₂).app (op ⦋0⦌)) := by
  refine (Function.Bijective.of_comp_iff' nerveEquiv.bijective _).1 ?_
  exact cartesianNerve.vertexEquiv.bijective

/-- The map to the nerve sends an edge of the cartesian nerve to the composite of the top and right
sides of its square, a morphism of `E₂` followed by a morphism of `E₁`. -/
lemma cartesianNerveToNerve_app_one (F : (cartesianNerve C E₁ E₂) _⦋1⦌) :
    (cartesianNerveToNerve C E₁ E₂).app (op ⦋1⦌) F =
      ComposableArrows.mk₁ ((cartesianNerve.square F).f₁₂ ≫ (cartesianNerve.square F).f₂₄) := by
  refine (ComposableArrows.mk₁_hom _).symm.trans (congrArg ComposableArrows.mk₁ ?_)
  simp only [cartesianNerve.square, ← CategoryTheory.Functor.map_comp]
  exact congrArg F.val.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

section Functoriality

variable {D D' : Type u} [Category.{v} D] [Category.{v} D'] {E₁' E₂' : MorphismProperty D}
  {E₁'' E₂'' : MorphismProperty D'}

/-- A functor `G : C ⥤ D` that preserves pullbacks and carries `E₁` and `E₂` into `E₁'` and `E₂'`
induces a map of cartesian nerves, composing grids with `G`. -/
@[expose]
def cartesianNerveMap (G : C ⥤ D) [PreservesLimitsOfShape WalkingCospan G]
    (h₁ : E₁ ≤ E₁'.inverseImage G) (h₂ : E₂ ≤ E₂'.inverseImage G) :
    cartesianNerve C E₁ E₂ ⟶ cartesianNerve D E₁' E₂' where
  app _ := TypeCat.ofHom fun F => ⟨F.val ⋙ G, F.property.map G h₁ h₂⟩
  naturality _ _ _ := rfl

variable (G : C ⥤ D) [PreservesLimitsOfShape WalkingCospan G]
  (h₁ : E₁ ≤ E₁'.inverseImage G) (h₂ : E₂ ≤ E₂'.inverseImage G)

@[simp]
lemma cartesianNerveMap_app_apply_coe {n : SimplexCategoryᵒᵖ} (F : (cartesianNerve C E₁ E₂).obj n) :
    ((cartesianNerveMap G h₁ h₂).app n F).val = F.val ⋙ G :=
  (rfl)

/-- The maps of cartesian nerves induced by functors are compatible with the maps of nerves. -/
@[reassoc (attr := simp)]
lemma cartesianNerveMap_comp_cartesianNerveToNerve :
    cartesianNerveMap G h₁ h₂ ≫ cartesianNerveToNerve D E₁' E₂' =
      cartesianNerveToNerve C E₁ E₂ ≫ nerveMap G :=
  rfl

/-- The square of the image of an edge is the image of its square. -/
@[simp]
lemma cartesianNerve.square_cartesianNerveMap_app (F : (cartesianNerve C E₁ E₂) _⦋1⦌) :
    square ((cartesianNerveMap G h₁ h₂).app (op ⦋1⦌) F) = (square F).map G :=
  (rfl)

@[simp]
lemma cartesianNerveMap_id (h₁ : E₁ ≤ E₁.inverseImage (𝟭 C)) (h₂ : E₂ ≤ E₂.inverseImage (𝟭 C)) :
    cartesianNerveMap (𝟭 C) h₁ h₂ = 𝟙 (cartesianNerve C E₁ E₂) :=
  rfl

lemma cartesianNerveMap_comp (G' : D ⥤ D') [PreservesLimitsOfShape WalkingCospan G']
    (h₁' : E₁' ≤ E₁''.inverseImage G') (h₂' : E₂' ≤ E₂''.inverseImage G')
    (h₁'' : E₁ ≤ E₁''.inverseImage (G ⋙ G')) (h₂'' : E₂ ≤ E₂''.inverseImage (G ⋙ G')) :
    cartesianNerveMap (G ⋙ G') h₁'' h₂'' =
      cartesianNerveMap G h₁ h₂ ≫ cartesianNerveMap G' h₁' h₂' :=
  rfl

end Functoriality

end TauCeti

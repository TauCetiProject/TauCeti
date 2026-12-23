/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
public import TauCeti.GroupTheory.CrossedCocycle.WordMap
public import TauCeti.GroupTheory.FreeGroup.MarkedTuple
import Mathlib.Data.Fin.VecNotation

/-!
# The twisted coordinate diagram of crossed cocycles of finite free groups

Let `P` be a functor from a category `C` to groups whose points are corepresented by an object `A`,
and let a group `Γ` act on each group `P(B)` compatibly with the maps of `P`. For `C` the category
of commutative algebras over a base ring and `P` the points of an affine group `H`, the object `A`
is the coordinate ring `O(H)`.

A marked tuple `X = (n, u : F_n → Γ)` makes `F_n` act on `P(B)` through `u`. The crossed
cocycles of `F_n` for this action are the `n`-tuples of points, so they are corepresented by the
coproduct `T X` of `n` copies of `A`, the coordinate ring of `Hⁿ`. A word map `v : F_n → F_m` over
`Γ` restricts the cocycles of `F_m` to cocycles of `F_n`. The corresponding morphism
`T X ⟶ T Y` sends the `i`-th coordinate to the evaluation of the universal crossed cocycle of
`F_m` at the word `v (x_i)`. Because the action is twisted, the word `x_j x_k` evaluates to
`c(x_j) · u(x_j)(c(x_k))` rather than to the product `c(x_j) c(x_k)`. This file assembles these
morphisms into the diagram `coordinateDiagram`, indexed by the category of marked tuples, and
proves:

* the transition morphisms restrict crossed cocycles along the word maps;
* they are compatible with the gauge coactions `T X ⟶ A ⨿ T X`, which corepresent the gauge
  action `(h, c) ↦ h • c` of the points of `P` on crossed cocycles;
* every colimit of the diagram corepresents the crossed cocycles of `Γ` itself. For `C` the
  category of commutative algebras this says that the colimit of the coordinate rings `O(Hⁿ)` over
  the marked tuples in `Γ` is the coordinate ring of the scheme `Z¹(Γ, H)` of crossed cocycles.

Taking gauge invariants stagewise gives the diagram whose colimit Fargues and Scholze call the
excursion algebra.

## Main definitions

* `TauCeti.crossedCocycleFunctor.coordinateDiagram`: the diagram `X ↦ ∐ A` on the marked tuples
  in `Γ`.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramHomEquiv`: morphisms out of the value at `X`
  are the crossed cocycles of `F_n` for the action through `u`.
* `TauCeti.crossedCocycleFunctor.gaugeCoaction`: the gauge coaction `T X ⟶ A ⨿ T X`.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramColimitHomEquiv` and
  `TauCeti.crossedCocycleFunctor.corepresentableByCoordinateDiagramColimit`: a colimit of the
  diagram corepresents the crossed cocycles of `Γ`.

## Main results

* `TauCeti.crossedCocycleFunctor.ι_coordinateDiagram_map`: a transition morphism sends the `i`-th
  coordinate to the universal crossed cocycle evaluated at the image of the `i`-th letter.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramHomEquiv_map_comp`: the transition morphisms
  restrict crossed cocycles.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramHomEquiv_gaugeCoaction_comp`: on points the
  gauge coaction is the gauge action.
* `TauCeti.crossedCocycleFunctor.coordinateDiagram_map_comp_gaugeCoaction`: the transition
  morphisms commute with the gauge coactions.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramColimitHomEquiv_apply_mark` and
  `TauCeti.crossedCocycleFunctor.ι_app_comp_coordinateDiagramColimitHomEquiv_symm`: the cocycle
  of `Γ` classified by a morphism out of the colimit, and the morphism classifying a cocycle of
  `Γ`, restricted to each marked tuple.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), §VIII.3.2 and Proposition VIII.3.5.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u u₁ w

namespace TauCeti.crossedCocycleFunctor

open CrossedCocycle

noncomputable section

variable {C : Type u} [Category.{v} C] (P : C ⥤ GrpCat.{u₁}) {Γ : Type w} [Group Γ]
  (φ : ∀ B, Γ →* MulAut (P.obj B))
  (hφ : ∀ ⦃B B' : C⦄ (f : B ⟶ B') (γ : Γ) (n : P.obj B),
    P.map f (φ B γ n) = φ B' γ (P.map f n))
  {A : C} (e : (P ⋙ forget GrpCat).CorepresentableBy A) [HasFiniteCoproducts C]

/-- The action of the free group of a marked tuple `X` on the points of `P`, through the mark of
`X`. -/
abbrev markedAction (X : MarkedTuple Γ) (B : C) : FreeGroup (Fin X.rank) →* MulAut (P.obj B) :=
  (φ B).comp X.mark

/-- The universal `n`-tuple of points of `P`, with values in the coproduct of `n` copies of `A`:
its `j`-th point is the point classified by the `j`-th coprojection. For affine groups it is the
tuple of coordinate projections `Hⁿ → H`. -/
def universalTuple (n : ℕ) (j : Fin n) : P.obj (∐ fun _ : Fin n ↦ A) :=
  e.homEquiv (Sigma.ι (fun _ : Fin n ↦ A) j)

/-- A morphism `g` out of the coproduct sends the `j`-th point of the universal tuple to the point
classified by the `j`-th coprojection followed by `g`. -/
theorem map_universalTuple {n : ℕ} {B : C} (g : (∐ fun _ : Fin n ↦ A) ⟶ B) (j : Fin n) :
    P.map g (universalTuple P e n j) = e.homEquiv (Sigma.ι (fun _ : Fin n ↦ A) j ≫ g) :=
  (e.homEquiv_comp g _).symm

/-- The morphism out of the coproduct that classifies the tuple `x` sends the universal tuple to
`x`. -/
@[simp]
theorem map_desc_universalTuple {n : ℕ} {B : C} (x : Fin n → P.obj B) (j : Fin n) :
    P.map (Sigma.desc fun i ↦ e.homEquiv.symm (x i)) (universalTuple P e n j) = x j := by
  rw [map_universalTuple, Sigma.ι_comp_desc, Equiv.apply_symm_apply]

/-- The twisted coordinate diagram on the marked tuples in `Γ`. At `X = (n, u)` it is the coproduct
of `n` copies of `A`, the coordinate ring of `Hⁿ`. A word map `f : X ⟶ Y` sends the `i`-th copy of
`A` to the point obtained by evaluating the word `f (x_i)` on the universal tuple of `Y`, with the
crossed cocycle for the action through `Y.mark`. -/
-- Exposed: consumers compose the transition morphisms with the coprojections `Sigma.ι`, which needs
-- the objects to unfold to the coproducts.
@[expose]
def coordinateDiagram : MarkedTuple Γ ⥤ C where
  obj X := ∐ fun _ : Fin X.rank ↦ A
  map {_ Y} f := Sigma.desc fun i ↦ e.homEquiv.symm
    (MonoidHom.wordMap (H := P.obj (∐ fun _ : Fin Y.rank ↦ A)) (markedAction P φ Y _)
      f.toMonoidHom (universalTuple P e Y.rank) i)
  map_id X := Sigma.hom_ext _ _ fun i ↦ by simp [universalTuple]
  map_comp {X Y Z} f g := Sigma.hom_ext _ _ fun i ↦ by
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, e.homEquiv_symm_comp]
    congr 1
    -- The map of `P ⋙ forget` is the underlying function of the map of `P`.
    change _ = P.map _ _
    rw [← Function.comp_apply (f := P.map _),
      ← MonoidHom.wordMap_comp_left (β := markedAction P φ Y _) _ _ fun _ _ ↦ hφ _ _ _]
    have hx : (P.map (Sigma.desc fun i ↦ e.homEquiv.symm (MonoidHom.wordMap
        (H := P.obj (∐ fun _ : Fin Z.rank ↦ A)) (markedAction P φ Z _) g.toMonoidHom
        (universalTuple P e Z.rank) i)) ∘
        universalTuple P e Y.rank) =
        MonoidHom.wordMap (markedAction P φ Z _) g.toMonoidHom (universalTuple P e Z.rank) :=
      funext (map_desc_universalTuple P e _)
    have hα : markedAction P φ Y (∐ fun _ : Fin Z.rank ↦ A) =
        (markedAction P φ Z _).comp g.toMonoidHom := by
      simp only [markedAction, MonoidHom.comp_assoc, MarkedTuple.Hom.mark_comp]
    rw [hx, hα, MonoidHom.wordMap_wordMap, MarkedTuple.comp_toMonoidHom]

/-- The value of the coordinate diagram at `X` is the coproduct of `X.rank` copies of `A`. -/
@[simp]
theorem coordinateDiagram_obj (X : MarkedTuple Γ) :
    (coordinateDiagram P φ hφ e).obj X = ∐ fun _ : Fin X.rank ↦ A :=
  (rfl)

/-- A transition morphism of the coordinate diagram is the morphism out of the coproduct given by
the evaluations of the words on the universal tuple. -/
theorem coordinateDiagram_map {X Y : MarkedTuple Γ} (f : X ⟶ Y) :
    (coordinateDiagram P φ hφ e).map f = Sigma.desc fun i ↦ e.homEquiv.symm
      (MonoidHom.wordMap (H := P.obj (∐ fun _ : Fin Y.rank ↦ A)) (markedAction P φ Y _)
        f.toMonoidHom (universalTuple P e Y.rank) i) :=
  (rfl)

/-- The morphisms out of the value of the coordinate diagram at a marked tuple `X` are the crossed
cocycles of the free group of `X`, for the action through `X.mark`. This is the corepresentation
`TauCeti.crossedCocycleFunctor.corepresentableBySigma` of these cocycles by the coproduct. -/
def coordinateDiagramHomEquiv (X : MarkedTuple Γ) {B : C} :
    ((coordinateDiagram P φ hφ e).obj X ⟶ B) ≃ CrossedCocycle (markedAction P φ X B) :=
  (corepresentableBySigma P (markedAction P φ X) (fun _ _ f _ n ↦ hφ f _ n) e).homEquiv

/-- The cocycle classified by a morphism `g` takes on the `i`-th letter the point classified by the
`i`-th coprojection followed by `g`. -/
@[simp]
theorem coordinateDiagramHomEquiv_apply_of (X : MarkedTuple Γ) {B : C}
    (g : (coordinateDiagram P φ hφ e).obj X ⟶ B) (i : Fin X.rank) :
    coordinateDiagramHomEquiv P φ hφ e X g (FreeGroup.of i) =
      e.homEquiv (Sigma.ι (fun _ : Fin X.rank ↦ A) i ≫ g) :=
  corepresentableBySigma_homEquiv_apply_of P _ _ e g i

/-- The morphism classifying a crossed cocycle `z` classifies the value of `z` on each letter. -/
theorem coordinateDiagramHomEquiv_symm_apply (X : MarkedTuple Γ) {B : C}
    (z : CrossedCocycle (markedAction P φ X B)) :
    (coordinateDiagramHomEquiv P φ hφ e X).symm z =
      Sigma.desc fun i ↦ e.homEquiv.symm (z (FreeGroup.of i)) :=
  corepresentableBySigma_homEquiv_symm_apply P _ _ e z

/-- The classifying bijections are natural: the cocycle classified by `g ≫ g'` is the image under
`P.map g'` of the cocycle classified by `g`. -/
theorem coordinateDiagramHomEquiv_comp (X : MarkedTuple Γ) {B B' : C}
    (g : (coordinateDiagram P φ hφ e).obj X ⟶ B) (g' : B ⟶ B') :
    coordinateDiagramHomEquiv P φ hφ e X (g ≫ g') =
      (coordinateDiagramHomEquiv P φ hφ e X g).map (α' := markedAction P φ X B') (P.map g').hom
        fun _ _ ↦ hφ g' _ _ :=
  (corepresentableBySigma P (markedAction P φ X) (fun _ _ f _ n ↦ hφ f _ n) e).homEquiv_comp g' g

/-- The crossed cocycle classified by a morphism `g` is the image under `P.map g` of the universal
crossed cocycle, the one classified by the identity. -/
theorem coordinateDiagramHomEquiv_apply (X : MarkedTuple Γ) {B : C}
    (g : (coordinateDiagram P φ hφ e).obj X ⟶ B) (w : FreeGroup (Fin X.rank)) :
    coordinateDiagramHomEquiv P φ hφ e X g w =
      P.map g (coordinateDiagramHomEquiv P φ hφ e X (𝟙 _) w) := by
  conv_lhs => rw [← Category.id_comp g, coordinateDiagramHomEquiv_comp, map_apply]

/-- Two crossed cocycles of a free group for equal actions agree if they agree on the letters. The
actions need not be syntactically equal, as for the actions through the marks of two marked tuples
related by a word map. -/
private theorem apply_eq_of_apply_of_eq {H : Type*} [Group H] {I : Type*}
    {α α' : FreeGroup I →* MulAut H} (h : α = α') {c : CrossedCocycle α} {c' : CrossedCocycle α'}
    (hc : ∀ i, c (FreeGroup.of i) = c' (FreeGroup.of i)) (w : FreeGroup I) : c w = c' w := by
  subst h
  rw [ext_freeGroup hc]

/-- The universal crossed cocycle of the value at `X` takes the universal tuple as values on the
letters. -/
private theorem coordinateDiagramHomEquiv_id_apply (X : MarkedTuple Γ)
    (w : FreeGroup (Fin X.rank)) :
    coordinateDiagramHomEquiv P φ hφ e X (𝟙 _) w =
      ofFreeGroup (α := markedAction P φ X (∐ fun _ : Fin X.rank ↦ A))
        (universalTuple P e X.rank) w :=
  apply_eq_of_apply_of_eq rfl (fun i ↦ (coordinateDiagramHomEquiv_apply_of P φ hφ e X _ i).trans <|
    (congrArg e.homEquiv (Category.comp_id _)).trans
      (ofFreeGroup_of (α := markedAction P φ X (∐ fun _ : Fin X.rank ↦ A))
        (universalTuple P e X.rank) i).symm) w

/-- **The transition morphisms evaluate words with the universal crossed cocycle.** A word map
`f : X ⟶ Y` sends the `i`-th coordinate to the value at the word `f (x_i)` of the universal crossed
cocycle of the free group of `Y`. For the word `x_j x_k` this value is `c(x_j) · u(x_j)(c(x_k))`,
not the product `c(x_j) c(x_k)`. -/
@[simp, reassoc]
theorem ι_coordinateDiagram_map {X Y : MarkedTuple Γ} (f : X ⟶ Y) (i : Fin X.rank) :
    Sigma.ι (fun _ : Fin X.rank ↦ A) i ≫ (coordinateDiagram P φ hφ e).map f =
      e.homEquiv.symm
        (coordinateDiagramHomEquiv P φ hφ e Y (𝟙 _) (f.toMonoidHom (FreeGroup.of i))) := by
  rw [coordinateDiagram_map, coordinateDiagramHomEquiv_id_apply, ← MonoidHom.wordMap_apply]
  exact Sigma.ι_comp_desc _ i

/-- **The transition morphisms restrict crossed cocycles.** For a word map `f : X ⟶ Y` and a
morphism `g` out of the value at `Y`, the cocycle classified by `T(f) ≫ g` is the restriction along
`f` of the cocycle classified by `g`. -/
@[simp]
theorem coordinateDiagramHomEquiv_map_comp {X Y : MarkedTuple Γ} (f : X ⟶ Y) {B : C}
    (g : (coordinateDiagram P φ hφ e).obj Y ⟶ B) (w : FreeGroup (Fin X.rank)) :
    coordinateDiagramHomEquiv P φ hφ e X ((coordinateDiagram P φ hφ e).map f ≫ g) w =
      coordinateDiagramHomEquiv P φ hφ e Y g (f.toMonoidHom w) := by
  refine (apply_eq_of_apply_of_eq (c' := (coordinateDiagramHomEquiv P φ hφ e Y g).comap
    f.toMonoidHom) ?_ (fun i ↦ ?_) w).trans (comap_apply _ _ w)
  · simp only [markedAction, MonoidHom.comp_assoc, MarkedTuple.Hom.mark_comp]
  -- The coprojection lands in the unfolded coproduct while `T(f)` starts at the value of the
  -- diagram, so the composites are regrouped by terms rather than by `rw`.
  calc coordinateDiagramHomEquiv P φ hφ e X ((coordinateDiagram P φ hφ e).map f ≫ g)
          (FreeGroup.of i)
      _ = e.homEquiv ((Sigma.ι (fun _ : Fin X.rank ↦ A) i ≫ (coordinateDiagram P φ hφ e).map f) ≫
          g) :=
        (coordinateDiagramHomEquiv_apply_of P φ hφ e X _ i).trans
          (congrArg e.homEquiv (Category.assoc _ _ _).symm)
      _ = e.homEquiv (e.homEquiv.symm (coordinateDiagramHomEquiv P φ hφ e Y (𝟙 _)
          (f.toMonoidHom (FreeGroup.of i))) ≫ g) :=
        congrArg (fun h ↦ e.homEquiv (h ≫ g)) (ι_coordinateDiagram_map P φ hφ e f i)
      _ = _ := by
        rw [e.homEquiv_symm_comp, Equiv.apply_symm_apply, comap_apply,
          coordinateDiagramHomEquiv_apply P φ hφ e Y g]
        rfl

/-! ### The gauge coaction -/

/-- The gauge coaction `T X ⟶ A ⨿ T X` of the value of the coordinate diagram at `X`. It
corepresents the gauge action `(h, c) ↦ h • c` of the points of `P` on the crossed cocycles of the
free group of `X`. For affine groups it is the coaction of `O(H)` on `O(Hⁿ)` for the action
`(x_i) ↦ (h x_i u(x_i)(h)⁻¹)`. -/
def gaugeCoaction (X : MarkedTuple Γ) :
    (coordinateDiagram P φ hφ e).obj X ⟶ A ⨿ (coordinateDiagram P φ hφ e).obj X :=
  (coordinateDiagramHomEquiv P φ hφ e X).symm
    (id (α := P.obj (A ⨿ (coordinateDiagram P φ hφ e).obj X)) (e.homEquiv coprod.inl) •
      coordinateDiagramHomEquiv P φ hφ e X coprod.inr)

/-- **On points the gauge coaction is the gauge action.** The cocycle classified by the gauge
coaction followed by `g` is the gauge transform of the cocycle classified by `coprod.inr ≫ g` by the
point classified by `coprod.inl ≫ g`. -/
theorem coordinateDiagramHomEquiv_gaugeCoaction_comp (X : MarkedTuple Γ) {B : C}
    (g : A ⨿ (coordinateDiagram P φ hφ e).obj X ⟶ B) :
    coordinateDiagramHomEquiv P φ hφ e X (gaugeCoaction P φ hφ e X ≫ g) =
      id (α := P.obj B) (e.homEquiv (coprod.inl ≫ g)) •
        coordinateDiagramHomEquiv P φ hφ e X (coprod.inr ≫ g) := by
  rw [coordinateDiagramHomEquiv_comp, gaugeCoaction, Equiv.apply_symm_apply,
    CrossedCocycle.map_smul, e.homEquiv_comp, coordinateDiagramHomEquiv_comp]
  rfl

/-- **The transition morphisms commute with the gauge coactions.** -/
theorem coordinateDiagram_map_comp_gaugeCoaction {X Y : MarkedTuple Γ} (f : X ⟶ Y) :
    (coordinateDiagram P φ hφ e).map f ≫ gaugeCoaction P φ hφ e Y =
      gaugeCoaction P φ hφ e X ≫ coprod.map (𝟙 A) ((coordinateDiagram P φ hφ e).map f) := by
  apply (coordinateDiagramHomEquiv P φ hφ e X).injective
  rw [coordinateDiagramHomEquiv_gaugeCoaction_comp, coprod.inl_map, Category.id_comp,
    coprod.inr_map]
  ext w
  rw [coordinateDiagramHomEquiv_map_comp, CrossedCocycle.smul_apply,
    coordinateDiagramHomEquiv_map_comp, gaugeCoaction, Equiv.apply_symm_apply,
    CrossedCocycle.smul_apply]
  simp

/-! ### The colimit corepresents the crossed cocycles of `Γ` -/

section Colimit

variable {P φ hφ e} {s : Cocone (coordinateDiagram P φ hφ e)}

/-- The marked tuple of a finite family of elements of `Γ`. -/
private abbrev tuple {n : ℕ} (γ : Fin n → Γ) : MarkedTuple Γ :=
  ⟨n, FreeGroup.lift γ⟩

/-- The value at `γ` of the crossed cocycle of `Γ` classified by a morphism `g` out of the colimit:
the value at the letter of the cocycle classified at the one-letter tuple `(γ)`. -/
private def colimitCocycleFun {B : C} (g : s.pt ⟶ B) (γ : Γ) : P.obj B :=
  coordinateDiagramHomEquiv P φ hφ e (tuple fun _ : Fin 1 ↦ γ) (s.ι.app _ ≫ g) (FreeGroup.of 0)

/-- At every marked tuple, the cocycle classified by `s.ι.app X ≫ g` is the composite of
`colimitCocycleFun g` with the mark of `X`. -/
private theorem colimitCocycleFun_mark {B : C} (g : s.pt ⟶ B) (X : MarkedTuple Γ)
    (w : FreeGroup (Fin X.rank)) :
    colimitCocycleFun g (X.mark w) = coordinateDiagramHomEquiv P φ hφ e X (s.ι.app X ≫ g) w := by
  let k : tuple (fun _ : Fin 1 ↦ X.mark w) ⟶ X :=
    { toMonoidHom := FreeGroup.lift fun _ ↦ w
      mark_comp := FreeGroup.ext_hom _ _ fun _ ↦ by simp [tuple] }
  rw [colimitCocycleFun, ← s.w k, Category.assoc, coordinateDiagramHomEquiv_map_comp]
  simp [k]

/-- The crossed cocycle of `Γ` classified by a morphism out of the colimit. -/
private def colimitCocycle {B : C} (g : s.pt ⟶ B) : CrossedCocycle (φ B) where
  toFun := colimitCocycleFun g
  map_mul' γ δ := by
    have h := colimitCocycleFun_mark g (tuple ![γ, δ])
    have hγ : γ = (tuple ![γ, δ]).mark (FreeGroup.of 0) := by simp [tuple]
    have hδ : δ = (tuple ![γ, δ]).mark (FreeGroup.of 1) := by simp [tuple]
    have hγδ : γ * δ = (tuple ![γ, δ]).mark (FreeGroup.of 0 * FreeGroup.of 1) := by
      rw [map_mul, ← hγ, ← hδ]
    rw [hγδ, h, apply_mul, ← h, ← h]
    simp [tuple]

/-- **The colimit of the coordinate diagram classifies the crossed cocycles of `Γ`.** The morphisms
from a colimit of the coordinate diagram to `B` are the crossed cocycles of `Γ` with values in
`P(B)`. On the marked tuple `X`, the cocycle classified by `g`
restricts along the mark of `X` to the cocycle classified by `s.ι.app X ≫ g`. -/
def coordinateDiagramColimitHomEquiv (hs : IsColimit s) {B : C} :
    (s.pt ⟶ B) ≃ CrossedCocycle (φ B) where
  toFun := colimitCocycle
  invFun d := hs.desc
    { pt := B
      ι :=
        { app X := (coordinateDiagramHomEquiv P φ hφ e X).symm (d.comap X.mark)
          naturality X Y k := (coordinateDiagramHomEquiv P φ hφ e X).injective <| ext fun w ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            rw [coordinateDiagramHomEquiv_map_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
              comap_apply, comap_apply, MarkedTuple.mark_toMonoidHom_apply] } }
  left_inv g := hs.hom_ext fun X ↦ (coordinateDiagramHomEquiv P φ hφ e X).injective <|
    ext fun w ↦ by
      rw [hs.fac, Equiv.apply_symm_apply, comap_apply]
      exact colimitCocycleFun_mark g X w
  right_inv d := ext fun γ ↦ by
    -- The cocycle classified by a morphism out of the colimit is `colimitCocycle`, whose values are
    -- `colimitCocycleFun`.
    change colimitCocycleFun _ γ = d γ
    rw [colimitCocycleFun, hs.fac]
    simp [tuple]

/-- The cocycle of `Γ` classified by a morphism `g` out of the colimit, at the image of a word `w`
under the mark of a marked tuple `X`, is the value at `w` of the cocycle classified by
`s.ι.app X ≫ g`. -/
theorem coordinateDiagramColimitHomEquiv_apply_mark (hs : IsColimit s) {B : C} (g : s.pt ⟶ B)
    (X : MarkedTuple Γ) (w : FreeGroup (Fin X.rank)) :
    coordinateDiagramColimitHomEquiv hs g (X.mark w) =
      coordinateDiagramHomEquiv P φ hφ e X (s.ι.app X ≫ g) w :=
  colimitCocycleFun_mark g X w

/-- The morphism classifying a crossed cocycle `d` of `Γ`, restricted to the marked tuple `X`,
classifies the restriction of `d` along the mark of `X`. -/
@[simp]
theorem ι_app_comp_coordinateDiagramColimitHomEquiv_symm (hs : IsColimit s) {B : C}
    (d : CrossedCocycle (φ B)) (X : MarkedTuple Γ) :
    s.ι.app X ≫ (coordinateDiagramColimitHomEquiv hs).symm d =
      (coordinateDiagramHomEquiv P φ hφ e X).symm (d.comap X.mark) :=
  hs.fac _ X

/-- The classifying bijection of the colimit is natural: the cocycle classified by `g ≫ g'` is the
image under `P.map g'` of the cocycle classified by `g`. -/
theorem coordinateDiagramColimitHomEquiv_comp (hs : IsColimit s) {B B' : C} (g : s.pt ⟶ B)
    (g' : B ⟶ B') :
    coordinateDiagramColimitHomEquiv hs (g ≫ g') =
      (coordinateDiagramColimitHomEquiv hs g).map (α' := φ B') (P.map g').hom
        fun _ _ ↦ hφ g' _ _ :=
  ext fun γ ↦ by
    rw [map_apply]
    -- The cocycle classified by a morphism out of the colimit is `colimitCocycle`, whose values are
    -- `colimitCocycleFun`.
    change colimitCocycleFun (g ≫ g') γ = (P.map g').hom (colimitCocycleFun g γ)
    rw [colimitCocycleFun, colimitCocycleFun, ← Category.assoc, coordinateDiagramHomEquiv_comp,
      map_apply]

/-- A colimit of the coordinate diagram corepresents the functor of crossed cocycles of `Γ` with
values in `P`. For `C` the category of commutative algebras and `P` the
points of an affine group `H`, it is the coordinate ring of the scheme `Z¹(Γ, H)`. -/
def corepresentableByCoordinateDiagramColimit (hs : IsColimit s) :
    (crossedCocycleFunctor P φ hφ).CorepresentableBy s.pt where
  homEquiv := coordinateDiagramColimitHomEquiv hs
  homEquiv_comp g' g := coordinateDiagramColimitHomEquiv_comp hs g g'

/-- The bijection of `corepresentableByCoordinateDiagramColimit` is
`coordinateDiagramColimitHomEquiv`. -/
@[simp]
theorem corepresentableByCoordinateDiagramColimit_homEquiv (hs : IsColimit s) {B : C} :
    (corepresentableByCoordinateDiagramColimit hs).homEquiv (Y := B) =
      coordinateDiagramColimitHomEquiv hs :=
  (rfl)

end Colimit

end

end TauCeti.crossedCocycleFunctor

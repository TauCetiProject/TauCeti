/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Functor
public import TauCeti.GroupTheory.CrossedCocycle.GaugeCoaction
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
`Γ`, from `X` to a marked tuple `Y = (m, u′ : F_m → Γ)`, restricts the cocycles of `F_m` to
cocycles of `F_n`. The corresponding morphism `T X ⟶ T Y` sends the `i`-th coordinate to the
evaluation of the universal crossed cocycle `c` of `F_m` at the word `v (x_i)`. Because the action
is twisted, the word `x_j x_k` of `F_m` evaluates to `c(x_j) · u′(x_j)(c(x_k))` rather than to the
product `c(x_j) c(x_k)`. This file assembles these morphisms into the diagram `coordinateDiagram`,
indexed by the category of marked tuples, and proves:

* the transition morphisms restrict crossed cocycles along the word maps;
* they are compatible with the gauge coactions `T X ⟶ A ⨿ T X` of
  `TauCeti.crossedCocycleFunctor.gaugeCoaction`, which corepresent the gauge action `(h, c) ↦ h • c`
  of the points of `P` on crossed cocycles;
* every colimit of the diagram corepresents the crossed cocycles of `Γ` itself. For `C` the
  category of commutative algebras this says that the colimit of the coordinate rings `O(Hⁿ)` over
  the marked tuples in `Γ` is the coordinate ring of the scheme `Z¹(Γ, H)` of crossed cocycles.

Taking gauge invariants stagewise gives the diagram whose colimit Fargues and Scholze call the
excursion algebra.

## Main definitions

* `TauCeti.crossedCocycleFunctor.coordinateDiagram`: the diagram `X ↦ ∐ A` on the marked tuples
  in `Γ`.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramι`: the coprojections `A ⟶ T X`.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramCorepresentableBy` and
  `TauCeti.crossedCocycleFunctor.coordinateDiagramHomEquiv`: morphisms out of the value at `X`
  are the crossed cocycles of `F_n` for the action through `u`.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramColimitHomEquiv` and
  `TauCeti.crossedCocycleFunctor.corepresentableByCoordinateDiagramColimit`: a colimit of the
  diagram corepresents the crossed cocycles of `Γ`.

## Main results

* `TauCeti.crossedCocycleFunctor.ι_coordinateDiagram_map`: a transition morphism sends the `i`-th
  coordinate to the universal crossed cocycle evaluated at the image of the `i`-th letter.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramHomEquiv_map_comp`: the transition morphisms
  restrict crossed cocycles.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramι_gaugeCoaction`: the gauge coaction on
  coordinates, `x_i ↦ h x_i u(x_i)(h)⁻¹`.
* `TauCeti.crossedCocycleFunctor.coordinateDiagram_map_comp_gaugeCoaction` and
  `TauCeti.crossedCocycleFunctor.ι_app_comp_gaugeCoaction`: the transition morphisms and the
  coprojections to a colimit commute with the gauge coactions.
* `TauCeti.crossedCocycleFunctor.coordinateDiagramColimitHomEquiv_apply`,
  `TauCeti.crossedCocycleFunctor.coordinateDiagramColimitHomEquiv_apply_mark` and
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
  {A : C} (e : (P ⋙ forget GrpCat).CorepresentableBy A)
  [∀ n : ℕ, HasCoproduct fun _ : Fin n ↦ A]

/-- The action of the free group of a marked tuple `X` on the points of `P`, through the mark of
`X`. -/
abbrev markedAction (X : MarkedTuple Γ) (B : C) : FreeGroup (Fin X.rank) →* MulAut (P.obj B) :=
  (φ B).comp X.mark

/-- The twisted coordinate diagram on the marked tuples in `Γ`. At `X = (n, u)` it is the coproduct
of `n` copies of `A`, the coordinate ring of `Hⁿ`. A word map `f : X ⟶ Y` sends the `i`-th copy of
`A` to the point obtained by evaluating the word `f (x_i)` on the universal tuple of `Y`, with the
crossed cocycle for the action through `Y.mark`. The universal tuple is the tuple of points
classified by the identity under `Functor.CorepresentableBy.coproduct`, the corepresentation of
tuples of points by the coproduct. -/
def coordinateDiagram : MarkedTuple Γ ⥤ C where
  obj X := ∐ fun _ : Fin X.rank ↦ A
  map {_ Y} f := Sigma.desc fun i ↦ e.homEquiv.symm
    (MonoidHom.wordMap (H := P.obj (∐ fun _ : Fin Y.rank ↦ A)) (markedAction P φ Y _)
      f.toMonoidHom ((Functor.CorepresentableBy.coproduct fun _ : Fin Y.rank ↦ e).homEquiv (𝟙 _)) i)
  map_id X := Sigma.hom_ext _ _ fun i ↦ by simp
  map_comp {X Y Z} f g := Sigma.hom_ext _ _ fun i ↦ by
    rw [Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, e.homEquiv_symm_comp]
    congr 1
    -- The map of `P ⋙ forget` is the underlying function of the map of `P`.
    change _ = P.map _ _
    rw [← Function.comp_apply (f := P.map _),
      ← MonoidHom.wordMap_comp_left (H := P.obj (∐ fun _ : Fin Y.rank ↦ A))
        (β := markedAction P φ Y _)
        (x := (Functor.CorepresentableBy.coproduct fun _ : Fin Y.rank ↦ e).homEquiv (𝟙 _)) _ _
        fun _ _ ↦ hφ _ _ _]
    -- The universal tuple of `Y` is the universal element of the corepresentation of tuples by
    -- the coproduct, so the morphism classifying a tuple sends it to that tuple.
    have hx : (P.map (Sigma.desc fun i ↦ e.homEquiv.symm (MonoidHom.wordMap
        (H := P.obj (∐ fun _ : Fin Z.rank ↦ A)) (markedAction P φ Z _) g.toMonoidHom
        ((Functor.CorepresentableBy.coproduct fun _ : Fin Z.rank ↦ e).homEquiv (𝟙 _)) i)) ∘
        ((Functor.CorepresentableBy.coproduct fun _ : Fin Y.rank ↦ e).homEquiv (𝟙 _))) =
        MonoidHom.wordMap (markedAction P φ Z _) g.toMonoidHom
          ((Functor.CorepresentableBy.coproduct fun _ : Fin Z.rank ↦ e).homEquiv (𝟙 _)) := by
      rw [← Functor.CorepresentableBy.coproduct_homEquiv_symm_apply]
      exact ((Functor.CorepresentableBy.coproduct fun _ : Fin Y.rank ↦ e).homEquiv_eq _).symm.trans
        (Equiv.apply_symm_apply _ _)
    have hα : markedAction P φ Y (∐ fun _ : Fin Z.rank ↦ A) =
        (markedAction P φ Z _).comp g.toMonoidHom :=
      ((φ _).comp_mark_comp_toMonoidHom g).symm
    rw [hx, hα, MonoidHom.wordMap_wordMap (H := P.obj (∐ fun _ : Fin Z.rank ↦ A))
      (x := (Functor.CorepresentableBy.coproduct fun _ : Fin Z.rank ↦ e).homEquiv (𝟙 _)),
      MarkedTuple.comp_toMonoidHom]

/-- The value of the coordinate diagram at `X` is the coproduct of `X.rank` copies of `A`. -/
@[simp]
theorem coordinateDiagram_obj (X : MarkedTuple Γ) :
    (coordinateDiagram P φ hφ e).obj X = ∐ fun _ : Fin X.rank ↦ A :=
  (rfl)

/-- A transition morphism of the coordinate diagram is the morphism out of the coproduct given by
the evaluations of the words on the universal tuple. -/
private theorem coordinateDiagram_map {X Y : MarkedTuple Γ} (f : X ⟶ Y) :
    (coordinateDiagram P φ hφ e).map f = Sigma.desc fun i ↦ e.homEquiv.symm
      (MonoidHom.wordMap (H := P.obj (∐ fun _ : Fin Y.rank ↦ A)) (markedAction P φ Y _)
        f.toMonoidHom
          ((Functor.CorepresentableBy.coproduct fun _ : Fin Y.rank ↦ e).homEquiv (𝟙 _)) i) :=
  (rfl)

/-- The `i`-th coprojection `A ⟶ T X` into the value of the coordinate diagram at `X`. -/
def coordinateDiagramι (X : MarkedTuple Γ) (i : Fin X.rank) :
    A ⟶ (coordinateDiagram P φ hφ e).obj X :=
  Sigma.ι (fun _ : Fin X.rank ↦ A) i

/-- Two morphisms out of the value of the coordinate diagram at `X` agree if they agree on every
coprojection. -/
@[ext]
theorem coordinateDiagram_hom_ext {X : MarkedTuple Γ} {B : C}
    {g g' : (coordinateDiagram P φ hφ e).obj X ⟶ B}
    (h : ∀ i, coordinateDiagramι P φ hφ e X i ≫ g = coordinateDiagramι P φ hφ e X i ≫ g') :
    g = g' :=
  Sigma.hom_ext _ _ h

/-- Under the identification of the value at `X` with the coproduct of `X.rank` copies of `A`, the
`i`-th coprojection `coordinateDiagramι` is the coprojection `Sigma.ι` of the coproduct. -/
@[reassoc (attr := simp)]
theorem coordinateDiagramι_eqToHom (X : MarkedTuple Γ) (i : Fin X.rank) :
    coordinateDiagramι P φ hφ e X i ≫ eqToHom (coordinateDiagram_obj P φ hφ e X) =
      Sigma.ι (fun _ : Fin X.rank ↦ A) i :=
  Category.comp_id _

/-- The value of the coordinate diagram at a marked tuple `X` corepresents the crossed cocycles of
the free group of `X`, for the action through `X.mark`. This is the corepresentation
`TauCeti.crossedCocycleFunctor.corepresentableBySigma` of these cocycles by the coproduct. -/
def coordinateDiagramCorepresentableBy (X : MarkedTuple Γ) :
    (crossedCocycleFunctor P (markedAction P φ X) fun _ _ f _ n ↦ hφ f _ n).CorepresentableBy
      ((coordinateDiagram P φ hφ e).obj X) :=
  corepresentableBySigma P (markedAction P φ X) (fun _ _ f _ n ↦ hφ f _ n) e

/-- The morphisms out of the value of the coordinate diagram at a marked tuple `X` are the crossed
cocycles of the free group of `X`, for the action through `X.mark`. -/
def coordinateDiagramHomEquiv (X : MarkedTuple Γ) {B : C} :
    ((coordinateDiagram P φ hφ e).obj X ⟶ B) ≃ CrossedCocycle (markedAction P φ X B) :=
  (coordinateDiagramCorepresentableBy P φ hφ e X).homEquiv

/-- The bijection of `coordinateDiagramCorepresentableBy` is `coordinateDiagramHomEquiv`. -/
@[simp]
theorem coordinateDiagramCorepresentableBy_homEquiv (X : MarkedTuple Γ) {B : C} :
    (coordinateDiagramCorepresentableBy P φ hφ e X).homEquiv (Y := B) =
      coordinateDiagramHomEquiv P φ hφ e X :=
  (rfl)

/-- The cocycle classified by a morphism `g` takes on the `i`-th letter the point classified by the
`i`-th coprojection followed by `g`. -/
@[simp]
theorem coordinateDiagramHomEquiv_apply_of (X : MarkedTuple Γ) {B : C}
    (g : (coordinateDiagram P φ hφ e).obj X ⟶ B) (i : Fin X.rank) :
    coordinateDiagramHomEquiv P φ hφ e X g (FreeGroup.of i) =
      e.homEquiv (coordinateDiagramι P φ hφ e X i ≫ g) :=
  corepresentableBySigma_homEquiv_apply_of P _ _ e g i

/-- The morphism classifying a crossed cocycle `z` classifies the value of `z` on each letter. -/
@[reassoc (attr := simp)]
theorem ι_comp_coordinateDiagramHomEquiv_symm (X : MarkedTuple Γ) {B : C}
    (z : CrossedCocycle (markedAction P φ X B)) (i : Fin X.rank) :
    coordinateDiagramι P φ hφ e X i ≫ (coordinateDiagramHomEquiv P φ hφ e X).symm z =
      e.homEquiv.symm (z (FreeGroup.of i)) :=
  e.homEquiv.injective <| by
    rw [← coordinateDiagramHomEquiv_apply_of, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The classifying bijections are natural: the cocycle classified by `g ≫ g'` is the image under
`P.map g'` of the cocycle classified by `g`. -/
theorem coordinateDiagramHomEquiv_comp (X : MarkedTuple Γ) {B B' : C}
    (g : (coordinateDiagram P φ hφ e).obj X ⟶ B) (g' : B ⟶ B') :
    coordinateDiagramHomEquiv P φ hφ e X (g ≫ g') =
      (coordinateDiagramHomEquiv P φ hφ e X g).map (α' := markedAction P φ X B') (P.map g').hom
        fun _ _ ↦ hφ g' _ _ :=
  ((coordinateDiagramCorepresentableBy P φ hφ e X).homEquiv_comp g' g).trans
    (crossedCocycleFunctor_map_eq_map _ _ _ g' _)

/-- The crossed cocycle classified by a morphism `g` is the image under `P.map g` of the universal
crossed cocycle, the one classified by the identity. -/
theorem coordinateDiagramHomEquiv_apply (X : MarkedTuple Γ) {B : C}
    (g : (coordinateDiagram P φ hφ e).obj X ⟶ B) (w : FreeGroup (Fin X.rank)) :
    coordinateDiagramHomEquiv P φ hφ e X g w =
      P.map g (coordinateDiagramHomEquiv P φ hφ e X (𝟙 _) w) :=
  (congrArg (fun c : CrossedCocycle (markedAction P φ X B) ↦ c w)
    (((coordinateDiagramCorepresentableBy P φ hφ e X).homEquiv_eq g).trans
      (crossedCocycleFunctor_map_eq_map _ _ _ g _))).trans (map_apply _ _ _ w)

/-- The universal crossed cocycle of the value at `X` takes the universal tuple as values on the
letters. -/
private theorem coordinateDiagramHomEquiv_id_apply (X : MarkedTuple Γ)
    (w : FreeGroup (Fin X.rank)) :
    coordinateDiagramHomEquiv P φ hφ e X (𝟙 _) w =
      ofFreeGroup (α := markedAction P φ X (∐ fun _ : Fin X.rank ↦ A))
        ((Functor.CorepresentableBy.coproduct fun _ : Fin X.rank ↦ e).homEquiv (𝟙 _)) w :=
  apply_eq_apply_of_freeGroup rfl (fun i ↦
    (coordinateDiagramHomEquiv_apply_of P φ hφ e X _ i).trans <|
      (congrFun (Functor.CorepresentableBy.coproduct_homEquiv_apply (fun _ ↦ e) (𝟙 _)) i).symm.trans
        (ofFreeGroup_of (α := markedAction P φ X (∐ fun _ : Fin X.rank ↦ A))
          ((Functor.CorepresentableBy.coproduct fun _ : Fin X.rank ↦ e).homEquiv (𝟙 _)) i).symm) w

/-- **The transition morphisms evaluate words with the universal crossed cocycle.** A word map
`f : X ⟶ Y` sends the `i`-th coordinate to the value at the word `f (x_i)` of the universal crossed
cocycle `c` of the free group of `Y = (m, u′)`. For the word `x_j x_k` this value is
`c(x_j) · u′(x_j)(c(x_k))`, not the product `c(x_j) c(x_k)`. -/
@[reassoc (attr := simp)]
theorem ι_coordinateDiagram_map {X Y : MarkedTuple Γ} (f : X ⟶ Y) (i : Fin X.rank) :
    coordinateDiagramι P φ hφ e X i ≫ (coordinateDiagram P φ hφ e).map f =
      e.homEquiv.symm
        (coordinateDiagramHomEquiv P φ hφ e Y (𝟙 _) (f.toMonoidHom (FreeGroup.of i))) := by
  rw [coordinateDiagram_map, coordinateDiagramHomEquiv_id_apply,
    ← MonoidHom.wordMap_apply (α := markedAction P φ Y _)
      (x := (Functor.CorepresentableBy.coproduct fun _ : Fin Y.rank ↦ e).homEquiv (𝟙 _))]
  exact Sigma.ι_comp_desc _ i

/-- **The transition morphisms restrict crossed cocycles.** For a word map `f : X ⟶ Y` and a
morphism `g` out of the value at `Y`, the cocycle classified by `T(f) ≫ g` is the restriction along
`f` of the cocycle classified by `g`. -/
@[simp]
theorem coordinateDiagramHomEquiv_map_comp {X Y : MarkedTuple Γ} (f : X ⟶ Y) {B : C}
    (g : (coordinateDiagram P φ hφ e).obj Y ⟶ B) (w : FreeGroup (Fin X.rank)) :
    coordinateDiagramHomEquiv P φ hφ e X ((coordinateDiagram P φ hφ e).map f ≫ g) w =
      coordinateDiagramHomEquiv P φ hφ e Y g (f.toMonoidHom w) := by
  refine (apply_eq_apply_of_freeGroup (c' := (coordinateDiagramHomEquiv P φ hφ e Y g).comap
    f.toMonoidHom) ((φ B).comp_mark_comp_toMonoidHom f).symm (fun i ↦ ?_) w).trans
    (comap_apply _ _ w)
  rw [coordinateDiagramHomEquiv_apply_of, ι_coordinateDiagram_map_assoc, comap_apply,
    coordinateDiagramHomEquiv_apply P φ hφ e Y g]
  -- The point classified by `e.homEquiv.symm x ≫ g` is `P.map g x`.
  exact (e.homEquiv_comp g _).trans (congrArg (P.map g) (e.homEquiv.apply_symm_apply _))

/-! ### The gauge coaction -/

/-- **The gauge coaction on coordinates.** The gauge coaction of the value at `X` sends the `i`-th
coordinate `x_i` to `h x_i u(x_i)(h)⁻¹`, where `h` is the point classified by `coprod.inl` and `x_i`
the point classified by the `i`-th coprojection followed by `coprod.inr`. -/
@[reassoc (attr := simp)]
theorem coordinateDiagramι_gaugeCoaction (X : MarkedTuple Γ)
    [HasBinaryCoproduct A ((coordinateDiagram P φ hφ e).obj X)] (i : Fin X.rank) :
    coordinateDiagramι P φ hφ e X i ≫
        gaugeCoaction P (markedAction P φ X) _ e (coordinateDiagramCorepresentableBy P φ hφ e X) =
      e.homEquiv.symm (id (α := P.obj (A ⨿ (coordinateDiagram P φ hφ e).obj X))
        (e.homEquiv coprod.inl) *
          id (α := P.obj (A ⨿ (coordinateDiagram P φ hφ e).obj X))
            (e.homEquiv (coordinateDiagramι P φ hφ e X i ≫ coprod.inr)) *
          (φ _ (X.mark (FreeGroup.of i)) (e.homEquiv coprod.inl))⁻¹) :=
  e.homEquiv.injective <| (coordinateDiagramHomEquiv_apply_of P φ hφ e X _ i).symm.trans <|
    (homEquiv_gaugeCoaction_apply P _ _ e _ (FreeGroup.of i)).trans <|
      (congrArg (fun x ↦ _ * x * _)
        (coordinateDiagramHomEquiv_apply_of P φ hφ e X coprod.inr i)).trans
          (e.homEquiv.apply_symm_apply _).symm

/-- **The transition morphisms commute with the gauge coactions.** -/
@[reassoc]
theorem coordinateDiagram_map_comp_gaugeCoaction {X Y : MarkedTuple Γ}
    [HasBinaryCoproduct A ((coordinateDiagram P φ hφ e).obj X)]
    [HasBinaryCoproduct A ((coordinateDiagram P φ hφ e).obj Y)] (f : X ⟶ Y) :
    (coordinateDiagram P φ hφ e).map f ≫
        gaugeCoaction P (markedAction P φ Y) _ e (coordinateDiagramCorepresentableBy P φ hφ e Y) =
      gaugeCoaction P (markedAction P φ X) _ e (coordinateDiagramCorepresentableBy P φ hφ e X) ≫
        coprod.map (𝟙 A) ((coordinateDiagram P φ hφ e).map f) :=
  comp_gaugeCoaction P _ _ e _ _ _ _ f.toMonoidHom
    (fun B w ↦ congrArg (φ B) (MarkedTuple.mark_toMonoidHom_apply f w)) _
    fun g w ↦ coordinateDiagramHomEquiv_map_comp P φ hφ e f g w

/-! ### The colimit corepresents the crossed cocycles of `Γ` -/

section Colimit

variable {P φ hφ e} {s : Cocone (coordinateDiagram P φ hφ e)}

/-- The value at `γ` of the crossed cocycle of `Γ` classified by a morphism `g` out of the colimit:
the value at the letter of the cocycle classified at the one-letter tuple `(γ)`. -/
private def colimitCocycleFun {B : C} (g : s.pt ⟶ B) (γ : Γ) : P.obj B :=
  coordinateDiagramHomEquiv P φ hφ e (MarkedTuple.ofFn fun _ : Fin 1 ↦ γ) (s.ι.app _ ≫ g)
    (FreeGroup.of 0)

/-- At every marked tuple, the cocycle classified by `s.ι.app X ≫ g` is the composite of
`colimitCocycleFun g` with the mark of `X`. -/
private theorem colimitCocycleFun_mark {B : C} (g : s.pt ⟶ B) (X : MarkedTuple Γ)
    (w : FreeGroup (Fin X.rank)) :
    colimitCocycleFun g (X.mark w) = coordinateDiagramHomEquiv P φ hφ e X (s.ι.app X ≫ g) w := by
  let k : MarkedTuple.ofFn (fun _ : Fin 1 ↦ X.mark w) ⟶ X :=
    { toMonoidHom := FreeGroup.lift fun _ ↦ w
      mark_comp := FreeGroup.ext_hom _ _ fun _ ↦ by simp }
  rw [colimitCocycleFun, ← s.w k, Category.assoc, coordinateDiagramHomEquiv_map_comp]
  simp [k]

/-- The crossed cocycle of `Γ` classified by a morphism out of the colimit. -/
private def colimitCocycle {B : C} (g : s.pt ⟶ B) : CrossedCocycle (φ B) where
  toFun := colimitCocycleFun g
  map_mul' γ δ := by
    have h := colimitCocycleFun_mark g (MarkedTuple.ofFn ![γ, δ])
    have hγ : γ = (MarkedTuple.ofFn ![γ, δ]).mark (FreeGroup.of 0) := by simp
    have hδ : δ = (MarkedTuple.ofFn ![γ, δ]).mark (FreeGroup.of 1) := by simp
    have hγδ : γ * δ = (MarkedTuple.ofFn ![γ, δ]).mark (FreeGroup.of 0 * FreeGroup.of 1) := by
      rw [map_mul, ← hγ, ← hδ]
    rw [hγδ, h, apply_mul, ← h, ← h]
    simp

/-- The values of `colimitCocycle g` are those of `colimitCocycleFun g`. -/
private theorem colimitCocycle_apply {B : C} (g : s.pt ⟶ B) (γ : Γ) :
    colimitCocycle g γ = colimitCocycleFun g γ :=
  rfl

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
    rw [colimitCocycle_apply, colimitCocycleFun, hs.fac]
    simp

/-- The cocycle of `Γ` classified by a morphism `g` out of the colimit takes at `γ` the value at the
letter of the cocycle classified at the one-letter marked tuple `(γ)`. -/
theorem coordinateDiagramColimitHomEquiv_apply (hs : IsColimit s) {B : C} (g : s.pt ⟶ B) (γ : Γ) :
    coordinateDiagramColimitHomEquiv hs g γ =
      coordinateDiagramHomEquiv P φ hφ e (MarkedTuple.ofFn fun _ : Fin 1 ↦ γ) (s.ι.app _ ≫ g)
        (FreeGroup.of 0) :=
  (rfl)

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
@[reassoc (attr := simp)]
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
    rw [map_apply, coordinateDiagramColimitHomEquiv_apply, coordinateDiagramColimitHomEquiv_apply,
      ← Category.assoc, coordinateDiagramHomEquiv_comp, map_apply]

/-- A colimit of the coordinate diagram corepresents the functor of crossed cocycles of `Γ` with
values in `P`. For `C` the category of commutative algebras and `P` the
points of an affine group `H`, it is the coordinate ring of the scheme `Z¹(Γ, H)`. -/
def corepresentableByCoordinateDiagramColimit (hs : IsColimit s) :
    (crossedCocycleFunctor P φ hφ).CorepresentableBy s.pt where
  homEquiv := coordinateDiagramColimitHomEquiv hs
  homEquiv_comp g' g := (coordinateDiagramColimitHomEquiv_comp hs g g').trans
    (crossedCocycleFunctor_map_eq_map P φ hφ g' _).symm

/-- The bijection of `corepresentableByCoordinateDiagramColimit` is
`coordinateDiagramColimitHomEquiv`. -/
@[simp]
theorem corepresentableByCoordinateDiagramColimit_homEquiv (hs : IsColimit s) {B : C} :
    (corepresentableByCoordinateDiagramColimit hs).homEquiv (Y := B) =
      coordinateDiagramColimitHomEquiv hs :=
  (rfl)

/-- **The coprojections to a colimit commute with the gauge coactions**, for the gauge coaction of
the colimit as the object corepresenting the crossed cocycles of `Γ`. -/
@[reassoc]
theorem ι_app_comp_gaugeCoaction (hs : IsColimit s) (X : MarkedTuple Γ)
    [HasBinaryCoproduct A ((coordinateDiagram P φ hφ e).obj X)] [HasBinaryCoproduct A s.pt] :
    s.ι.app X ≫ gaugeCoaction P φ hφ e (corepresentableByCoordinateDiagramColimit hs) =
      gaugeCoaction P (markedAction P φ X) _ e (coordinateDiagramCorepresentableBy P φ hφ e X) ≫
        coprod.map (X := s.pt) (𝟙 A) (s.ι.app X) :=
  -- The codomain of `s.ι.app X` is a constant functor applied to `X`; naming it `s.pt` lets the
  -- instance `HasBinaryCoproduct A s.pt` be found.
  comp_gaugeCoaction (T' := s.pt) P _ _ e _ _ _ _ X.mark (fun _ _ ↦ rfl) _
    fun g w ↦ (coordinateDiagramColimitHomEquiv_apply_mark hs g X w).symm

end Colimit

end

end TauCeti.crossedCocycleFunctor

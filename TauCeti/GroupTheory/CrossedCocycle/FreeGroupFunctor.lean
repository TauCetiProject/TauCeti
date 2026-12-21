/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Yoneda.Cofan
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# Crossed cocycles of a free group as a corepresentable functor

Let `P` be a functor from a category `C` to groups, and let the free group `FreeGroup I` act on each
group `P(X)` compatibly with the maps of `P`. A crossed cocycle of a free group is determined by its
values on the generators, and these values are arbitrary. So the functor of crossed cocycles
`X ↦ Z¹(FreeGroup I, P(X))` is isomorphic to the functor of `I`-tuples of points of `P`. The actions
need not be trivial.

If the points of `P` are corepresented by an object `A`, then the crossed cocycles are therefore
corepresented by a coproduct of `I` copies of `A`. For `C` the opposite of a category of
algebras and `P` the points of an affine group with coordinate algebra `O(Ĥ)`, the coproduct is the
tensor power of `O(Ĥ)`: crossed cocycles of `F_n` form the affine space `Ĥⁿ`.

## Main definitions

* `TauCeti.crossedCocycleFunctor.freeGroupIso`: evaluation at the generators, as a natural
  isomorphism to the functor of `I`-tuples of points of `P`.
* `TauCeti.crossedCocycleFunctor.corepresentableByCofan`: if the points of `P` are corepresented
  by `A`, the crossed cocycles are corepresented by the point of a colimit cofan of `I` copies
  of `A`.
* `TauCeti.crossedCocycleFunctor.corepresentableBySigma`: the same for the coproduct `∐ _ : I, A`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Section VIII.3.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u u₁ w

namespace TauCeti.crossedCocycleFunctor

variable {C : Type u} [Category.{v} C] {I : Type w} (P : C ⥤ _root_.GrpCat.{u₁})
  (φ : ∀ X, FreeGroup I →* MulAut (P.obj X))
  (hφ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (γ : FreeGroup I) (n : P.obj X),
    P.map f (φ X γ n) = φ Y γ (P.map f n))

/-- Evaluation at the generators, as a natural isomorphism from the functor of crossed cocycles of
`FreeGroup I` with values in `P` to the functor of `I`-tuples of points of `P`. -/
def freeGroupIso :
    crossedCocycleFunctor P φ hφ ≅ FunctorToTypes.pi fun _ : I ↦ P ⋙ forget _root_.GrpCat :=
  NatIso.ofComponents (fun X ↦ (CrossedCocycle.freeGroupEquiv (α := φ X)).toIso)
    fun {X Y} f ↦ ConcreteCategory.hom_ext _ _ fun (c : CrossedCocycle (φ X)) ↦ funext fun i ↦ by
      change CrossedCocycle.freeGroupEquiv (α := φ Y) ((crossedCocycleFunctor P φ hφ).map f c) i =
        (P.map f).hom (CrossedCocycle.freeGroupEquiv (α := φ X) c i)
      rw [crossedCocycleFunctor_map_eq_map, CrossedCocycle.freeGroupEquiv_apply,
        CrossedCocycle.freeGroupEquiv_apply, CrossedCocycle.map_apply]

/-- The isomorphism `freeGroupIso` evaluates a crossed cocycle at the generators. -/
@[simp]
theorem freeGroupIso_hom_app_apply (X : C) (c : CrossedCocycle (φ X)) :
    (freeGroupIso P φ hφ).hom.app X c = CrossedCocycle.freeGroupEquiv c :=
  (rfl)

/-- The inverse of `freeGroupIso` extends a tuple of points to the crossed cocycle with these values
on the generators. -/
@[simp]
theorem freeGroupIso_inv_app_apply (X : C) (x : I → P.obj X) :
    (freeGroupIso P φ hφ).inv.app X x = CrossedCocycle.ofFreeGroup (α := φ X) x :=
  CrossedCocycle.freeGroupEquiv_symm_apply x

variable {A : C} (e : (P ⋙ forget _root_.GrpCat).CorepresentableBy A)

/-- If the points of `P` are corepresented by `A` and `c` is a colimit cofan of `I` copies of `A`,
then the crossed cocycles of `FreeGroup I` with values in `P` are corepresented by the point of
`c`. A morphism `f` classifies the cocycle whose value on the generator `i` is the point that
`c.inj i ≫ f` classifies. -/
def corepresentableByCofan (c : Cofan fun _ : I ↦ A) (hc : IsColimit c) :
    (crossedCocycleFunctor P φ hφ).CorepresentableBy c.pt where
  homEquiv {B} := (Functor.CorepresentableBy.cofan (fun _ ↦ e) c hc).homEquiv.trans
    (CrossedCocycle.freeGroupEquiv (α := φ B)).symm
  homEquiv_comp {B B'} g f := CrossedCocycle.ext_freeGroup fun i ↦ by
    have key (B : C) (f : c.pt ⟶ B) : (CrossedCocycle.freeGroupEquiv (α := φ B)).symm
        ((Functor.CorepresentableBy.cofan (fun _ ↦ e) c hc).homEquiv f) (FreeGroup.of i) =
          e.homEquiv (c.inj i ≫ f) := by
      rw [Functor.CorepresentableBy.cofan_homEquiv_apply]
      exact (congrArg (· (FreeGroup.of i)) (CrossedCocycle.freeGroupEquiv_symm_apply (α := φ B)
        fun j ↦ e.homEquiv (c.inj j ≫ f))).trans (CrossedCocycle.ofFreeGroup_of _ i)
    change (CrossedCocycle.freeGroupEquiv (α := φ B')).symm
        ((Functor.CorepresentableBy.cofan (fun _ ↦ e) c hc).homEquiv (f ≫ g)) (FreeGroup.of i) =
      (((CrossedCocycle.freeGroupEquiv (α := φ B)).symm
        ((Functor.CorepresentableBy.cofan (fun _ ↦ e) c hc).homEquiv f)).map (P.map g).hom
          (hφ g)) (FreeGroup.of i)
    rw [CrossedCocycle.map_apply, key, key, ← Category.assoc, e.homEquiv_comp]
    rfl

/-- The cocycle that a morphism `f` classifies takes the value classified by `c.inj i ≫ f` on the
generator `i`. -/
@[simp]
theorem freeGroupEquiv_corepresentableByCofan_homEquiv (c : Cofan fun _ : I ↦ A)
    (hc : IsColimit c) {B : C} (f : c.pt ⟶ B) :
    CrossedCocycle.freeGroupEquiv (α := φ B)
        ((corepresentableByCofan P φ hφ e c hc).homEquiv f) =
      fun i ↦ e.homEquiv (c.inj i ≫ f) :=
  ((CrossedCocycle.freeGroupEquiv (α := φ B)).apply_symm_apply _).trans
    (Functor.CorepresentableBy.cofan_homEquiv_apply _ c hc f)

/-- If the points of `P` are corepresented by `A` and the coproduct of `I` copies of `A` exists,
then the crossed cocycles of `FreeGroup I` with values in `P` are corepresented by this
coproduct. -/
noncomputable def corepresentableBySigma [HasCoproduct fun _ : I ↦ A] :
    (crossedCocycleFunctor P φ hφ).CorepresentableBy (∐ fun _ : I ↦ A) :=
  corepresentableByCofan P φ hφ e _ (coproductIsCoproduct _)

/-- The cocycle that a morphism `f` out of the coproduct classifies takes the value classified by
`Sigma.ι _ i ≫ f` on the generator `i`. -/
@[simp]
theorem freeGroupEquiv_corepresentableBySigma_homEquiv [HasCoproduct fun _ : I ↦ A] {B : C}
    (f : (∐ fun _ : I ↦ A) ⟶ B) :
    CrossedCocycle.freeGroupEquiv (α := φ B) ((corepresentableBySigma P φ hφ e).homEquiv f) =
      fun i ↦ e.homEquiv (Sigma.ι (fun _ : I ↦ A) i ≫ f) :=
  freeGroupEquiv_corepresentableByCofan_homEquiv P φ hφ e _ _ f

end TauCeti.crossedCocycleFunctor

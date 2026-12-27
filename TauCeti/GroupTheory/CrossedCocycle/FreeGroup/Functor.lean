/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Yoneda.Cofan
public import TauCeti.GroupTheory.CrossedCocycle.FreeGroup.Basic
public import TauCeti.GroupTheory.CrossedCocycle.Functor
import TauCeti.CategoryTheory.Yoneda

/-!
# Crossed cocycles of a free group as a corepresentable functor

Let `P` be a functor from a category `C` to groups, and let the free group `FreeGroup I` act on each
group `P(X)` compatibly with the maps of `P`. A crossed cocycle of a free group is determined by its
values on the generators, and these values are arbitrary. So the functor of crossed cocycles
`X ↦ Z¹(FreeGroup I, P(X))` is isomorphic to the functor of `I`-tuples of points of `P`. The actions
need not be trivial.

If the points of `P` are corepresented by an object `A`, and the coproduct of `I` copies of `A`
exists in `C`, then this coproduct corepresents the crossed cocycles. For `C` the category of
commutative algebras over a base ring and `P` the points of an affine group with coordinate algebra
`O(H)`, the coproduct is the tensor power of `O(H)`: crossed cocycles of `F_n` form the affine
scheme `Hⁿ`.

## Main definitions

* `TauCeti.crossedCocycleFunctor.freeGroupIso`: evaluation at the generators, as a natural
  isomorphism to the functor of `I`-tuples of points of `P`.
* `TauCeti.crossedCocycleFunctor.corepresentableByCofan`: if the points of `P` are corepresented
  by `A`, the crossed cocycles are corepresented by the point of a colimit cofan of `I` copies
  of `A`.
* `TauCeti.crossedCocycleFunctor.corepresentableBySigma`: the same for the coproduct `∐ _ : I, A`.

## Main results

* `TauCeti.crossedCocycleFunctor.freeGroupEquiv_ofIso_freeGroupIso_symm_homEquiv` and
  `TauCeti.crossedCocycleFunctor.ofIso_freeGroupIso_symm_homEquiv_symm`: if `Z` corepresents the
  `I`-tuples of points, transport along `freeGroupIso` gives a corepresentation of the crossed
  cocycles by `Z`; these describe it on the generators.
* `TauCeti.crossedCocycleFunctor.corepresentableByCofan_homEquiv_apply_of` and
  `TauCeti.crossedCocycleFunctor.corepresentableBySigma_homEquiv_apply_of`: the values on the
  generators of the cocycle that a morphism classifies.
* `TauCeti.crossedCocycleFunctor.corepresentableByCofan_homEquiv_symm_apply` and
  `TauCeti.crossedCocycleFunctor.corepresentableBySigma_homEquiv_symm_apply`: the morphism that
  classifies a crossed cocycle.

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
      -- The composites in `Type` unfold to function application, the tuple functor maps
      -- entrywise, and `forget` sends `P.map f` to its underlying function. The rewrites below
      -- cannot see through these wrappers, so `change` states the goal on points.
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

section Transport

variable {Z : C}
  (E : (FunctorToTypes.pi fun _ : I ↦ P ⋙ forget _root_.GrpCat).CorepresentableBy Z)

-- Not `simp`: `simp` rewrites the left side first, by the lemmas on `ofIso`.
/-- Let `Z` corepresent the tuples of points. The cocycle that a morphism `f` classifies has on the
generators the values of the tuple that `f` classifies. -/
theorem freeGroupEquiv_ofIso_freeGroupIso_symm_homEquiv {B : C} (f : Z ⟶ B) :
    CrossedCocycle.freeGroupEquiv (α := φ B)
        ((E.ofIso (freeGroupIso P φ hφ).symm).homEquiv f) = E.homEquiv f :=
  (congrArg (CrossedCocycle.freeGroupEquiv (α := φ B))
    ((E.ofIso_homEquiv_apply (freeGroupIso P φ hφ).symm f).trans
      (freeGroupIso_inv_app_apply P φ hφ B _))).trans
    (CrossedCocycle.freeGroupEquiv_ofFreeGroup (α := φ B) _)

-- Not `simp`: `simp` rewrites the left side first, by the lemmas on `ofIso`.
/-- Let `Z` corepresent the tuples of points. The morphism that classifies a crossed cocycle `z`
classifies the tuple of the values of `z` on the generators. -/
theorem ofIso_freeGroupIso_symm_homEquiv_symm {B : C} (z : CrossedCocycle (φ B)) :
    (E.ofIso (freeGroupIso P φ hφ).symm).homEquiv.symm z =
      E.homEquiv.symm fun i ↦ z (FreeGroup.of i) :=
  (E.ofIso_homEquiv_symm_apply (freeGroupIso P φ hφ).symm z).trans <|
    congrArg E.homEquiv.symm <| (freeGroupIso_hom_app_apply P φ hφ B z).trans <|
      funext (CrossedCocycle.freeGroupEquiv_apply z)

end Transport

variable {A : C} (e : (P ⋙ forget _root_.GrpCat).CorepresentableBy A)

/-- If the points of `P` are corepresented by `A` and `c` is a colimit cofan of `I` copies of `A`,
then the crossed cocycles of `FreeGroup I` with values in `P` are corepresented by the point of
`c`: transport the corepresentation of tuples along `freeGroupIso`. -/
def corepresentableByCofan (c : Cofan fun _ : I ↦ A) (hc : IsColimit c) :
    (crossedCocycleFunctor P φ hφ).CorepresentableBy c.pt :=
  (Functor.CorepresentableBy.cofan (fun _ ↦ e) c hc).ofIso (freeGroupIso P φ hφ).symm

/-- The cocycle that a morphism `f` classifies takes the value classified by `c.inj i ≫ f` on the
generator `i`. -/
@[simp]
theorem freeGroupEquiv_corepresentableByCofan_homEquiv (c : Cofan fun _ : I ↦ A)
    (hc : IsColimit c) {B : C} (f : c.pt ⟶ B) :
    CrossedCocycle.freeGroupEquiv (α := φ B)
        ((corepresentableByCofan P φ hφ e c hc).homEquiv f) =
      fun i ↦ e.homEquiv (c.inj i ≫ f) := by
  rw [corepresentableByCofan]
  exact (freeGroupEquiv_ofIso_freeGroupIso_symm_homEquiv P φ hφ _ f).trans
    (Functor.CorepresentableBy.cofan_homEquiv_apply _ c hc f)

/-- The value on the generator `i` of the cocycle that a morphism `f` classifies. -/
@[simp]
theorem corepresentableByCofan_homEquiv_apply_of (c : Cofan fun _ : I ↦ A) (hc : IsColimit c)
    {B : C} (f : c.pt ⟶ B) (i : I) :
    DFunLike.coe (F := CrossedCocycle (φ B))
        ((corepresentableByCofan P φ hφ e c hc).homEquiv f) (FreeGroup.of i) =
      e.homEquiv (c.inj i ≫ f) :=
  (CrossedCocycle.freeGroupEquiv_apply (α := φ B) _ i).symm.trans
    (congrFun (freeGroupEquiv_corepresentableByCofan_homEquiv P φ hφ e c hc f) i)

/-- The morphism that classifies a crossed cocycle `z` is the morphism out of `c.pt` that
classifies the value of `z` on each generator. -/
@[simp]
theorem corepresentableByCofan_homEquiv_symm_apply (c : Cofan fun _ : I ↦ A) (hc : IsColimit c)
    {B : C} (z : CrossedCocycle (φ B)) :
    (corepresentableByCofan P φ hφ e c hc).homEquiv.symm z =
      Cofan.IsColimit.desc hc fun i ↦ e.homEquiv.symm (z (FreeGroup.of i)) := by
  rw [corepresentableByCofan]
  exact (ofIso_freeGroupIso_symm_homEquiv_symm P φ hφ _ z).trans
    (Functor.CorepresentableBy.cofan_homEquiv_symm_apply (fun _ ↦ e) c hc _)

/-- If the points of `P` are corepresented by `A` and the coproduct of `I` copies of `A` exists,
then the crossed cocycles of `FreeGroup I` with values in `P` are corepresented by this
coproduct. -/
noncomputable def corepresentableBySigma [HasCoproduct fun _ : I ↦ A] :
    (crossedCocycleFunctor P φ hφ).CorepresentableBy (∐ fun _ : I ↦ A) :=
  (Functor.CorepresentableBy.coproduct fun _ ↦ e).ofIso (freeGroupIso P φ hφ).symm

/-- The cocycle that a morphism `f` out of the coproduct classifies takes the value classified by
`Sigma.ι _ i ≫ f` on the generator `i`. -/
@[simp]
theorem freeGroupEquiv_corepresentableBySigma_homEquiv [HasCoproduct fun _ : I ↦ A] {B : C}
    (f : (∐ fun _ : I ↦ A) ⟶ B) :
    CrossedCocycle.freeGroupEquiv (α := φ B) ((corepresentableBySigma P φ hφ e).homEquiv f) =
      fun i ↦ e.homEquiv (Sigma.ι (fun _ : I ↦ A) i ≫ f) := by
  rw [corepresentableBySigma]
  exact (freeGroupEquiv_ofIso_freeGroupIso_symm_homEquiv P φ hφ _ f).trans
    (Functor.CorepresentableBy.coproduct_homEquiv_apply _ f)

/-- The value on the generator `i` of the cocycle that a morphism `f` out of the coproduct
classifies. -/
@[simp]
theorem corepresentableBySigma_homEquiv_apply_of [HasCoproduct fun _ : I ↦ A] {B : C}
    (f : (∐ fun _ : I ↦ A) ⟶ B) (i : I) :
    DFunLike.coe (F := CrossedCocycle (φ B))
        ((corepresentableBySigma P φ hφ e).homEquiv f) (FreeGroup.of i) =
      e.homEquiv (Sigma.ι (fun _ : I ↦ A) i ≫ f) :=
  (CrossedCocycle.freeGroupEquiv_apply (α := φ B) _ i).symm.trans
    (congrFun (freeGroupEquiv_corepresentableBySigma_homEquiv P φ hφ e f) i)

/-- The morphism out of the coproduct that classifies a crossed cocycle `z` is the morphism that
classifies the value of `z` on each generator. -/
@[simp]
theorem corepresentableBySigma_homEquiv_symm_apply [HasCoproduct fun _ : I ↦ A] {B : C}
    (z : CrossedCocycle (φ B)) :
    (corepresentableBySigma P φ hφ e).homEquiv.symm z =
      Sigma.desc fun i ↦ e.homEquiv.symm (z (FreeGroup.of i)) := by
  rw [corepresentableBySigma]
  exact (ofIso_freeGroupIso_symm_homEquiv_symm P φ hφ _ z).trans
    (Functor.CorepresentableBy.coproduct_homEquiv_symm_apply (fun _ ↦ e) _)

end TauCeti.crossedCocycleFunctor

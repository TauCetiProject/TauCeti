/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import TauCeti.GroupTheory.CrossedCocycle.Functor

/-!
# The gauge coaction on an object corepresenting crossed cocycles

Let `P` be a functor from a category `C` to groups whose points are corepresented by an object `A`,
and let a monoid `Δ` act on each group `P(B)` compatibly with the maps of `P`. The points of `P`
act on crossed cocycles by gauge, `(h • c)(δ) = h * c(δ) * (δ • h)⁻¹`. If an object `T`
corepresents the crossed cocycles, this action is corepresented by a morphism `T ⟶ A ⨿ T`, the
gauge coaction. For `C` the category of commutative algebras and `P` the points of an affine
group `H`, it is the coaction of `O(H)` on the coordinate ring of the scheme `Z¹(Δ, H)` for the
gauge action of `H`.

## Main definitions

* `TauCeti.crossedCocycleFunctor.gaugeCoaction`: the gauge coaction `T ⟶ A ⨿ T`.

## Main results

* `TauCeti.crossedCocycleFunctor.homEquiv_gaugeCoaction_comp`: on points the gauge coaction is the
  gauge action.
* `TauCeti.crossedCocycleFunctor.homEquiv_gaugeCoaction_apply` and
  `TauCeti.crossedCocycleFunctor.homEquiv_gaugeCoaction_comp_apply`: the values of the classified
  cocycles, `δ ↦ h * c δ * (δ • h)⁻¹`.
* `TauCeti.crossedCocycleFunctor.comp_gaugeCoaction`: a morphism of corepresenting objects that
  restricts crossed cocycles along a map of the acting monoids commutes with the gauge coactions.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), §VIII.3.2.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u u₁ w w'

namespace TauCeti.crossedCocycleFunctor

noncomputable section

variable {C : Type u} [Category.{v} C] (P : C ⥤ GrpCat.{u₁}) {Δ : Type w} [Monoid Δ]
  (ψ : ∀ B, Δ →* MulAut (P.obj B))
  (hψ : ∀ ⦃B B' : C⦄ (f : B ⟶ B') (δ : Δ) (n : P.obj B),
    P.map f (ψ B δ n) = ψ B' δ (P.map f n))
  {A : C} (e : (P ⋙ forget GrpCat).CorepresentableBy A)
  {T : C} (E : (crossedCocycleFunctor P ψ hψ).CorepresentableBy T) [HasBinaryCoproduct A T]

/-- The gauge coaction `T ⟶ A ⨿ T` of an object `T` corepresenting the crossed cocycles. It
classifies the gauge transform of the cocycle classified by `coprod.inr` by the point classified by
`coprod.inl`, so it corepresents the gauge action `(h, c) ↦ h • c` of the points of `P`. -/
def gaugeCoaction : T ⟶ A ⨿ T :=
  E.homEquiv.symm <| HSMul.hSMul (α := P.obj (A ⨿ T)) (β := CrossedCocycle (ψ (A ⨿ T)))
    (e.homEquiv coprod.inl) (E.homEquiv coprod.inr)

/-- The cocycle classified by the gauge coaction is the gauge transform
`δ ↦ h * c δ * (δ • h)⁻¹` of the cocycle `c` classified by `coprod.inr` by the point `h` classified
by `coprod.inl`. -/
@[simp]
theorem homEquiv_gaugeCoaction_apply (δ : Δ) :
    DFunLike.coe (F := CrossedCocycle (ψ (A ⨿ T))) (E.homEquiv (gaugeCoaction P ψ hψ e E)) δ =
      id (α := P.obj (A ⨿ T)) (e.homEquiv coprod.inl) *
        DFunLike.coe (F := CrossedCocycle (ψ (A ⨿ T))) (E.homEquiv coprod.inr) δ *
          (ψ (A ⨿ T) δ (e.homEquiv coprod.inl))⁻¹ :=
  (DFunLike.congr_fun (F := CrossedCocycle (ψ (A ⨿ T))) (Equiv.apply_symm_apply E.homEquiv _)
    δ).trans (CrossedCocycle.smul_apply _ _ δ)

/-- **On points the gauge coaction is the gauge action.** The cocycle classified by the gauge
coaction followed by `g` is the gauge transform of the cocycle classified by `coprod.inr ≫ g` by the
point classified by `coprod.inl ≫ g`. -/
@[simp]
theorem homEquiv_gaugeCoaction_comp {B : C} (g : A ⨿ T ⟶ B) :
    E.homEquiv (gaugeCoaction P ψ hψ e E ≫ g) =
      HSMul.hSMul (α := P.obj B) (β := CrossedCocycle (ψ B))
        (e.homEquiv (coprod.inl ≫ g)) (E.homEquiv (coprod.inr ≫ g)) :=
  (E.homEquiv_comp g _).trans <| (crossedCocycleFunctor_map_eq_map P ψ hψ g _).trans <|
    (congrArg (CrossedCocycle.map (P.map g).hom (hψ g)) (E.homEquiv.apply_symm_apply _)).trans <|
      (CrossedCocycle.map_smul (P.map g).hom (hψ g) _ _).trans <|
        congrArg₂ (HSMul.hSMul (α := P.obj B) (β := CrossedCocycle (ψ B)))
          (e.homEquiv_comp g _).symm
          ((E.homEquiv_comp g _).trans (crossedCocycleFunctor_map_eq_map P ψ hψ g _)).symm

/-- The cocycle classified by the gauge coaction followed by `g` takes at `δ` the value
`h * c δ * (δ • h)⁻¹`, for the cocycle `c` classified by `coprod.inr ≫ g` and the point `h`
classified by `coprod.inl ≫ g`. -/
theorem homEquiv_gaugeCoaction_comp_apply {B : C} (g : A ⨿ T ⟶ B) (δ : Δ) :
    DFunLike.coe (F := CrossedCocycle (ψ B)) (E.homEquiv (gaugeCoaction P ψ hψ e E ≫ g)) δ =
      id (α := P.obj B) (e.homEquiv (coprod.inl ≫ g)) *
        DFunLike.coe (F := CrossedCocycle (ψ B)) (E.homEquiv (coprod.inr ≫ g)) δ *
          (ψ B δ (e.homEquiv (coprod.inl ≫ g)))⁻¹ :=
  (DFunLike.congr_fun (F := CrossedCocycle (ψ B)) (homEquiv_gaugeCoaction_comp P ψ hψ e E g)
    δ).trans (CrossedCocycle.smul_apply _ _ δ)

variable {Δ' : Type w'} [Monoid Δ'] (ψ' : ∀ B, Δ' →* MulAut (P.obj B))
  (hψ' : ∀ ⦃B B' : C⦄ (f : B ⟶ B') (δ : Δ') (n : P.obj B),
    P.map f (ψ' B δ n) = ψ' B' δ (P.map f n))
  {T' : C} (E' : (crossedCocycleFunctor P ψ' hψ').CorepresentableBy T') [HasBinaryCoproduct A T']

/-- **Morphisms that restrict crossed cocycles commute with the gauge coactions.** Let `η` relate
the actions of `Δ` and `Δ'`, and let `t : T ⟶ T'` restrict the crossed cocycles classified by `T'`
along `η`. Then `t` intertwines the gauge coactions. -/
@[reassoc]
theorem comp_gaugeCoaction (η : Δ → Δ') (hη : ∀ B δ, ψ' B (η δ) = ψ B δ) (t : T ⟶ T')
    (ht : ∀ {B : C} (g : T' ⟶ B) (δ : Δ),
      DFunLike.coe (F := CrossedCocycle (ψ B)) (E.homEquiv (t ≫ g)) δ =
        DFunLike.coe (F := CrossedCocycle (ψ' B)) (E'.homEquiv g) (η δ)) :
    t ≫ gaugeCoaction P ψ' hψ' e E' = gaugeCoaction P ψ hψ e E ≫ coprod.map (𝟙 A) t := by
  refine E.homEquiv.injective (CrossedCocycle.ext fun δ ↦ ?_)
  rw [ht, homEquiv_gaugeCoaction_apply, homEquiv_gaugeCoaction_comp_apply, coprod.inl_map,
    Category.id_comp, coprod.inr_map, ht, hη]

end

end TauCeti.crossedCocycleFunctor

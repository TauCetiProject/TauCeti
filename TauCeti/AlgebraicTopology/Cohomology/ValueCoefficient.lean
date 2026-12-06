/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass

/-!
# Changing the cochain values of singular cohomology

The singular cohomology `Hⁿ(X; R, M)` of a space `X` is the cohomology of the complex of morphisms
`Cₙ(X; R) ⟶ M` from the singular chains with coefficients in `R` to the value object `M`. A
morphism `g : M ⟶ M'` of values acts on cochains by postcomposition, and so induces a map
`Hⁿ(X; R, M) ⟶ Hⁿ(X; R, M')` (`TopCat.singularCohomologyValueMap`). It is covariantly functorial in
`g` (`TopCat.singularCohomologyValueMap_id`, `TopCat.singularCohomologyValueMap_comp`) and commutes
with the maps induced by continuous maps (`TopCat.singularCohomologyValueMap_naturality`). An
isomorphism of values induces an isomorphism of cohomology modules
(`TopCat.singularCohomologyValueIso`). This is the covariant counterpart of the change of chain
coefficients `TopCat.singularCohomologyChainCoefficientMap`.

The Kronecker pairing of a class with values changed along `g` is the pairing of the class followed
by `g`, so the same holds for the evaluation on the image of a fundamental class
(`TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyValueMap`).

The main use is the passage between the two integral value modules in use. Characteristic classes
such as Euler and Chern classes are constructed with values in `ULift ℤ`, while the integral
cohomology `TopCat.integralCohomology`, on which the integral cup product and the intersection
pairing live, has values in `ℤ`. Changing the values along `TauCeti.uliftIntIso : ULift ℤ ≅ ℤ`
carries the former to the latter, compatibly with pullbacks and with evaluation on fundamental
classes.

## Main definitions

* `TopCat.singularCohomologyValueMap`: the map on singular cohomology induced by a morphism of
  cochain values.
* `TopCat.singularCohomologyValueIso`: the isomorphism induced by an isomorphism of cochain values.

## Main results

* `TopCat.singularCohomologyValueMap_naturality`: the change of values commutes with pullbacks.
* `TauCeti.HomologicalOrientation.evalFundamentalClass_singularCohomologyValueMap`:
  `⟨g_* c, f_*[N]⟩ = g ⟨c, f_*[N]⟩`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R M M' M'' : C}

/-- The map `Hⁿ(X; R, M) ⟶ Hⁿ(X; R, M')` induced by a morphism `g : M ⟶ M'` of cochain values:
postcomposition of singular cochains with `g`. -/
abbrev singularCohomologyValueMap (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (g : M ⟶ M') (n : ℕ) :
    X.singularCohomology R k M n ⟶ X.singularCohomology R k M' n :=
  HomologicalComplex.homologyMap (((toSSet.obj X).chainComplex R).linearYonedaObjMap k g) n

@[simp]
lemma singularCohomologyValueMap_id (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (M : C) (n : ℕ) :
    X.singularCohomologyValueMap (R := R) k (𝟙 M) n = 𝟙 _ := by
  simp only [singularCohomologyValueMap, ChainComplex.linearYonedaObjMap_id]
  exact HomologicalComplex.homologyMap_id _ _

@[reassoc]
lemma singularCohomologyValueMap_comp (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (g : M ⟶ M') (g' : M' ⟶ M'') (n : ℕ) :
    X.singularCohomologyValueMap (R := R) k (g ≫ g') n =
      X.singularCohomologyValueMap k g n ≫ X.singularCohomologyValueMap k g' n := by
  simp only [singularCohomologyValueMap, ChainComplex.linearYonedaObjMap_comp]
  exact HomologicalComplex.homologyMap_comp _ _ _

/-- The change of cochain values commutes with the maps induced by continuous maps. -/
@[reassoc]
lemma singularCohomologyValueMap_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (k : Type*) [Ring k]
    [Linear k C] (g : M ⟶ M') (n : ℕ) :
    TopCat.singularCohomologyMap f n ≫ X.singularCohomologyValueMap (R := R) k g n =
      Y.singularCohomologyValueMap k g n ≫ TopCat.singularCohomologyMap f n := by
  have h := ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
    (SSet.chainComplexMap (toSSet.map f) R) g
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h.symm).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- The change of cochain values commutes with the maps induced by continuous maps, evaluated at a
class. -/
lemma singularCohomologyValueMap_singularCohomologyMap_apply {X Y : TopCat.{w}} (f : X ⟶ Y)
    (k : Type*) [Ring k] [Linear k C] (g : M ⟶ M') (n : ℕ) (c : Y.singularCohomology R k M n) :
    X.singularCohomologyValueMap k g n (TopCat.singularCohomologyMap f n c) =
      TopCat.singularCohomologyMap f n (Y.singularCohomologyValueMap k g n c) :=
  ConcreteCategory.congr_hom (singularCohomologyValueMap_naturality f k g n) c

/-- The isomorphism `Hⁿ(X; R, M) ≅ Hⁿ(X; R, M')` induced by an isomorphism `e : M ≅ M'` of cochain
values, with underlying map `TopCat.singularCohomologyValueMap`. -/
def singularCohomologyValueIso (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] (e : M ≅ M')
    (n : ℕ) : X.singularCohomology R k M n ≅ X.singularCohomology R k M' n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((((toSSet.obj X).chainComplex R).linearYonedaObjFunctor k).mapIso e)

@[simp]
lemma singularCohomologyValueIso_hom (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (e : M ≅ M') (n : ℕ) :
    (X.singularCohomologyValueIso (R := R) k e n).hom = X.singularCohomologyValueMap k e.hom n :=
  (rfl)

@[simp]
lemma singularCohomologyValueIso_inv (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (e : M ≅ M') (n : ℕ) :
    (X.singularCohomologyValueIso (R := R) k e n).inv = X.singularCohomologyValueMap k e.inv n :=
  (rfl)

end TopCat

namespace TauCeti.HomologicalOrientation

variable {N E : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [CompactSpace N] {n : ℕ} (o : HomologicalOrientation N E n) (hn : Module.finrank ℝ E = n)
  {X : Type} [TopologicalSpace X] {M M' : ModuleCat.{0} ℤ}

/-- **Changing the values of the pairing**, `⟨g_* c, f_*[N]⟩ = g ⟨c, f_*[N]⟩`: for a morphism
`g : M ⟶ M'` of value modules, evaluating on `f_*[N]` the class `c` with values changed along `g`
is applying `g` to the evaluation of `c`. -/
theorem evalFundamentalClass_singularCohomologyValueMap (g : M ⟶ M') (f : C(N, X))
    (c : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ M n) :
    o.evalFundamentalClass hn M' f ((TopCat.of X).singularCohomologyValueMap ℤ g n c) =
      g.hom (o.evalFundamentalClass hn M f c) := by
  rw [evalFundamentalClass_apply, evalFundamentalClass_apply,
    TopCat.singularKronecker_coefficient_naturality]
  -- Both sides apply the composite of the Kronecker map of `c` with `g` to `f_*[N]`.
  rfl

end TauCeti.HomologicalOrientation

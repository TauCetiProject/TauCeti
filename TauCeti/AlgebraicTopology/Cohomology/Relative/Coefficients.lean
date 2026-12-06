/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

/-!
# Changing the coefficients of relative singular cohomology

The singular cohomology `Hⁿ(X, A; R, M)` of a pair is computed from relative singular chains with
coefficients in `R` and cochains with values in `M`. A morphism `f : R' ⟶ R` of chain coefficients
induces `Hⁿ(X, A; R, M) ⟶ Hⁿ(X, A; R', M)` by precomposition with the induced map of relative
chains (`TopPair.singularCohomologyChainCoefficientMap`), the relative counterpart of
`TopCat.singularCohomologyChainCoefficientMap`, and a morphism `g : M ⟶ N` of cochain values induces
`Hⁿ(X, A; R, M) ⟶ Hⁿ(X, A; R, N)` by postcomposition. This file proves that both changes of
coefficients commute with the map `Hⁿ(X, A) ⟶ Hⁿ(X)` to absolute cohomology and with the Kronecker
pairing, and that the change of chain coefficients commutes with the maps induced by maps of pairs,
as `TopPair.singularCohomologyMap_comp_homologyMap_linearYonedaObjMap` says for the cochain values.

Such changes are needed to compare classes computed in different coefficient conventions, for
instance the integral coefficients `ULift ℤ` of Euler classes and fundamental classes with the unit
`ℤ` of `ModuleCat ℤ` in which cap product formulas are stated.

## Main definitions and results

* `TopPair.singularCohomologyChainCoefficientMap`: the change of chain coefficients
  `Hⁿ(X, A; R, M) ⟶ Hⁿ(X, A; R', M)` along `R' ⟶ R`, contravariantly functorial in the coefficient
  morphism, with its naturality in the pair
  (`TopPair.singularCohomologyChainCoefficientMap_naturality`) and its compatibility with the map to
  absolute cohomology (`TopPair.singularCohomologyπ_comp_singularCohomologyChainCoefficientMap`).
* `TopPair.singularCohomologyπ_comp_homologyMap_linearYonedaObjMap`: a change of cochain values
  commutes with the map to absolute cohomology.
* `TopPair.singularKronecker_singularCohomologyChainCoefficientMap` and
  `TopPair.singularKronecker_coefficient_naturality`: `⟨f^*α, x⟩ = ⟨α, f_*x⟩` for a change of
  chain coefficients and `⟨g_*α, x⟩ = g ⟨α, x⟩` for a change of cochain values.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Sections 3.1 and 3.A.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' R'' M N : C}
  (P : TopPair.{w}) (k : Type*) [Ring k] [Linear k C]

/-! ### Changing the chain coefficients -/

/-- The map `Hⁿ(X, A; R, M) ⟶ Hⁿ(X, A; R', M)` induced by a morphism `f : R' ⟶ R` of chain
coefficients: precomposition with the induced map of relative singular chains
`C(X, A; R') ⟶ C(X, A; R)`. -/
abbrev singularCohomologyChainCoefficientMap (M : C) (f : R' ⟶ R) (n : ℕ) :
    P.singularCohomology R k M n ⟶ P.singularCohomology R' k M n :=
  HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
    (((SSetPair.chainComplexFunctor C).map f).app (toSSetPair.obj P)).op) n

@[simp]
lemma singularCohomologyChainCoefficientMap_id (M : C) (n : ℕ) :
    P.singularCohomologyChainCoefficientMap k M (𝟙 R) n = 𝟙 _ := by
  simp only [singularCohomologyChainCoefficientMap, CategoryTheory.Functor.map_id,
    NatTrans.id_app, op_id]
  exact HomologicalComplex.homologyMap_id _ _

@[reassoc]
lemma singularCohomologyChainCoefficientMap_comp (M : C) (f : R'' ⟶ R') (g : R' ⟶ R) (n : ℕ) :
    P.singularCohomologyChainCoefficientMap k M (f ≫ g) n =
      P.singularCohomologyChainCoefficientMap k M g n ≫
        P.singularCohomologyChainCoefficientMap k M f n := by
  simp only [singularCohomologyChainCoefficientMap, Functor.map_comp, NatTrans.comp_app, op_comp]
  exact HomologicalComplex.homologyMap_comp _ _ _

/-- The change of chain coefficients commutes with the maps induced by maps of pairs. -/
@[reassoc]
lemma singularCohomologyChainCoefficientMap_naturality {P P' : TopPair.{w}} (g : P ⟶ P')
    (M : C) (f : R' ⟶ R) (n : ℕ) :
    TopPair.singularCohomologyMap g n ≫ P.singularCohomologyChainCoefficientMap k M f n =
      P'.singularCohomologyChainCoefficientMap k M f n ≫ TopPair.singularCohomologyMap g n := by
  have h := congrArg (fun φ ↦ (TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op)
    (((SSetPair.chainComplexFunctor C).map f).naturality (toSSetPair.map g))
  simp only [op_comp, Functor.map_comp] at h
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h.symm).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- The change of chain coefficients commutes with the map `Hⁿ(X, A) ⟶ Hⁿ(X)` to absolute
cohomology. -/
@[reassoc]
lemma singularCohomologyπ_comp_singularCohomologyChainCoefficientMap (M : C) (f : R' ⟶ R)
    (n : ℕ) :
    P.singularCohomologyπ R k M n ≫ P.fst.singularCohomologyChainCoefficientMap k M f n =
      P.singularCohomologyChainCoefficientMap k M f n ≫ P.singularCohomologyπ R' k M n := by
  have h := congrArg (fun φ ↦ (TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op)
    (NatTrans.congr_app ((SSetPair.chainComplexFunctorπ C).naturality f) (toSSetPair.obj P))
  simp only [NatTrans.comp_app, op_comp, Functor.map_comp] at h
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- **Naturality of the relative Kronecker map in the chain coefficients**, `⟨f^*α, x⟩ = ⟨α, f_*x⟩`:
for a morphism `f : R' ⟶ R` of chain coefficients, evaluating the class pulled back along `f` on
`Hₙ(X, A; R')` is evaluating `α` after the map `Hₙ(X, A; R') ⟶ Hₙ(X, A; R)` induced by `f`. -/
lemma singularKronecker_singularCohomologyChainCoefficientMap (M : C) (f : R' ⟶ R) (n : ℕ)
    (α : P.singularCohomology R k M n) :
    P.singularKronecker k n (P.singularCohomologyChainCoefficientMap k M f n α) =
      HomologicalComplex.homologyMap
        (((SSetPair.chainComplexFunctor C).map f).app (toSSetPair.obj P)) n ≫
        P.singularKronecker k n α := by
  rw [singularKronecker_def, singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_naturality _ n α

/-! ### Changing the cochain values -/

/-- Changing cochain values by `g` commutes with the map `Hⁿ(X, A) ⟶ Hⁿ(X)` to absolute
cohomology. -/
@[reassoc]
lemma singularCohomologyπ_comp_homologyMap_linearYonedaObjMap (M : C) (g : M ⟶ N) (n : ℕ) :
    P.singularCohomologyπ R k M n ≫ HomologicalComplex.homologyMap
        (((TopCat.toSSet.obj P.fst).chainComplex R).linearYonedaObjMap k g) n =
      HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k g) n ≫
        P.singularCohomologyπ R k N n :=
  (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n)
      (ChainComplex.linearYonedaObjMap_comp_linearYonedaFunctor_map k
        (P.singularChainComplexπ R) g).symm).trans (HomologicalComplex.homologyMap_comp _ _ _))

/-- Evaluation of relative singular cohomology on relative homology commutes with changing the
cochain values by postcomposition, `⟨g_*α, x⟩ = g ⟨α, x⟩`. -/
lemma singularKronecker_coefficient_naturality (g : M ⟶ N) (n : ℕ)
    (α : P.singularCohomology R k M n) :
    P.singularKronecker k n
        (HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k g) n α) =
      P.singularKronecker k n α ≫ g := by
  rw [singularKronecker_def, singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_coefficient_naturality g n α

end TopPair

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.LinearFunctor
public import TauCeti.AlgebraicTopology.Cohomology.Relative
import TauCeti.Algebra.Homology.Linear

/-!
# Extension of coefficients in singular cohomology

Let `k` be a commutative ring. Write `Hⁿ(X; R, V)` for the singular cohomology of a space `X` with
chains over a `k`-module `R` and values in a `k`-module `V`. Changing the values along `k → V`,
`1 ↦ v`, sends a class `c ∈ Hⁿ(X; R, k)` to a class `c · v` of `Hⁿ(X; R, V)`, and these combine into
the natural `k`-linear map

`Hⁿ(X; R, k) ⊗[k] V → Hⁿ(X; R, V)`,  `c ⊗ v ↦ c · v`

(`TopCat.singularCohomologyTensorMap`), and likewise for the relative cohomology of a topological
pair (`TopPair.singularCohomologyTensorMap`). It is the tensor map
`CategoryTheory.Functor.tensorMap` of the `k`-linear functor `V ↦ Hⁿ(X; R, V)`.

For a finitely generated projective module `V`, for instance a finite-dimensional vector space over
a field, it is bijective (`TopCat.singularCohomologyTensorMap_bijective_of_projective`,
`TopPair.singularCohomologyTensorMap_bijective_of_projective`). Nothing is assumed about `k`, `R` or
the homology of `X`: a linear functor is determined on finitely generated projective modules by its
value on `k` (`CategoryTheory.Functor.tensorMap_bijective`).

Both hypotheses on `V` are needed. For `X` an infinite discrete space and `V` a vector space of
infinite dimension, the image of `H⁰(X; k) ⊗ V` in `H⁰(X; V)` consists of the functions `X → V` with
values in a finite-dimensional subspace, not of all functions. For `k = ℤ`, `X = ℝP²` and
`V = ℤ/2`, `H¹(X; ℤ) ⊗ ℤ/2 = 0` but `H¹(X; ℤ/2) = ℤ/2`. The map is also bijective for injective
torsion-free `V` over a principal ideal domain `k` when `R` is projective over `k` and the homology
is finitely generated, see
`TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Divisible`.

## Main definitions

* `TopCat.singularCohomologyTensorMap`, `TopPair.singularCohomologyTensorMap`: the maps
  `Hⁿ(X; R, k) ⊗[k] V →ₗ[k] Hⁿ(X; R, V)` and `Hⁿ(X, A; R, k) ⊗[k] V →ₗ[k] Hⁿ(X, A; R, V)`.
* `TopCat.singularCohomologyTensorEquivOfProjective`,
  `TopPair.singularCohomologyTensorEquivOfProjective`: the same maps as `k`-linear equivalences, for
  finitely generated projective `V`.

## Main results

* `TopCat.singularCohomologyTensorMap_tmul`, `TopPair.singularCohomologyTensorMap_tmul`: `c ⊗ v`
  goes to the change of values of `c` along `1 ↦ v`.
* `TopCat.singularCohomologyTensorMap_naturality`, `TopPair.singularCohomologyTensorMap_naturality`:
  naturality in the space and in the pair.
* `TopCat.singularCohomologyTensorMap_naturality_right`,
  `TopPair.singularCohomologyTensorMap_naturality_right`: naturality in the module of values.
* `TopPair.singularCohomologyπ_singularCohomologyTensorMap`: compatibility with the map from
  relative to absolute cohomology.
* `TopCat.singularCohomologyTensorMap_bijective_of_projective`,
  `TopPair.singularCohomologyTensorMap_bijective_of_projective`: extension of coefficients to
  a finitely generated projective module is bijective.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.1
  (cohomology with coefficients).
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe w

variable {k : Type w} [CommRing k]

namespace TopCat

variable (X : TopCat.{w}) (R V : ModuleCat.{w} k)

/-- **Extension of coefficients** `Hⁿ(X; R, k) ⊗[k] V →ₗ[k] Hⁿ(X; R, V)`: it sends `c ⊗ v` to the
change of values of `c` along `k → V`, `1 ↦ v` (`TopCat.singularCohomologyTensorMap_tmul`). It is
the tensor map `CategoryTheory.Functor.tensorMap` of the linear functor `V ↦ Hⁿ(X; R, V)`. -/
def singularCohomologyTensorMap (n : ℕ) :
    X.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V →ₗ[k] X.singularCohomology R k V n :=
  (((toSSet.obj X).chainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n).tensorMap V

/-- **`TopCat.singularCohomologyTensorMap` changes the values**: it sends `c ⊗ v` to the image of
`c` under the change of values along `k → V`, `1 ↦ v`. -/
@[simp]
theorem singularCohomologyTensorMap_tmul (n : ℕ)
    (c : X.singularCohomology R k (ModuleCat.of k k) n) (v : V) :
    X.singularCohomologyTensorMap R V n (c ⊗ₜ v) =
      HomologicalComplex.homologyMap (((toSSet.obj X).chainComplex R).linearYonedaObjMap k
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))) n c :=
  Functor.tensorMap_tmul (((toSSet.obj X).chainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n) V c v

/-- **Naturality of `TopCat.singularCohomologyTensorMap` in the space**: for `f : X ⟶ Y`, extension
of coefficients commutes with the pullbacks `f^*` on `Hⁿ(-; R, k) ⊗[k] V` and on `Hⁿ(-; R, V)`. -/
theorem singularCohomologyTensorMap_naturality {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (x : Y.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    X.singularCohomologyTensorMap R V n ((TopCat.singularCohomologyMap f n).hom.rTensor V x) =
      TopCat.singularCohomologyMap f n (Y.singularCohomologyTensorMap R V n x) :=
  (NatTrans.app_tensorMap
    (F := ((toSSet.obj Y).chainComplex R).linearYonedaObjFunctor k ⋙
      HomologicalComplex.homologyFunctor _ _ n)
    (G := ((toSSet.obj X).chainComplex R).linearYonedaObjFunctor k ⋙
      HomologicalComplex.homologyFunctor _ _ n)
    { app _ := TopCat.singularCohomologyMap f n
      naturality _ _ g := (TopCat.singularCohomologyValueMap_naturality f k g n).symm } V x).symm

/-- **Naturality of `TopCat.singularCohomologyTensorMap` in the module of values**: for `g : V ⟶ W`,
extension of coefficients commutes with the changes of values along `g`. -/
theorem singularCohomologyTensorMap_naturality_right {V W : ModuleCat.{w} k} (g : V ⟶ W) (n : ℕ)
    (x : X.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    X.singularCohomologyTensorMap R W n (g.hom.lTensor _ x) =
      X.singularCohomologyValueMap k g n (X.singularCohomologyTensorMap R V n x) :=
  Functor.tensorMap_naturality (((toSSet.obj X).chainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n) g x

variable [Module.Finite k V] [Module.Projective k V]

/-- **Universal coefficients with finitely generated projective values**: for a commutative ring
`k` and a finitely generated projective `k`-module `V`, extension of coefficients
`Hⁿ(X; R, k) ⊗[k] V → Hⁿ(X; R, V)` is bijective, for every space `X`. -/
theorem singularCohomologyTensorMap_bijective_of_projective (n : ℕ) :
    Function.Bijective (X.singularCohomologyTensorMap R V n) :=
  Functor.tensorMap_bijective _ V

/-- **Universal coefficients with finitely generated projective values**, as a `k`-linear
equivalence `Hⁿ(X; R, k) ⊗[k] V ≃ₗ[k] Hⁿ(X; R, V)` given by
`TopCat.singularCohomologyTensorMap`. -/
def singularCohomologyTensorEquivOfProjective (n : ℕ) :
    X.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V ≃ₗ[k] X.singularCohomology R k V n :=
  (((toSSet.obj X).chainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n).tensorEquiv V

/-- The equivalence `TopCat.singularCohomologyTensorEquivOfProjective` is
`TopCat.singularCohomologyTensorMap`. -/
@[simp]
theorem singularCohomologyTensorEquivOfProjective_apply (n : ℕ)
    (x : X.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    X.singularCohomologyTensorEquivOfProjective R V n x = X.singularCohomologyTensorMap R V n x :=
  Functor.tensorEquiv_apply (((toSSet.obj X).chainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n) V x

end TopCat

namespace TopPair

variable (P : TopPair.{w}) (R V : ModuleCat.{w} k)

/-- **Extension of coefficients in relative cohomology**
`Hⁿ(P; R, k) ⊗[k] V →ₗ[k] Hⁿ(P; R, V)`: it sends `c ⊗ v` to the change of values of `c` along
`k → V`, `1 ↦ v` (`TopPair.singularCohomologyTensorMap_tmul`). -/
def singularCohomologyTensorMap (n : ℕ) :
    P.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V →ₗ[k] P.singularCohomology R k V n :=
  ((P.singularChainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n).tensorMap V

/-- `TopPair.singularCohomologyTensorMap` sends `c ⊗ v` to the image of `c` under the change of
values along `k → V`, `1 ↦ v`. -/
@[simp]
theorem singularCohomologyTensorMap_tmul (n : ℕ)
    (c : P.singularCohomology R k (ModuleCat.of k k) n) (v : V) :
    P.singularCohomologyTensorMap R V n (c ⊗ₜ v) =
      HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))) n c :=
  Functor.tensorMap_tmul ((P.singularChainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n) V c v

/-- Extension of coefficients in relative cohomology is natural in the topological pair. -/
theorem singularCohomologyTensorMap_naturality {P Q : TopPair.{w}} (f : P ⟶ Q) (n : ℕ)
    (x : Q.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    P.singularCohomologyTensorMap R V n ((TopPair.singularCohomologyMap f n).hom.rTensor V x) =
      TopPair.singularCohomologyMap f n (Q.singularCohomologyTensorMap R V n x) :=
  (NatTrans.app_tensorMap
    (F := (Q.singularChainComplex R).linearYonedaObjFunctor k ⋙
      HomologicalComplex.homologyFunctor _ _ n)
    (G := (P.singularChainComplex R).linearYonedaObjFunctor k ⋙
      HomologicalComplex.homologyFunctor _ _ n)
    { app _ := TopPair.singularCohomologyMap f n
      naturality _ _ g :=
        (singularCohomologyMap_comp_homologyMap_linearYonedaObjMap f g n).symm } V x).symm

variable {V} in
/-- Extension of coefficients in relative cohomology is natural in the module of values. -/
theorem singularCohomologyTensorMap_naturality_right {W : ModuleCat.{w} k} (g : V ⟶ W) (n : ℕ)
    (x : P.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    P.singularCohomologyTensorMap R W n (g.hom.lTensor _ x) =
      HomologicalComplex.homologyMap ((P.singularChainComplex R).linearYonedaObjMap k g) n
        (P.singularCohomologyTensorMap R V n x) :=
  Functor.tensorMap_naturality ((P.singularChainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n) g x

/-- Extension of coefficients commutes with the map `Hⁿ(X, A) → Hⁿ(X)` from the relative cohomology
of a pair to the cohomology of its ambient space. -/
theorem singularCohomologyπ_singularCohomologyTensorMap (n : ℕ)
    (x : P.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    P.singularCohomologyπ R k V n (P.singularCohomologyTensorMap R V n x) =
      P.fst.singularCohomologyTensorMap R V n
        ((P.singularCohomologyπ R k (ModuleCat.of k k) n).hom.rTensor V x) :=
  NatTrans.app_tensorMap
    (F := (P.singularChainComplex R).linearYonedaObjFunctor k ⋙
      HomologicalComplex.homologyFunctor _ _ n)
    (G := ((TopCat.toSSet.obj P.fst).chainComplex R).linearYonedaObjFunctor k ⋙
      HomologicalComplex.homologyFunctor _ _ n)
    { app _ := P.singularCohomologyπ R k _ n
      naturality _ _ g := (singularCohomologyπ_comp_homologyMap_linearYonedaObjMap P k _ g n).symm }
    V x

variable [Module.Finite k V] [Module.Projective k V]

/-- **Universal coefficients with finitely generated projective values, for a pair**: extension of
coefficients `Hⁿ(P; R, k) ⊗[k] V → Hⁿ(P; R, V)` is bijective for a finitely generated projective
`k`-module `V`. -/
theorem singularCohomologyTensorMap_bijective_of_projective (n : ℕ) :
    Function.Bijective (P.singularCohomologyTensorMap R V n) :=
  Functor.tensorMap_bijective _ V

/-- Extension of coefficients in relative cohomology to a finitely generated projective module, as
a `k`-linear equivalence `Hⁿ(P; R, k) ⊗[k] V ≃ₗ[k] Hⁿ(P; R, V)`. -/
def singularCohomologyTensorEquivOfProjective (n : ℕ) :
    P.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V ≃ₗ[k] P.singularCohomology R k V n :=
  ((P.singularChainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n).tensorEquiv V

/-- The equivalence `TopPair.singularCohomologyTensorEquivOfProjective` is
`TopPair.singularCohomologyTensorMap`. -/
@[simp]
theorem singularCohomologyTensorEquivOfProjective_apply (n : ℕ)
    (x : P.singularCohomology R k (ModuleCat.of k k) n ⊗[k] V) :
    P.singularCohomologyTensorEquivOfProjective R V n x = P.singularCohomologyTensorMap R V n x :=
  Functor.tensorEquiv_apply ((P.singularChainComplex R).linearYonedaObjFunctor k ⋙
    HomologicalComplex.homologyFunctor _ _ n) V x

end TopPair

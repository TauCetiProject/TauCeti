/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MapCoefficients

/-!
# Simplicial chains and homology under a change of coefficient ring

Let `f : R →+* k` be a ring homomorphism and write `G` for restriction of scalars
`ModuleCat k ⥤ ModuleCat R` along `f`. Let `T` be an `R`-module, `N` a `k`-module and
`c : T ⟶ G N` an `R`-linear map. For a simplicial set `X`, the chain map
`SSet.restrictScalarsChainMap` from the chains of `X` with coefficients in `T` to those with
coefficients in `N`, viewed as `R`-modules, sends the simplex `x` with coefficient `t` to `x` with
coefficient `c t`. It induces maps on cycles and on homology

`Zₙ(X; T) ⟶ G Zₙ(X; N)` and `Hₙ(X; T) ⟶ G Hₙ(X; N)`.

For the singular simplicial set of a space these are the comparisons of singular chains and of
singular homology; `TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars` states the
homology comparison on singular homology.

## Main definitions and results

* `SSet.restrictScalarsChainMap`, `SSet.restrictScalarsCyclesMap`,
  `SSet.restrictScalarsHomologyMap`: the comparison of chains, of cycles and of homology.
* `SSet.restrictScalarsChainMap_naturality`, `SSet.restrictScalarsHomologyMap_naturality`: the
  comparisons are natural in the simplicial set.
* `SSet.chainComplexFunctor_map_app_comp_restrictScalarsChainMap`,
  `SSet.homologyMap_comp_restrictScalarsHomologyMap`: they are natural in the coefficients `T`.
* `SSet.restrictScalarsCyclesMap_comp_map_iCycles`, `SSet.homologyπ_restrictScalarsHomologyMap`:
  the comparison of cycles is the comparison of chains on underlying chains, and the comparison of
  homology on classes of cycles.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Simplicial

universe w u

namespace SSet

variable (X : SSet.{w}) {R : Type u} {k : Type w} [Ring R] [Ring k] (f : R →+* k)
  {T T' : ModuleCat.{w} R} {N : ModuleCat.{w} k} (c : T ⟶ (ModuleCat.restrictScalars f).obj N)

/-- The chain map from simplicial chains over `R` with coefficients in `T` to the restriction of
scalars of simplicial chains over `k` with coefficients in `N`, applying `c` to the coefficient of
each simplex. -/
def restrictScalarsChainMap :
    X.chainComplex T ⟶
      ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj (X.chainComplex N) :=
  ((chainComplexFunctor _).map c).app X ≫
    (chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars f) N).inv.app X

/-- The chain comparison applies `c` to the coefficient of a simplex. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_restrictScalarsChainMap_f {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (X.restrictScalarsChainMap f c).f n =
      c ≫ (ModuleCat.restrictScalars f).map (X.ιChainComplex x) := by
  rw [restrictScalarsChainMap, HomologicalComplex.comp_f]
  simp

variable {X} in
/-- **The chain comparison is natural in the simplicial set**: for `g : X ⟶ Y`, the comparison of
chains commutes with the chain maps induced by `g` on both sides. -/
@[reassoc]
lemma restrictScalarsChainMap_naturality {Y : SSet.{w}} (g : X ⟶ Y) :
    chainComplexMap g T ≫ Y.restrictScalarsChainMap f c =
      X.restrictScalarsChainMap f c ≫
        ((ModuleCat.restrictScalars f).mapHomologicalComplex _).map (chainComplexMap g N) := by
  ext n : 1
  refine chainComplex_hom_ext fun x ↦ ?_
  simp [← Functor.map_comp]

/-- **The chain comparison is natural in the coefficients**: changing the coefficients along
`d : T' ⟶ T` and then along `c` is changing them along `d ≫ c`. -/
@[reassoc]
lemma chainComplexFunctor_map_app_comp_restrictScalarsChainMap (d : T' ⟶ T) :
    ((chainComplexFunctor _).map d).app X ≫ X.restrictScalarsChainMap f c =
      X.restrictScalarsChainMap f (d ≫ c) := by
  rw [restrictScalarsChainMap, restrictScalarsChainMap, Functor.map_comp, NatTrans.comp_app,
    Category.assoc]

/-- The chain comparison along an isomorphism of coefficients is an isomorphism. -/
instance [IsIso c] : IsIso (X.restrictScalarsChainMap f c) := by
  rw [restrictScalarsChainMap]
  infer_instance

/-- The comparison `Zₙ(X; T) ⟶ G Zₙ(X; N)` of cycles induced by `SSet.restrictScalarsChainMap`. -/
def restrictScalarsCyclesMap (n : ℕ) :
    (X.chainComplex T).cycles n ⟶
      (ModuleCat.restrictScalars f).obj ((X.chainComplex N).cycles n) :=
  cyclesMap (X.restrictScalarsChainMap f c) n ≫
    (((X.chainComplex N).sc n).mapCyclesIso (ModuleCat.restrictScalars f)).hom

/-- The comparison of cycles is the map induced by `SSet.restrictScalarsChainMap`, followed by the
identification of the cycles of the restricted complex with the restriction of the cycles. -/
lemma restrictScalarsCyclesMap_eq (n : ℕ) :
    X.restrictScalarsCyclesMap f c n =
      cyclesMap (X.restrictScalarsChainMap f c) n ≫
        (((X.chainComplex N).sc n).mapCyclesIso (ModuleCat.restrictScalars f)).hom :=
  (rfl)

/-- The chain underlying the image of a cycle under the comparison of cycles is the image of its
underlying chain under the comparison of chains. -/
@[reassoc (attr := simp)]
lemma restrictScalarsCyclesMap_comp_map_iCycles (n : ℕ) :
    X.restrictScalarsCyclesMap f c n ≫
        (ModuleCat.restrictScalars f).map ((X.chainComplex N).iCycles n) =
      (X.chainComplex T).iCycles n ≫ (X.restrictScalarsChainMap f c).f n := by
  rw [restrictScalarsCyclesMap, Category.assoc, Functor.mapCyclesIso_hom_comp_map_iCycles,
    cyclesMap_i]

/-- The comparison of cycles is the comparison of chains on underlying chains. This is
`SSet.restrictScalarsCyclesMap_comp_map_iCycles` on elements. -/
@[simp]
lemma iCycles_restrictScalarsCyclesMap_apply (n : ℕ) (z : (X.chainComplex T).cycles n) :
    (X.chainComplex N).iCycles n (X.restrictScalarsCyclesMap f c n z) =
      (X.restrictScalarsChainMap f c).f n ((X.chainComplex T).iCycles n z) :=
  -- Restriction of scalars keeps the underlying functions, so `(restrictScalars f).map` of a map
  -- applied to an element is the map applied to that element.
  ConcreteCategory.congr_hom (X.restrictScalarsCyclesMap_comp_map_iCycles f c n) z

/-- The comparison `Hₙ(X; T) ⟶ G Hₙ(X; N)` of homology induced by
`SSet.restrictScalarsChainMap`. -/
def restrictScalarsHomologyMap (n : ℕ) :
    X.homology T n ⟶ (ModuleCat.restrictScalars f).obj (X.homology N n) :=
  HomologicalComplex.homologyMap (X.restrictScalarsChainMap f c) n ≫
    ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
      (X.chainComplex N)

/-- The homology comparison is the map induced by `SSet.restrictScalarsChainMap`, followed by the
identification of the homology of the restricted complex with the restriction of its homology. -/
lemma restrictScalarsHomologyMap_eq (n : ℕ) :
    X.restrictScalarsHomologyMap f c n =
      HomologicalComplex.homologyMap (X.restrictScalarsChainMap f c) n ≫
        ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
          (X.chainComplex N) :=
  (rfl)

/-- The homology comparison sends the class of a cycle to the class of its image under the
comparison of cycles. -/
@[reassoc]
lemma homologyπ_restrictScalarsHomologyMap (n : ℕ) :
    (X.chainComplex T).homologyπ n ≫ X.restrictScalarsHomologyMap f c n =
      X.restrictScalarsCyclesMap f c n ≫
        (ModuleCat.restrictScalars f).map ((X.chainComplex N).homologyπ n) := by
  rw [restrictScalarsHomologyMap, restrictScalarsCyclesMap, homologyπ_naturality_assoc,
    Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app, Category.assoc]

/-- The homology comparison sends the class of a cycle to the class of its image under the
comparison of cycles. This is `SSet.homologyπ_restrictScalarsHomologyMap` on elements. -/
@[simp]
lemma restrictScalarsHomologyMap_homologyπ_apply (n : ℕ) (z : (X.chainComplex T).cycles n) :
    X.restrictScalarsHomologyMap f c n ((X.chainComplex T).homologyπ n z) =
      (X.chainComplex N).homologyπ n (X.restrictScalarsCyclesMap f c n z) :=
  -- As in `iCycles_restrictScalarsCyclesMap_apply`, restriction of scalars keeps the underlying
  -- functions.
  ConcreteCategory.congr_hom (X.homologyπ_restrictScalarsHomologyMap f c n) z

variable {X} in
/-- **The homology comparison is natural in the simplicial set**: for `g : X ⟶ Y`, the comparison
`Hₙ(-; T) ⟶ G Hₙ(-; N)` commutes with the maps induced by `g` on both sides. -/
@[reassoc]
lemma restrictScalarsHomologyMap_naturality {Y : SSet.{w}} (g : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap g T n ≫ Y.restrictScalarsHomologyMap f c n =
      X.restrictScalarsHomologyMap f c n ≫
        (ModuleCat.restrictScalars f).map (SSet.homologyMap g N n) := by
  rw [restrictScalarsHomologyMap, restrictScalarsHomologyMap, SSet.homologyMap,
    ← HomologicalComplex.homologyMap_comp_assoc, restrictScalarsChainMap_naturality,
    HomologicalComplex.homologyMap_comp_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso
    _ n).hom.naturality (chainComplexMap g N))

/-- **The homology comparison is natural in the coefficients**: changing the coefficients along
`d : T' ⟶ T` and then along `c` is changing them along `d ≫ c`. -/
@[reassoc]
lemma homologyMap_comp_restrictScalarsHomologyMap (d : T' ⟶ T) (n : ℕ) :
    HomologicalComplex.homologyMap (((chainComplexFunctor _).map d).app X) n ≫
        X.restrictScalarsHomologyMap f c n =
      X.restrictScalarsHomologyMap f (d ≫ c) n := by
  rw [restrictScalarsHomologyMap, restrictScalarsHomologyMap,
    ← chainComplexFunctor_map_app_comp_restrictScalarsChainMap, HomologicalComplex.homologyMap_comp,
    Category.assoc]

/-- The homology comparison along an isomorphism of coefficients is an isomorphism. -/
instance [IsIso c] (n : ℕ) : IsIso (X.restrictScalarsHomologyMap f c n) := by
  rw [restrictScalarsHomologyMap]
  infer_instance

end SSet

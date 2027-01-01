/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-!
# Singular chains and homology under a change of coefficient ring

Let `f : R →+* k` be a homomorphism of commutative rings and write `G` for restriction of scalars
`ModuleCat k ⥤ ModuleCat R` along `f`. Singular chains of a space `X` over `R` with coefficients
in an `R`-module `T` map to the singular chains over `k` with coefficients in `k`, viewed as
`R`-modules, once a map `c : T ⟶ G k` is chosen: the chain map
`TopCat.restrictScalarsChainMap` sends the simplex `σ` with coefficient `t` to `σ` with
coefficient `c t`. On homology this gives

`TopCat.restrictScalarsHomologyMap : Hₙ(X; T) ⟶ G Hₙ(X; k)`.

Both are the comparisons `SSet.restrictScalarsChainMap` and `SSet.restrictScalarsHomologyMap` of
simplicial chains and homology, for the singular simplicial set of `X` and coefficients `k`.

## Main definitions and results

* `TopCat.restrictScalarsChainMap`, `TopCat.restrictScalarsHomologyMap`: the comparison of chains
  and of homology.
* `TopCat.restrictScalarsChainMap_naturality`: the chain comparison is natural in the space.
* `TopCat.restrictScalarsHomologyMap_eq`: the homology comparison is the map induced by the chain
  comparison.
* `TopCat.homologyπ_restrictScalarsHomologyMap`: the homology comparison on the class of a cycle.
* `TopCat.restrictScalarsHomologyMap_naturality`: the homology comparison is natural in the space.
* `TopCat.singularHomologyFunctor_map_app_comp_restrictScalarsHomologyMap`: the homology comparison
  is natural in the coefficients `T`.
* `TauCeti.isIso_singularHomologyMap_iff_of_iso_restrictScalars`: a continuous map induces an
  isomorphism on homology with coefficients in the `R`-module `S` exactly when it does so with
  coefficients in the ring `S`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex Simplicial

universe w u

namespace TopCat

variable (X : TopCat.{w}) {R k : Type w} [CommRing R] [CommRing k] (f : R →+* k)
  {T : ModuleCat.{w} R} (c : T ⟶ (ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{w} k)))

/-- The chain map from singular chains over `R` with coefficients in `T` to the restriction of
scalars of singular chains over `k`, applying `c` to the coefficient of each simplex. It is
`SSet.restrictScalarsChainMap` for the singular simplicial set of `X`. -/
def restrictScalarsChainMap :
    (toSSet.obj X).chainComplex T ⟶
      ((ModuleCat.restrictScalars f).mapHomologicalComplex _).obj
        ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))) :=
  (toSSet.obj X).restrictScalarsChainMap f c

/-- The comparison of singular chains is the comparison `SSet.restrictScalarsChainMap` of
simplicial chains for the singular simplicial set. -/
lemma restrictScalarsChainMap_eq :
    X.restrictScalarsChainMap f c = (toSSet.obj X).restrictScalarsChainMap f c :=
  (rfl)

/-- The chain comparison applies `c` to the coefficient of a simplex. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_restrictScalarsChainMap_f {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) :
    (toSSet.obj X).ιChainComplex σ ≫ (X.restrictScalarsChainMap f c).f n =
      c ≫ (ModuleCat.restrictScalars f).map ((toSSet.obj X).ιChainComplex σ) :=
  (toSSet.obj X).ιChainComplex_restrictScalarsChainMap_f f c σ

variable {X} in
/-- **The chain comparison is natural in the space**: for a continuous map `g : X ⟶ Y`, the
comparison of chains commutes with the chain maps induced by `g` on both sides. -/
@[reassoc]
lemma restrictScalarsChainMap_naturality {Y : TopCat.{w}} (g : X ⟶ Y) :
    SSet.chainComplexMap (toSSet.map g) T ≫ Y.restrictScalarsChainMap f c =
      X.restrictScalarsChainMap f c ≫ ((ModuleCat.restrictScalars f).mapHomologicalComplex _).map
        (SSet.chainComplexMap (toSSet.map g) (𝟙_ (ModuleCat.{w} k))) :=
  SSet.restrictScalarsChainMap_naturality f c (toSSet.map g)

/-- The chain comparison along an isomorphism of coefficients is an isomorphism. -/
instance [IsIso c] : IsIso (X.restrictScalarsChainMap f c) := by
  rw [restrictScalarsChainMap_eq]
  infer_instance

/-- The comparison `Hₙ(X; T) ⟶ G Hₙ(X; k)` induced by `c`. It is
`SSet.restrictScalarsHomologyMap` for the singular simplicial set of `X`. -/
def restrictScalarsHomologyMap (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).obj T).obj X ⟶
      (ModuleCat.restrictScalars f).obj
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).obj X) :=
  -- Singular homology is by definition the homology of the singular simplicial set.
  (toSSet.obj X).restrictScalarsHomologyMap f c n

/-- The comparison of singular homology is the comparison `SSet.restrictScalarsHomologyMap` of
simplicial homology for the singular simplicial set. -/
lemma restrictScalarsHomologyMap_eq_toSSet (n : ℕ) :
    X.restrictScalarsHomologyMap f c n = (toSSet.obj X).restrictScalarsHomologyMap f c n :=
  (rfl)

/-- The homology comparison is the map induced by `TopCat.restrictScalarsChainMap`, followed by the
identification of the homology of the restricted complex with the restriction of its homology. -/
lemma restrictScalarsHomologyMap_eq (n : ℕ) :
    X.restrictScalarsHomologyMap f c n =
      homologyMap (X.restrictScalarsChainMap f c) n ≫
        ((ModuleCat.restrictScalars f).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
          ((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))) :=
  (toSSet.obj X).restrictScalarsHomologyMap_eq f c n

/-- The homology comparison on the class of a cycle `z` is the restriction of the class of the
cycle `c_* z`. -/
@[reassoc]
lemma homologyπ_restrictScalarsHomologyMap (n : ℕ) :
    ((toSSet.obj X).chainComplex T).homologyπ n ≫ X.restrictScalarsHomologyMap f c n =
      cyclesMap (X.restrictScalarsChainMap f c) n ≫
        ((((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).sc n).mapCyclesIso
          (ModuleCat.restrictScalars f)).hom ≫
        (ModuleCat.restrictScalars f).map
          (((toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{w} k))).homologyπ n) := by
  rw [restrictScalarsChainMap_eq, ← Category.assoc (cyclesMap _ _),
    ← SSet.restrictScalarsCyclesMap_eq]
  exact (toSSet.obj X).homologyπ_restrictScalarsHomologyMap f c n

/-- The homology comparison along an isomorphism of coefficients is an isomorphism. -/
instance [IsIso c] (n : ℕ) : IsIso (X.restrictScalarsHomologyMap f c n) :=
  inferInstanceAs (IsIso ((toSSet.obj X).restrictScalarsHomologyMap f c n))

variable {X} in
/-- **The homology comparison is natural in the space**: for a continuous map `g : X ⟶ Y`, the
comparison `Hₙ(-; T) ⟶ G Hₙ(-; k)` commutes with the maps `g_*` on both sides. -/
@[reassoc]
lemma restrictScalarsHomologyMap_naturality {Y : TopCat.{w}} (g : X ⟶ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).obj T).map g ≫
        Y.restrictScalarsHomologyMap f c n =
      X.restrictScalarsHomologyMap f c n ≫ (ModuleCat.restrictScalars f).map
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (𝟙_ (ModuleCat.{w} k))).map g) :=
  SSet.restrictScalarsHomologyMap_naturality f c (toSSet.map g) n

/-- **The homology comparison is natural in the coefficients**: changing the coefficients along
`d : T' ⟶ T` and then along `c` is changing them along `d ≫ c`. -/
@[reassoc]
lemma singularHomologyFunctor_map_app_comp_restrictScalarsHomologyMap {T' : ModuleCat.{w} R}
    (d : T' ⟶ T) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).map d).app X ≫
        X.restrictScalarsHomologyMap f c n =
      X.restrictScalarsHomologyMap f (d ≫ c) n :=
  (toSSet.obj X).homologyMap_comp_restrictScalarsHomologyMap f c d n

end TopCat

namespace TauCeti

/-- Let `R → S` be a ring homomorphism. A continuous map induces an isomorphism on homology with
coefficients in the `R`-module `S`, or an `R`-module isomorphic to it, if and only if it induces one
on homology with coefficients in the ring `S`. -/
theorem isIso_singularHomologyMap_iff_of_iso_restrictScalars {R : Type u} {S : Type w} [Ring R]
    [Ring S] {φ : R →+* S} {M : ModuleCat.{w} R}
    (e : M ≅ (ModuleCat.restrictScalars φ).obj (ModuleCat.of S S))
    {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{w} R) n).obj M).map f) ↔
      IsIso (((singularHomologyFunctor (ModuleCat.{w} S) n).obj (ModuleCat.of S S)).map f) := by
  rw [NatIso.isIso_map_iff ((singularHomologyFunctor (ModuleCat.{w} R) n).mapIso e) f,
    ← NatIso.isIso_map_iff ((ModuleCat.restrictScalars φ).singularHomologyFunctorObjCompIso
      (ModuleCat.of S S) n) f]
  exact isIso_iff_of_reflects_iso _ (ModuleCat.restrictScalars _)

end TauCeti

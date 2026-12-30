/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.Algebra.Category.ModuleCat.RatAddCircle
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

/-!
# Singular cochains and singular cohomology

Let `C` be a `k`-linear abelian category with coproducts, and let `R` and `M` be objects of `C`.
The singular cochain complex of a topological space `X` is obtained by applying the contravariant
functor `Hom(-, M)` to the singular chain complex of `X` with coefficients in `R`: in degree `n`
it is the `k`-module of morphisms `Cₙ(X; R) ⟶ M`, and its differential is precomposition with the
singular boundary.  Its cohomology is the singular cohomology of `X`.  A continuous map
`f : X ⟶ Y` induces a cochain map from the cochains of `Y` to those of `X`, precomposition with the
chain map induced by `f`, so singular cohomology is a contravariant functor of the space.

For the usual cohomology of `X` with coefficients in a module `M` over a commutative ring `k`,
take `C := ModuleCat k` and `R := k`: then `Cₙ(X; k)` is the free `k`-module on the singular
`n`-simplices, and a cochain is a `k`-valued, respectively `M`-valued, function on them.

## Main declarations

* `SSet.cochainComplexMap`: the cochain map induced by a map of simplicial sets.
* `TopCat.singularCochainComplex`: the singular cochain complex of a space.
* `TopCat.singularCochainComplexMap`: the cochain map induced by a continuous map, that of its
  singular simplicial map.
* `TopCat.singularCohomology` and `TopCat.singularCohomologyMap`: singular cohomology and the
  maps induced on it by continuous maps, with `TauCeti.singularCohomologyFunctor` the resulting
  functor `TopCatᵒᵖ ⥤ ModuleCat k`.
* `TopCat.bijective_smul_singularCohomology`: multiplication by a scalar `r` on `Hⁿ(X; R, M)` is
  bijective when `r • 𝟙 M` is an isomorphism, and
  `TopCat.eq_zero_of_isOfFinAddOrder_singularCohomology`: so `Hⁿ(X; R, M)` has no torsion when
  every positive integer acts invertibly on `M`, with
  `TopCat.eq_zero_of_isOfFinAddOrder_singularCohomology_rat` the instance `M = ℚ`. These are the
  singular cases of `ChainComplex.bijective_smul_homology_linearYonedaObj` and
  `ChainComplex.eq_zero_of_isOfFinAddOrder_homology_linearYonedaObj`.
* `TopCat.singularCohomologyChainCoefficientMap` and `TopCat.singularCohomologyChainCoefficientIso`:
  the change of chain coefficients on singular cohomology, contravariantly functorial in the
  coefficient morphism and natural in the space
  (`TopCat.singularCohomologyChainCoefficientMap_naturality`).
* `TopCat.singularCohomologyValueMap` and `TopCat.singularCohomologyValueIso`: the covariant
  change of cochain values on singular cohomology, postcomposition of cochains with a morphism
  `g : M ⟶ M'`, covariantly functorial in `g` and natural in the space
  (`TopCat.singularCohomologyValueMap_naturality`). Along `TauCeti.uliftIntIso : ULift ℤ ≅ ℤ` it
  carries classes with values in `ULift ℤ`, such as Euler and Chern classes, to integral cohomology
  `TopCat.integralCohomology`.
* `TopCat.constSingularCocycle`: the cocycle of a space `X` given by the constant `0`-cochain
  `SSet.constCochain` with value `e : R ⟶ M` on every vertex. For `e` the unit of a ring of
  coefficients, its class is the unit of the cup product. Its class is preserved by
  pull-back along continuous maps
  (`TopCat.singularCohomologyMap_homologyπ_constSingularCocycle`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial

universe w v u

namespace SSet

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  {R : C} {k : Type*} [Ring k] [Linear k C] {M : C}

/-- The map of cochain complexes `Hom(C(Y; R), M) ⟶ Hom(C(X; R), M)` induced by a map
`f : X ⟶ Y` of simplicial sets: precomposition with the chain map induced by `f`. -/
abbrev cochainComplexMap {X Y : SSet.{w}} (f : X ⟶ Y) :
    (Y.chainComplex R).linearYonedaObj k M ⟶ (X.chainComplex R).linearYonedaObj k M :=
  (TauCeti.ChainComplex.linearYonedaFunctor k M).map (chainComplexMap f R).op

/-- The degree-`n` component of the cochain map induced by `f` acts by precomposition with the
degree-`n` component of the induced chain map. -/
@[simp]
lemma cochainComplexMap_f_apply {X Y : SSet.{w}} (f : X ⟶ Y) (n : ℕ)
    (g : ((Y.chainComplex R).linearYonedaObj k M).X n) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    (cochainComplexMap (R := R) (k := k) (M := M) f).f n g = (chainComplexMap f R).f n ≫ g :=
  rfl

@[simp]
lemma cochainComplexMap_id (X : SSet.{w}) :
    cochainComplexMap (R := R) (k := k) (M := M) (𝟙 X) = 𝟙 _ := by
  simp [cochainComplexMap]

@[reassoc]
lemma cochainComplexMap_comp {X Y Z : SSet.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cochainComplexMap (R := R) (k := k) (M := M) (f ≫ g) =
      cochainComplexMap g ≫ cochainComplexMap f := by
  simp [cochainComplexMap]

/-- Cochains extend along a monomorphism of simplicial sets in each degree. -/
theorem cochainComplexMap_f_surjective {X Y : SSet.{w}} (f : X ⟶ Y) [Mono f] (i : ℕ) :
    Function.Surjective ((cochainComplexMap (R := R) (k := k) (M := M) f).f i) := by
  have := isSplitMono_chainComplexMap_f R f i
  intro g
  refine ⟨retraction ((chainComplexMap f R).f i) ≫ g, ?_⟩
  rw [cochainComplexMap_f_apply, ← Category.assoc, IsSplitMono.id, Category.id_comp]

end SSet

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- The singular cochain complex of a space `X`: in degree `n`, the `k`-module of morphisms from
the singular `n`-chains of `X` with coefficients in `R` to `M`. -/
abbrev singularCochainComplex (X : TopCat.{w}) : CochainComplex (ModuleCat.{v} k) ℕ :=
  ((toSSet.obj X).chainComplex R).linearYonedaObj k M

variable {R k M}

/-- The cochain map on singular cochains induced by a continuous map `f : X ⟶ Y`: the cochain map
induced by its singular simplicial map, precomposition with the chain map induced by `f`. -/
abbrev singularCochainComplexMap {X Y : TopCat.{w}} (f : X ⟶ Y) :
    Y.singularCochainComplex R k M ⟶ X.singularCochainComplex R k M :=
  SSet.cochainComplexMap (toSSet.map f)

/-- The degree-`n` component of the cochain map induced by `f` acts by precomposition with the
degree-`n` component of the induced singular chain map. -/
@[simp]
lemma singularCochainComplexMap_f_apply {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (g : (Y.singularCochainComplex R k M).X n) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    (singularCochainComplexMap (R := R) (k := k) (M := M) f).f n g =
      (SSet.chainComplexMap (toSSet.map f) R).f n ≫ g :=
  SSet.cochainComplexMap_f_apply _ n g

/-- Singular cochains extend along a monomorphism of spaces in each degree. -/
theorem singularCochainComplexMap_f_surjective {X Y : TopCat.{w}} (f : X ⟶ Y) [Mono f]
    (i : ℕ) :
    Function.Surjective ((singularCochainComplexMap (R := R) (k := k) (M := M) f).f i) := by
  have : Mono (toSSet.map f) := Functor.map_mono _ _
  exact SSet.cochainComplexMap_f_surjective (R := R) (k := k) (M := M) (toSSet.map f) i

@[simp]
lemma singularCochainComplexMap_id (X : TopCat.{w}) :
    singularCochainComplexMap (R := R) (k := k) (M := M) (𝟙 X) = 𝟙 _ := by
  simp [singularCochainComplexMap]

@[reassoc]
lemma singularCochainComplexMap_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularCochainComplexMap (R := R) (k := k) (M := M) (f ≫ g) =
      singularCochainComplexMap g ≫ singularCochainComplexMap f := by
  simp [singularCochainComplexMap, SSet.cochainComplexMap_comp]

variable (R k M)

/-- The singular cohomology of a space `X` in degree `n`: the cohomology of the complex of
morphisms from the singular chains of `X` with coefficients in `R` to `M`. -/
protected abbrev singularCohomology (X : TopCat.{w}) (n : ℕ) : ModuleCat.{v} k :=
  (X.singularCochainComplex R k M).homology n

variable {R k M}

/-- The map on singular cohomology induced by a continuous map `f : X ⟶ Y`. -/
protected abbrev singularCohomologyMap {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ) :
    Y.singularCohomology R k M n ⟶ X.singularCohomology R k M n :=
  HomologicalComplex.homologyMap (singularCochainComplexMap f) n

@[simp]
lemma singularCohomologyMap_id (X : TopCat.{w}) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (𝟙 X) n = 𝟙 _ := by
  simp [TopCat.singularCohomologyMap]

@[reassoc]
lemma singularCohomologyMap_comp {X Y Z : TopCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    TopCat.singularCohomologyMap (R := R) (k := k) (M := M) (f ≫ g) n =
      TopCat.singularCohomologyMap g n ≫ TopCat.singularCohomologyMap f n := by
  simp [TopCat.singularCohomologyMap, singularCochainComplexMap_comp,
    HomologicalComplex.homologyMap_comp]

/-- Pulling back along a retraction and then along its section is the identity: if
`g ≫ f = 𝟙 Y`, then `g^* (f^* c) = c` for every class `c` of `Y`. -/
lemma singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id {X Y : TopCat.{w}}
    {f : X ⟶ Y} {g : Y ⟶ X} (h : g ≫ f = 𝟙 Y) {n : ℕ} (c : Y.singularCohomology R k M n) :
    TopCat.singularCohomologyMap g n (TopCat.singularCohomologyMap f n c) = c := by
  rw [← ConcreteCategory.comp_apply, ← singularCohomologyMap_comp, h, singularCohomologyMap_id,
    ConcreteCategory.id_apply]

/-- Pulling back along a map with a section is injective: if `g ≫ f = 𝟙 Y`, then
`f^* : H^n(Y) → H^n(X)` is injective, with left inverse `g^*`. -/
lemma singularCohomologyMap_injective_of_comp_eq_id {X Y : TopCat.{w}} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : g ≫ f = 𝟙 Y) (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n) :=
  Function.LeftInverse.injective (g := TopCat.singularCohomologyMap g n)
    (singularCohomologyMap_singularCohomologyMap_apply_of_comp_eq_id h)

/-- A homeomorphism induces an isomorphism on singular cohomology. -/
instance isIso_singularCohomologyMap_of_isIso {X Y : TopCat.{w}} (f : X ⟶ Y) [IsIso f] (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n) :=
  ⟨TopCat.singularCohomologyMap (inv f) n, by
    simp [← singularCohomologyMap_comp]⟩

/-- Pulling back along `f` commutes with reading a class in an equal degree. -/
lemma singularCohomologyMap_cast {X Y : TopCat.{w}} (f : X ⟶ Y) {n m : ℕ} (h : n = m)
    (a : Y.singularCohomology R k M n) :
    TopCat.singularCohomologyMap f m (h ▸ a) = h ▸ TopCat.singularCohomologyMap f n a := by
  subst h
  rfl

/-- A class read in an equal degree vanishes exactly when the class does. -/
lemma singularCohomology_cast_eq_zero_iff {X : TopCat.{w}} {n m : ℕ} (h : n = m)
    (a : X.singularCohomology R k M n) :
    (h ▸ a : X.singularCohomology R k M m) = 0 ↔ a = 0 := by
  subst h
  rfl

omit [Linear k C] in
variable (R M) in
/-- Singular cohomology does not depend on how the `k`-linear structure of `C` is presented: along
an equality `L₁ = L₂` of `k`-linear structures, the identification `eqToHom` of the two cohomology
modules commutes with the maps induced by continuous maps. -/
@[elementwise]
lemma singularCohomologyMap_comp_eqToHom (L₁ L₂ : Linear k C) (h : L₁ = L₂) {X Y : TopCat.{w}}
    (f : X ⟶ Y) (n : ℕ) :
    @TopCat.singularCohomologyMap _ _ _ _ R k _ L₁ M X Y f n ≫
        eqToHom (congrArg (fun L : Linear k C ↦
          @TopCat.singularCohomology _ _ _ _ R k _ L M X n) h) =
      eqToHom (congrArg (fun L : Linear k C ↦
          @TopCat.singularCohomology _ _ _ _ R k _ L M Y n) h) ≫
        @TopCat.singularCohomologyMap _ _ _ _ R k _ L₂ M X Y f n := by
  subst h
  simp

end TopCat

namespace TauCeti

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C]
  (R : C) (k : Type*) [Ring k] [Linear k C] (M : C)

/-- Singular cohomology in degree `n` as a contravariant functor from topological spaces to
`k`-modules. -/
-- `@[expose]` is mandated by the module system: without it `map` cannot be characterised at
-- all, since the statement that `map f` is `singularCohomologyMap f.unop n` only typechecks once
-- `obj` unfolds, and an exported statement may unfold only exposed definitions.
@[expose, simps]
def singularCohomologyFunctor (n : ℕ) : TopCat.{w}ᵒᵖ ⥤ ModuleCat.{v} k where
  obj X := X.unop.singularCohomology R k M n
  map f := TopCat.singularCohomologyMap f.unop n
  map_comp f g := TopCat.singularCohomologyMap_comp g.unop f.unop n

end TauCeti

namespace TopCat

section Scalar

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [CommRing k] [Linear k C] {M : C}

/-- **A scalar acting invertibly on the coefficients acts invertibly on cohomology.** If `r • 𝟙 M`
is an isomorphism of the coefficient object, then multiplication by `r` on `Hⁿ(X; R, M)` is
bijective: it is the map induced by `r • 𝟙 M`. -/
theorem bijective_smul_singularCohomology (X : TopCat.{w}) (n : ℕ) {r : k}
    (hr : IsIso (r • 𝟙 M)) :
    Function.Bijective (fun x : X.singularCohomology R k M n ↦ r • x) :=
  ((toSSet.obj X).chainComplex R).bijective_smul_homology_linearYonedaObj n hr

/-- **Cohomology with uniquely divisible coefficients has no torsion.** If multiplication by every
positive integer is an automorphism of the coefficient object `M` (for instance `M = ℚ`, by
`ModuleCat.isIso_zsmul_id_rat`), then every class of finite additive order in `Hⁿ(X; R, M)`
vanishes. -/
theorem eq_zero_of_isOfFinAddOrder_singularCohomology
    (hM : ∀ m : ℕ, m ≠ 0 → IsIso ((m : k) • 𝟙 M)) (X : TopCat.{w}) {n : ℕ}
    {x : X.singularCohomology R k M n} (hx : IsOfFinAddOrder x) : x = 0 :=
  ((toSSet.obj X).chainComplex R).eq_zero_of_isOfFinAddOrder_homology_linearYonedaObj hM hx

/-- **Rational cohomology has no torsion**: a class of finite additive order in `Hⁿ(X; R, ℚ)` is
zero, since multiplication by a nonzero integer is an automorphism of `ℚ`. -/
theorem eq_zero_of_isOfFinAddOrder_singularCohomology_rat {X : TopCat.{0}}
    {R : ModuleCat.{0} ℤ} {n : ℕ} {x : X.singularCohomology R ℤ (ModuleCat.of ℤ ℚ) n}
    (hx : IsOfFinAddOrder x) : x = 0 :=
  X.eq_zero_of_isOfFinAddOrder_singularCohomology
    (fun _ hm ↦ ModuleCat.isIso_zsmul_id_rat (Int.natCast_ne_zero.2 hm)) hx

end Scalar

section ChainCoefficients

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R R' R'' : C}

/-- The map `Hⁿ(X; R, M) ⟶ Hⁿ(X; R', M)` induced by a morphism `f : R' ⟶ R` of chain coefficients:
precomposition with the induced map of singular chains `C(X; R') ⟶ C(X; R)`. -/
abbrev singularCohomologyChainCoefficientMap (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (M : C) (f : R' ⟶ R) (n : ℕ) :
    X.singularCohomology R k M n ⟶ X.singularCohomology R' k M n :=
  HomologicalComplex.homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k M).map
    (((SSet.chainComplexFunctor C).map f).app (toSSet.obj X)).op) n

@[simp]
lemma singularCohomologyChainCoefficientMap_id (X : TopCat.{w}) (k : Type*) [Ring k]
    [Linear k C] (M : C) (n : ℕ) :
    X.singularCohomologyChainCoefficientMap k M (𝟙 R) n = 𝟙 _ := by
  simp only [singularCohomologyChainCoefficientMap, CategoryTheory.Functor.map_id,
    NatTrans.id_app, op_id]
  exact HomologicalComplex.homologyMap_id _ _

@[reassoc]
lemma singularCohomologyChainCoefficientMap_comp (X : TopCat.{w}) (k : Type*) [Ring k]
    [Linear k C] (M : C) (f : R'' ⟶ R') (g : R' ⟶ R) (n : ℕ) :
    X.singularCohomologyChainCoefficientMap k M (f ≫ g) n =
      X.singularCohomologyChainCoefficientMap k M g n ≫
        X.singularCohomologyChainCoefficientMap k M f n := by
  simp only [singularCohomologyChainCoefficientMap, Functor.map_comp, NatTrans.comp_app, op_comp]
  exact HomologicalComplex.homologyMap_comp _ _ _

/-- The change of chain coefficients commutes with the maps induced by continuous maps. -/
@[reassoc]
lemma singularCohomologyChainCoefficientMap_naturality {X Y : TopCat.{w}} (g : X ⟶ Y)
    (k : Type*) [Ring k] [Linear k C] (M : C) (f : R' ⟶ R) (n : ℕ) :
    TopCat.singularCohomologyMap g n ≫ X.singularCohomologyChainCoefficientMap k M f n =
      Y.singularCohomologyChainCoefficientMap k M f n ≫ TopCat.singularCohomologyMap g n := by
  have h := congrArg (fun φ ↦ (TauCeti.ChainComplex.linearYonedaFunctor k M).map φ.op)
    (((SSet.chainComplexFunctor C).map f).naturality (toSSet.map g))
  simp only [op_comp, Functor.map_comp] at h
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) h.symm).trans
      (HomologicalComplex.homologyMap_comp _ _ _))

/-- The isomorphism `Hⁿ(X; R, M) ≅ Hⁿ(X; R', M)` induced by an isomorphism `e : R' ≅ R` of chain
coefficients, with underlying map `TopCat.singularCohomologyChainCoefficientMap`. -/
def singularCohomologyChainCoefficientIso (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (M : C) (e : R' ≅ R) (n : ℕ) :
    X.singularCohomology R k M n ≅ X.singularCohomology R' k M n :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso
    ((TauCeti.ChainComplex.linearYonedaFunctor k M).mapIso
      (((SSet.chainComplexFunctor C).mapIso e).app (toSSet.obj X)).op)

@[simp]
lemma singularCohomologyChainCoefficientIso_hom (X : TopCat.{w}) (k : Type*) [Ring k]
    [Linear k C] (M : C) (e : R' ≅ R) (n : ℕ) :
    (X.singularCohomologyChainCoefficientIso k M e n).hom =
      X.singularCohomologyChainCoefficientMap k M e.hom n :=
  (rfl)

@[simp]
lemma singularCohomologyChainCoefficientIso_inv (X : TopCat.{w}) (k : Type*) [Ring k]
    [Linear k C] (M : C) (e : R' ≅ R) (n : ℕ) :
    (X.singularCohomologyChainCoefficientIso k M e n).inv =
      X.singularCohomologyChainCoefficientMap k M e.inv n :=
  (rfl)

/-- The change of chain coefficients does not depend on how the `k`-linear structure of `C` is
presented: along an equality `L₁ = L₂` of `k`-linear structures, the identification `eqToHom` of
the two cohomology modules commutes with `TopCat.singularCohomologyChainCoefficientMap`. -/
@[reassoc]
lemma singularCohomologyChainCoefficientMap_comp_eqToHom (X : TopCat.{w}) (k : Type*) [Ring k]
    (L₁ L₂ : Linear k C) (h : L₁ = L₂) (M : C) (f : R' ⟶ R) (n : ℕ) :
    @TopCat.singularCohomologyChainCoefficientMap _ _ _ _ R R' X k _ L₁ M f n ≫
        eqToHom (congrArg (fun L : Linear k C ↦
          @TopCat.singularCohomology _ _ _ _ R' k _ L M X n) h) =
      eqToHom (congrArg (fun L : Linear k C ↦
          @TopCat.singularCohomology _ _ _ _ R k _ L M X n) h) ≫
        @TopCat.singularCohomologyChainCoefficientMap _ _ _ _ R R' X k _ L₂ M f n := by
  subst h
  simp

end ChainCoefficients

section ValueCoefficients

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

end ValueCoefficients

end TopCat

namespace TopCat

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R M : C}

/-- The constant `0`-cochain `(toSSet.obj X).constCochain e`, as a cocycle. -/
def constSingularCocycle (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C] (e : R ⟶ M) :
    (X.singularCochainComplex R k M).cycles 0 :=
  (X.singularCochainComplex R k M).moduleCatCyclesMk ((toSSet.obj X).constCochain e) 1
    (by simp)
    ((TauCeti.ChainComplex.linearYonedaObj_d_apply 0 1 _).trans
      ((toSSet.obj X).d_comp_constCochain e))

/-- The constant `0`-cocycle has underlying cochain the constant `0`-cochain. -/
@[simp]
lemma iCycles_constSingularCocycle (X : TopCat.{w}) (k : Type*) [Ring k] [Linear k C]
    (e : R ⟶ M) :
    dsimp% only [ChainComplex.linearYonedaObj_X, CategoryTheory.linearYoneda_obj_obj_carrier]
    (X.singularCochainComplex R k M).iCycles 0 (X.constSingularCocycle k e) =
      (toSSet.obj X).constCochain e :=
  HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _

/-- Pulling back the class of a constant `0`-cocycle along a continuous map gives the class of the
constant `0`-cocycle with the same value. -/
@[simp]
lemma singularCohomologyMap_homologyπ_constSingularCocycle {X Y : TopCat.{w}} (f : X ⟶ Y)
    (k : Type*) [Ring k] [Linear k C] (e : R ⟶ M) :
    TopCat.singularCohomologyMap f 0
        ((Y.singularCochainComplex R k M).homologyπ 0 (Y.constSingularCocycle k e)) =
      (X.singularCochainComplex R k M).homologyπ 0 (X.constSingularCocycle k e) := by
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.homologyπ_naturality,
    ConcreteCategory.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    iCycles_constSingularCocycle, iCycles_constSingularCocycle]
  exact (singularCochainComplexMap_f_apply f 0 _).trans
    (SSet.chainComplexMap_f_comp_constCochain _ _)

end TopCat

/-! ## Complex conjugation

The coefficient involution follows the construction on constant complex sheaves in
[HodgeConjecture PR #184](https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Definitions/AlgebraicGeometry/Hodge/Filtration.lean#L857-L879).
Here we use real-linear maps on singular cochain values. -/

namespace TopCat

/-- Complex conjugation on singular cohomology, as a real-linear map. -/
def singularCohomologyConj (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℂ) n ⟶
      X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℂ) n :=
  X.singularCohomologyValueMap ℝ (ModuleCat.ofHom Complex.conjAe.toLinearMap) n

/-- Conjugation is induced by postcomposition with complex conjugation on cochain values. -/
lemma singularCohomologyConj_def (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomologyConj n =
      X.singularCohomologyValueMap ℝ (ModuleCat.ofHom Complex.conjAe.toLinearMap) n :=
  (rfl)

/-- Multiplication of complex singular cohomology classes by a complex scalar. -/
def singularCohomologyComplexMul (X : TopCat.{0}) (n : ℕ) (c : ℂ) :
    X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℂ) n ⟶
      X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℂ) n :=
  X.singularCohomologyValueMap ℝ (ModuleCat.ofHom (LinearMap.mulLeft ℝ c)) n

/-- Scalar multiplication is induced by postcomposition with left multiplication on values. -/
lemma singularCohomologyComplexMul_def (X : TopCat.{0}) (n : ℕ) (c : ℂ) :
    X.singularCohomologyComplexMul n c =
      X.singularCohomologyValueMap ℝ (ModuleCat.ofHom (LinearMap.mulLeft ℝ c)) n :=
  (rfl)

/-- Complex conjugation on singular cohomology is an involution. -/
@[reassoc (attr := simp)]
lemma singularCohomologyConj_comp_conj (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomologyConj n ≫ X.singularCohomologyConj n = 𝟙 _ :=
  (X.singularCohomologyValueIso (R := ModuleCat.of ℝ ℝ) ℝ
    Complex.conjAe.toLinearEquiv.toModuleIso n).hom_inv_id

/-- Conjugating a scalar multiple conjugates the scalar. -/
lemma singularCohomologyComplexMul_comp_conj (X : TopCat.{0}) (n : ℕ) (c : ℂ) :
    X.singularCohomologyComplexMul n c ≫ X.singularCohomologyConj n =
      X.singularCohomologyConj n ≫ X.singularCohomologyComplexMul n (starRingEnd ℂ c) := by
  unfold singularCohomologyComplexMul singularCohomologyConj
  rw [← singularCohomologyValueMap_comp, ← singularCohomologyValueMap_comp]
  have h : ModuleCat.ofHom (LinearMap.mulLeft ℝ c) ≫
      ModuleCat.ofHom Complex.conjAe.toLinearMap =
      ModuleCat.ofHom Complex.conjAe.toLinearMap ≫
        ModuleCat.ofHom (LinearMap.mulLeft ℝ (starRingEnd ℂ c)) := by
    ext z
    exact map_mul (starRingEnd ℂ) c z
  rw [h]

/-- Classes obtained from real coefficients are fixed by conjugation. -/
@[reassoc (attr := simp)]
lemma singularCohomologyValueMap_real_comp_conj (X : TopCat.{0}) (n : ℕ) :
    X.singularCohomologyValueMap (R := ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.ofHom Complex.ofRealAm.toLinearMap) n ≫ X.singularCohomologyConj n =
      X.singularCohomologyValueMap ℝ (ModuleCat.ofHom Complex.ofRealAm.toLinearMap) n := by
  unfold singularCohomologyConj
  rw [← singularCohomologyValueMap_comp]
  have h : ModuleCat.ofHom Complex.ofRealAm.toLinearMap ≫
      ModuleCat.ofHom Complex.conjAe.toLinearMap =
      ModuleCat.ofHom Complex.ofRealAm.toLinearMap := by
    ext; simp
  rw [h]

/-- Complex conjugation commutes with pullback along a continuous map. -/
@[reassoc]
lemma singularCohomologyConj_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    TopCat.singularCohomologyMap f n ≫ X.singularCohomologyConj n =
      Y.singularCohomologyConj n ≫ TopCat.singularCohomologyMap f n := by
  exact singularCohomologyValueMap_naturality f ℝ
    (ModuleCat.ofHom Complex.conjAe.toLinearMap) n

end TopCat

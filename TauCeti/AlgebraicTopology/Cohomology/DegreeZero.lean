/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.Category.TopCat.Monoidal
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

/-!
# Degree-zero singular cohomology as functions on path components

Let `k` be a commutative ring and `X` a space. A class `u ∈ H⁰(X; k)` has a value
`u(x) ∈ k` at every point `x : X` (`TauCeti.singularCohomologyZeroEval`): the Kronecker pairing of
`u` with the class `[x] ∈ H₀(X; k)` of the point, equivalently the value at the unique point of the
pullback of `u` along `x : pt ⟶ X` (`TauCeti.singularCohomologyZeroEval_naturality`). On the class
of a `0`-cocycle it is the value of the cocycle on the point
(`TauCeti.singularCohomologyZeroEval_homologyπ`). These values identify `H⁰(X; k)` with the
functions `X → k` that are constant on path components:

* a class is determined by its values (`TauCeti.singularCohomologyZero_ext`), since the Kronecker
  map `H⁰(X; k) ⟶ Hom(H₀(X; k), k)` is bijective and the point classes generate `H₀(X; k)`;
* its values agree at points joined by a path (`TauCeti.singularCohomologyZeroEval_eq_of_joined`);
* conversely every function constant on path components is the function of values of a class
  (`TauCeti.exists_singularCohomologyZeroEval_eq`), through Mathlib's identification of `H₀(X; k)`
  with the coproduct of copies of `k` over the path components.

The value is defined more generally, as a morphism `H⁰(X; k, M) ⟶ M`, for a class
`u ∈ H⁰(X; k, M)` with values in any module `M` (`TauCeti.singularCohomologyZeroEvalHom`), and
`TauCeti.singularCohomologyZeroEval` is its case `M = k`. Naturality in the space
(`TauCeti.singularCohomologyMap_comp_singularCohomologyZeroEvalHom`) and in the values
(`TauCeti.singularCohomologyValueMap_comp_singularCohomologyZeroEvalHom`), constancy on path
components (`TauCeti.singularCohomologyZeroEvalHom_eq_of_joined`) and the determination of a class
by its values (`TauCeti.singularCohomologyZeroEvalHom_ext`) are proved for any `M`; on a
path-connected space the value at a point is an isomorphism `H⁰(X; k, M) ≅ M`
(`TauCeti.isIso_singularCohomologyZeroEvalHom`). For a
Serre fibration these are the evaluations of the zeroth cohomology of the fibres at the points of
the total space.

The unit of the cup product, the class `TopCat.singularCohomologyZeroOne` of the constant
cocycle `1`, has the value `1` everywhere, and on a path-connected space every degree-zero class
is its value at any point times the unit
(`TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne`), so evaluation at a point
gives a `k`-linear equivalence `H⁰(X; k) ≃ₗ[k] k` (`TauCeti.singularCohomologyZeroEvalEquiv`);
in particular the unit spans `H⁰(X; k)` (`TauCeti.span_singularCohomologyZeroOne_eq_top`).
Pulling back along the constant map at `x` gives the value at `x` times the unit
(`TauCeti.singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul`), which reduces
multiplicativity of the values for the cup product
(`TauCeti.singularCohomologyZeroEval_singularCup`) to the unit law on a point, and implies that
restricting `pr₂^* b + pr₁^* θ ⌣ pr₂^* c` along `TopCat.prodFiberInclusion X Y p` yields
`b + θ(p) • c` (`TopCat.singularCohomologyMap_prodFiberInclusion_add_singularCup`).

Consequently invertibility in `H⁰(X; k)` can be tested pointwise, one path component at a time: a
square matrix of degree-zero classes whose matrices of values are invertible at every point is
invertible for the cup product (`TauCeti.exists_singularCup_matrix_eq_one`), and in particular a
class whose values are units is a unit (`TauCeti.exists_singularCup_eq_one`). The inverse has, at
every point, the inverse matrix of values; it is a class because the matrix of values, and so its
inverse, is constant on path components. The cup product with a unit is a bijection of the
cohomology with any coefficients (`TauCeti.bijective_singularCup_left_of_singularCup_eq_one`, and
`TauCeti.bijective_singularCup_right_of_singularCup_eq_one` for the unit on the left), so the cup
product with a class whose values are units is bijective in every degree
(`TauCeti.bijective_singularCup_left_of_forall_isUnit`, and
`TauCeti.bijective_singularCup_right_of_forall_isUnit` for the product `a ↦ u ⌣ a` with the class on
the left).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (`H⁰(X; G)` is the group of functions `X → G` constant on path components) and
  Section 3.2.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe w v u

namespace TauCeti

section Kronecker

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] {R M : C}

/-- The Kronecker pairing of the class of a `0`-cocycle `φ` with the class of a point `x` is `φ`
evaluated on the `0`-simplex `x`. -/
@[reassoc (attr := simp)]
lemma singularHomology₀Section_singularKronecker_homologyπ {X : TopCat.{w}} (k : Type*) [Ring k]
    [Linear k C] (x : X) (φ : (X.singularCochainComplex R k M).cycles 0) :
    singularHomology₀Section R x ≫
        X.singularKronecker k 0 ((X.singularCochainComplex R k M).homologyπ 0 φ) =
      (TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫
        (X.singularCochainComplex R k M).iCycles 0 φ := by
  rw [singularHomology₀Section_def, SSet.ιHomology₀_def]
  -- `singularHomologyFunctor` is by definition the homology of the singular chain complex of
  -- `TopCat.toSSet`; the Kronecker computation is applied as a term across that unfolding.
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (X.singularKronecker_homologyπ k 0 φ)).trans
    (HomologicalComplex.liftCycles_i_assoc _ _ _ _ _ _))

end Kronecker

variable {k : Type w} [CommRing k]

section Eval

variable {X Y : TopCat.{w}}

/-- **The value of a degree-zero class at a point, with values in a module.** The value
`u(x) ∈ M` of `u ∈ H⁰(X; k, M)` at `x : X` is the Kronecker pairing of `u` with the class
`[x] ∈ H₀(X; k)` of the point. For `M = k` its underlying linear map is
`TauCeti.singularCohomologyZeroEval x`. -/
def singularCohomologyZeroEvalHom (M : ModuleCat.{w} k) (x : X) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M 0 ⟶ M :=
  ModuleCat.ofHom ((ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf k k M).toLinearMap ∘ₗ
    Linear.leftComp k M (singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x) ∘ₗ
      X.singularKronecker k 0)

lemma singularCohomologyZeroEvalHom_apply (M : ModuleCat.{w} k) (x : X)
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M 0) :
    singularCohomologyZeroEvalHom M x u =
      (singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x ≫ X.singularKronecker k 0 u).hom (1 : k) :=
  (rfl)

/-- The value at `x` of the class of a `0`-cocycle `φ` with values in a module is `φ` evaluated on
the `0`-simplex `x`. -/
@[simp]
lemma singularCohomologyZeroEvalHom_homologyπ (M : ModuleCat.{w} k) (x : X)
    (φ : (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k M).cycles 0) :
    singularCohomologyZeroEvalHom M x
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k M).homologyπ 0 φ) =
      ((TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫
        (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k M).iCycles 0 φ).hom (1 : k) := by
  rw [singularCohomologyZeroEvalHom_apply, singularHomology₀Section_singularKronecker_homologyπ]

/-- **Naturality of the values**: pulling back along `f : X ⟶ Y` and taking the value at `x` is
taking the value at `f x`. -/
@[reassoc (attr := simp)]
lemma singularCohomologyMap_comp_singularCohomologyZeroEvalHom (M : ModuleCat.{w} k) (f : X ⟶ Y)
    (x : X) :
    TopCat.singularCohomologyMap f 0 ≫ singularCohomologyZeroEvalHom M x =
      singularCohomologyZeroEvalHom M (f x) := by
  ext u
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, singularCohomologyZeroEvalHom_apply,
    TopCat.singularKronecker_naturality, singularHomology₀Section_naturality_assoc]

/-- **The values of a degree-zero class are constant on path components**, with values in any
module. -/
theorem singularCohomologyZeroEvalHom_eq_of_joined (M : ModuleCat.{w} k) {x y : X}
    (h : Joined x y) : singularCohomologyZeroEvalHom M x = singularCohomologyZeroEvalHom M y := by
  ext u
  rw [singularCohomologyZeroEvalHom_apply, singularCohomologyZeroEvalHom_apply,
    singularHomology₀Section_eq_of_joined _ h]

/-- **The values commute with changes of values**: changing the values of a degree-zero class
along `g : M ⟶ M'` and taking the value at `x` is applying `g` to its value at `x`. -/
@[reassoc (attr := simp)]
lemma singularCohomologyValueMap_comp_singularCohomologyZeroEvalHom {M M' : ModuleCat.{w} k}
    (g : M ⟶ M') (x : X) :
    X.singularCohomologyValueMap (R := 𝟙_ (ModuleCat.{w} k)) k g 0 ≫
        singularCohomologyZeroEvalHom M' x =
      singularCohomologyZeroEvalHom M x ≫ g := by
  ext u
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, singularCohomologyZeroEvalHom_apply,
    TopCat.singularKronecker_coefficient_naturality]

/-- **A degree-zero class is determined by its values at the points**, with values in any
module. -/
theorem singularCohomologyZeroEvalHom_ext {M : ModuleCat.{w} k}
    {u v : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M 0}
    (h : ∀ x : X, singularCohomologyZeroEvalHom M x u = singularCohomologyZeroEvalHom M x v) :
    u = v := by
  refine (X.singularKronecker_bijective_zero k).1 (singularHomology₀_hom_ext _ fun x ↦ ?_)
  ext
  exact h x

/-- **On a path-connected space the value at a point is an isomorphism** `H⁰(X; k, M) ≅ M`: the
Kronecker map is bijective in degree zero, and the class of the point is an isomorphism
`k ≅ H₀(X; k)`. -/
theorem isIso_singularCohomologyZeroEvalHom [PathConnectedSpace X] (M : ModuleCat.{w} k) (x : X) :
    IsIso (singularCohomologyZeroEvalHom M x) := by
  let i : 𝟙_ (ModuleCat.{w} k) ≅ _ :=
    ⟨singularHomology₀Section _ x, _, singularHomology₀Section_singularHomology₀ε _ x,
      singularHomology₀ε_singularHomology₀Section _ x⟩
  -- Precomposition with the class of the point is the bijection `f ↦ i.hom ≫ f` induced by `i`.
  have h : Function.Bijective
      (Linear.leftComp k M (singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x)) :=
    (i.symm.homFromEquiv (Z := M)).bijective
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf k k M).bijective.comp
    (h.comp (X.singularKronecker_bijective_zero k))

/-- **The value of a degree-zero class at a point**: the value `u(x) ∈ k` of
`u ∈ H⁰(X; k)` at `x : X` is the Kronecker pairing of `u` with the class `[x] ∈ H₀(X; k)` of the
point. It is the underlying linear map of `TauCeti.singularCohomologyZeroEvalHom` for `M = k`. -/
def singularCohomologyZeroEval (x : X) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0 →ₗ[k] k :=
  (singularCohomologyZeroEvalHom (𝟙_ (ModuleCat.{w} k)) x).hom

/-- With values in the ring, the value of a degree-zero class at a point is
`TauCeti.singularCohomologyZeroEval`. -/
@[simp]
lemma hom_singularCohomologyZeroEvalHom (x : X) :
    (singularCohomologyZeroEvalHom (𝟙_ (ModuleCat.{w} k)) x).hom = singularCohomologyZeroEval x :=
  (rfl)

lemma singularCohomologyZeroEval_apply (x : X)
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
    singularCohomologyZeroEval x u =
      (singularHomology₀Section (𝟙_ (ModuleCat.{w} k)) x ≫
        X.singularKronecker k 0 u).hom (1 : k) :=
  (rfl)

/-- The value at `x` of the class of a `0`-cocycle `φ` is `φ` evaluated on the `0`-simplex `x`. -/
@[simp]
lemma singularCohomologyZeroEval_homologyπ (x : X)
    (φ : (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).cycles 0) :
    singularCohomologyZeroEval x
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ 0
          φ) =
      ((TopCat.toSSet.obj X).ιChainComplex (TopCat.toSSetObj₀Equiv.symm x) ≫
        (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).iCycles 0
          φ).hom (1 : k) :=
  singularCohomologyZeroEvalHom_homologyπ _ x φ

/-- **A degree-zero class is determined by its values at the points.** -/
theorem singularCohomologyZero_ext
    {u v : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0}
    (h : ∀ x : X, singularCohomologyZeroEval x u = singularCohomologyZeroEval x v) : u = v :=
  singularCohomologyZeroEvalHom_ext h

/-- **Naturality of the values**: the value of a pulled-back class `f^* u` at `x` is the value of
`u` at `f x`. -/
@[simp]
lemma singularCohomologyZeroEval_naturality (f : X ⟶ Y) (x : X)
    (u : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
    singularCohomologyZeroEval x (TopCat.singularCohomologyMap f 0 u) =
      singularCohomologyZeroEval (f x) u :=
  ConcreteCategory.congr_hom (singularCohomologyMap_comp_singularCohomologyZeroEvalHom _ f x) u

/-- **The values of a degree-zero class are constant on path components.** -/
theorem singularCohomologyZeroEval_eq_of_joined {x y : X} (h : Joined x y)
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
    singularCohomologyZeroEval x u = singularCohomologyZeroEval y u :=
  ConcreteCategory.congr_hom (singularCohomologyZeroEvalHom_eq_of_joined _ h) u

/-- **Every function constant on path components is the function of values of a degree-zero
class.** -/
theorem exists_singularCohomologyZeroEval_eq (f : X → k)
    (hf : ∀ x y : X, Joined x y → f x = f y) :
    ∃ u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0,
      ∀ x : X, singularCohomologyZeroEval x u = f x := by
  let f' : ZerothHomotopy X → k := Quotient.lift f hf
  obtain ⟨u, hu⟩ := (X.singularKronecker_bijective_zero (R := 𝟙_ (ModuleCat.{w} k))
    (M := 𝟙_ (ModuleCat.{w} k)) k).2
    ((X.singularHomology₀Iso _).hom ≫ Sigma.desc fun c ↦ f' c • 𝟙 _)
  refine ⟨u, fun x ↦ ?_⟩
  rw [singularCohomologyZeroEval_apply, hu,
    singularHomology₀Section_singularHomology₀Iso_hom_assoc, Sigma.ι_comp_desc]
  simp [f', ZerothHomotopy.mk]

end Eval

end TauCeti

namespace TopCat

variable {k : Type w} [CommRing k] (X : TopCat.{w})

/-- **The unit of the cup product** in `H⁰(X; k)`: the class of the constant cocycle `1`. -/
def singularCohomologyZeroOne :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0 :=
  (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ 0
    (X.constSingularCocycle k (𝟙 (𝟙_ (ModuleCat.{w} k))))

lemma singularCohomologyZeroOne_def :
    singularCohomologyZeroOne (k := k) X =
      (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ 0
        (X.constSingularCocycle k (𝟙 (𝟙_ (ModuleCat.{w} k)))) :=
  (rfl)

/-- **The left unit law** for the cup product with the unit class, with coefficients in any
module `M`. -/
@[simp]
lemma singularCup_singularCohomologyZeroOne_left {M : ModuleCat.{w} k} {q : ℕ} (h : 0 + q = q)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M q) :
    X.singularCup k (λ_ _).inv (λ_ M).hom 0 q q h (singularCohomologyZeroOne X) b = b :=
  X.singularCup_constSingularCocycle_left k (η := 𝟙 _) (by simp) (by simp) h b

/-- **The right unit law** for the cup product with the unit class. -/
@[simp]
lemma singularCup_singularCohomologyZeroOne_right {p : ℕ} (h : p + 0 = p)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    X.singularCup k (λ_ _).inv (λ_ _).hom p 0 p h a (singularCohomologyZeroOne X) = a :=
  X.singularCup_constSingularCocycle_right k (η := 𝟙 _) (by simp [unitors_inv_equal])
    (by simp [unitors_equal]) h a

end TopCat

namespace TauCeti

variable {k : Type w} [CommRing k]

section Unit

variable {X : TopCat.{w}}

/-- The unit class pulls back to the unit class. -/
@[simp]
lemma singularCohomologyMap_singularCohomologyZeroOne {Y : TopCat.{w}} (f : X ⟶ Y) :
    TopCat.singularCohomologyMap f 0 (Y.singularCohomologyZeroOne (k := k)) =
      X.singularCohomologyZeroOne :=
  TopCat.singularCohomologyMap_homologyπ_constSingularCocycle f k _

/-- The unit class has the value `1` at every point. -/
@[simp]
lemma singularCohomologyZeroEval_singularCohomologyZeroOne (x : X) :
    singularCohomologyZeroEval x (X.singularCohomologyZeroOne (k := k)) = 1 := by
  rw [TopCat.singularCohomologyZeroOne_def, singularCohomologyZeroEval_homologyπ,
    TopCat.iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain]
  rfl

/-- On a path-connected space every degree-zero class is its value at any point `x₀` times the
unit class. -/
lemma eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne [PathConnectedSpace X]
    (x₀ : X) (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
    u = singularCohomologyZeroEval x₀ u • X.singularCohomologyZeroOne :=
  singularCohomologyZero_ext fun x ↦ by
    rw [singularCohomologyZeroEval_eq_of_joined (PathConnectedSpace.joined x x₀), map_smul,
      singularCohomologyZeroEval_singularCohomologyZeroOne, smul_eq_mul, mul_one]

/-- On a path-connected space the unit class `1` spans `H⁰(X; k)`. -/
theorem span_singularCohomologyZeroOne_eq_top [PathConnectedSpace X] :
    Submodule.span k {X.singularCohomologyZeroOne (k := k)} = ⊤ :=
  Submodule.eq_top_iff'.2 fun u ↦ Submodule.mem_span_singleton.2
    ⟨_, (eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne
      (Classical.arbitrary X) u).symm⟩

/-- On a path-connected space, evaluation at any point `x₀` identifies `H⁰(X; k)` with `k`,
with inverse sending `c` to `c • 1`. -/
def singularCohomologyZeroEvalEquiv [PathConnectedSpace X] (x₀ : X) :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0 ≃ₗ[k] k :=
  LinearEquiv.ofLinearMap
    (f := singularCohomologyZeroEval x₀)
    (g := LinearMap.toSpanSingleton k _ (X.singularCohomologyZeroOne (k := k)))
    (LinearMap.ext fun c ↦ by simp)
    (LinearMap.ext fun u ↦ (eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne x₀ u).symm)

/-- `TauCeti.singularCohomologyZeroEvalEquiv` evaluates a degree-zero class at `x₀`. -/
@[simp]
lemma singularCohomologyZeroEvalEquiv_apply [PathConnectedSpace X] (x₀ : X)
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
    singularCohomologyZeroEvalEquiv x₀ u = singularCohomologyZeroEval x₀ u :=
  (rfl)

/-- The inverse of `TauCeti.singularCohomologyZeroEvalEquiv` sends `c` to `c • 1`. -/
@[simp]
lemma singularCohomologyZeroEvalEquiv_symm_apply [PathConnectedSpace X] (x₀ : X) (c : k) :
    (singularCohomologyZeroEvalEquiv x₀).symm c = c • X.singularCohomologyZeroOne :=
  (rfl)

/-- Pulling back a degree-zero class along the constant map at `x` gives its value at `x` times
the unit class. -/
@[simp]
lemma singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul {Y : TopCat.{w}} (x : X)
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
    TopCat.singularCohomologyMap (TopCat.const (X := Y) x) 0 u =
      singularCohomologyZeroEval x u • Y.singularCohomologyZeroOne :=
  singularCohomologyZero_ext fun y ↦ by
    rw [singularCohomologyZeroEval_naturality, map_smul,
      singularCohomologyZeroEval_singularCohomologyZeroOne, smul_eq_mul, mul_one,
      TopCat.const_apply]

/-- **The values are multiplicative for the cup product.** -/
@[simp]
theorem singularCohomologyZeroEval_singularCup (x : X)
    (u v : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
    singularCohomologyZeroEval x (X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl u v) =
      singularCohomologyZeroEval x u * singularCohomologyZeroEval x v := by
  have hs (w' : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0) :
      singularCohomologyZeroEval x w' = singularCohomologyZeroEval PUnit.unit
        (TopCat.singularCohomologyMap (TopCat.const (X := TopCat.of PUnit.{w + 1}) x) 0 w') :=
    by rw [singularCohomologyZeroEval_naturality, TopCat.const_apply]
  rw [hs, ← TopCat.singularCup_naturality,
    singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul,
    singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul]
  simp only [map_smul, LinearMap.smul_apply, TopCat.singularCup_singularCohomologyZeroOne_left,
    singularCohomologyZeroEval_singularCohomologyZeroOne, smul_eq_mul, mul_one]
  exact mul_comm _ _

end Unit

section Invertibility

variable {X : TopCat.{w}} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Invertibility of a matrix of degree-zero classes is pointwise**: if `A` is a square matrix of
classes in `H⁰(X; k)` whose matrix of values `(A i j)(x)` is invertible at every point `x`, then
`A` has a two-sided inverse `B` for the matrix product built from the cup product. -/
theorem exists_singularCup_matrix_eq_one
    (A : ι → ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0)
    (hA : ∀ x : X, IsUnit (Matrix.of fun i j ↦ singularCohomologyZeroEval x (A i j))) :
    ∃ B : ι → ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0,
      (∀ i l, ∑ j, X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl (A i j) (B j l) =
        if i = l then X.singularCohomologyZeroOne else 0) ∧
      (∀ i l, ∑ j, X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl (B i j) (A j l) =
        if i = l then X.singularCohomologyZeroOne else 0) := by
  let Ax : X → Matrix ι ι k := fun x ↦ Matrix.of fun i j ↦ singularCohomologyZeroEval x (A i j)
  have hAx {x y : X} (h : Joined x y) : Ax x = Ax y := by
    ext i j
    exact singularCohomologyZeroEval_eq_of_joined h (A i j)
  have hB (i j : ι) : ∃ b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) 0, ∀ x, singularCohomologyZeroEval x b = (Ax x)⁻¹ i j :=
    exists_singularCohomologyZeroEval_eq _ fun x y h ↦ by rw [hAx h]
  choose B hB using hB
  have key (P Q : ι → ι → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) 0)
      (hPQ : ∀ x, (Matrix.of fun i j ↦ singularCohomologyZeroEval x (P i j)) *
        (Matrix.of fun i j ↦ singularCohomologyZeroEval x (Q i j)) = 1) (i l : ι) :
      ∑ j, X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl (P i j) (Q j l) =
        if i = l then X.singularCohomologyZeroOne else 0 :=
    singularCohomologyZero_ext fun x ↦ by
      have := congrFun (congrFun (hPQ x) i) l
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at this
      rw [map_sum]
      simp only [singularCohomologyZeroEval_singularCup, this]
      split_ifs <;> simp
  have hBx (x : X) : (Matrix.of fun i j ↦ singularCohomologyZeroEval x (B i j)) = (Ax x)⁻¹ := by
    ext i j
    exact hB i j x
  refine ⟨B, key A B fun x ↦ ?_, key B A fun x ↦ ?_⟩
  · rw [hBx]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hA x))
  · rw [hBx]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hA x))

omit [Fintype ι] [DecidableEq ι] in
/-- **A degree-zero class whose values are units is a unit** for the cup product. -/
theorem exists_singularCup_eq_one
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0)
    (hu : ∀ x : X, IsUnit (singularCohomologyZeroEval x u)) :
    ∃ v : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0,
      X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl u v = X.singularCohomologyZeroOne ∧
      X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl v u = X.singularCohomologyZeroOne := by
  obtain ⟨B, h₁, h₂⟩ := exists_singularCup_matrix_eq_one (ι := Unit) (fun _ _ ↦ u)
    fun x ↦ (Matrix.isUnit_iff_isUnit_det _).2 (by simpa using hu x)
  exact ⟨B () (), by simpa using h₁ () (), by simpa using h₂ () ()⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A right inverse for the cup product in `H⁰(X; k)` is a left inverse, by graded
commutativity. -/
private theorem singularCup_eq_one_symm
    {c c' : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0}
    (hcc' : X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl c c' = X.singularCohomologyZeroOne) :
    X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl c' c = X.singularCohomologyZeroOne := by
  simpa [(X.singularCup_gradedComm_tensorUnit k (μ := (λ_ _).hom)
    (by simp [unitors_inv_equal]) (p := 0) (q := 0) (n := 0) rfl c c')] using hcc'

omit [Fintype ι] [DecidableEq ι] in
/-- **The cup product with a unit of `H⁰(X; k)` is bijective**: if `c ⌣ c' = 1` in `H⁰(X; k)`
(hence also `c' ⌣ c = 1`, by graded commutativity), then `a ↦ a ⌣ c` is a bijection of `Hᵖ(X; M)`
for every `k`-module `M`, with inverse `a ↦ a ⌣ c'`. -/
theorem bijective_singularCup_left_of_singularCup_eq_one
    {c c' : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0}
    (hcc' : X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl c c' = X.singularCohomologyZeroOne)
    (M : ModuleCat.{w} k) (p : ℕ) :
    Function.Bijective fun a : X.singularCohomology (ModuleCat.of k k) k M p ↦
      X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (ρ_ M).hom p 0 p rfl a c := by
  -- `(a ⌣ x) ⌣ y = a ⌣ (x ⌣ y) = a` whenever `x ⌣ y = 1`.
  have key (x y : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0)
      (hxy : X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl x y = X.singularCohomologyZeroOne)
      (a : X.singularCohomology (ModuleCat.of k k) k M p) :
      X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (ρ_ M).hom p 0 p rfl
        (X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (ρ_ M).hom p 0 p rfl a x) y = a := by
    rw [TopCat.singularCup_assoc _ k (u₁₂ := (λ_ (𝟙_ (ModuleCat.{w} k))).inv)
      (u := (λ_ (𝟙_ (ModuleCat.{w} k))).inv) (u₂₃ := (λ_ (𝟙_ (ModuleCat.{w} k))).inv)
      (u' := (λ_ (𝟙_ (ModuleCat.{w} k))).inv) (μ₁₂ := (ρ_ M).hom) (μ := (ρ_ M).hom)
      (μ₂₃ := (λ_ (𝟙_ (ModuleCat.{w} k))).hom) (μ' := (ρ_ M).hom) (by monoidal) (by monoidal)
      (p := p) (q := 0) (r := 0) (m := p) (m' := 0) (n := p) rfl rfl rfl rfl, hxy,
      TopCat.singularCohomologyZeroOne_def]
    exact TopCat.singularCup_constSingularCocycle_right _ k (η := 𝟙 _)
      (by simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id]; exact unitors_inv_equal)
      (by simp) rfl a
  exact Function.bijective_iff_has_inverse.2 ⟨fun a ↦ X.singularCup k
    (λ_ (𝟙_ (ModuleCat.{w} k))).inv (ρ_ M).hom p 0 p rfl a c', key c c' hcc',
    key c' c (singularCup_eq_one_symm hcc')⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **The cup product with a degree-zero class whose values are units is bijective**: for such a
class `u ∈ H⁰(X; k)` and a `k`-module `M`, the map `a ↦ a ⌣ u` on `Hᵖ(X; M)`, along the right
unitor `M ⊗ k ≅ M`, is a bijection. Its inverse is the cup product with the inverse of `u` given by
`TauCeti.exists_singularCup_eq_one`. -/
theorem bijective_singularCup_left_of_forall_isUnit (M : ModuleCat.{w} k)
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0)
    (hu : ∀ x : X, IsUnit (singularCohomologyZeroEval x u)) (p : ℕ) :
    Function.Bijective fun a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M p ↦
      X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (ρ_ M).hom p 0 p rfl a u := by
  obtain ⟨v, h₁, -⟩ := exists_singularCup_eq_one u hu
  exact bijective_singularCup_left_of_singularCup_eq_one h₁ M p

omit [Fintype ι] [DecidableEq ι] in
/-- **The cup product on the left with a unit of `H⁰(X; k)` is bijective**: if `c ⌣ c' = 1` in
`H⁰(X; k)` (hence also `c' ⌣ c = 1`, by graded commutativity), then `a ↦ c ⌣ a` is a bijection of
`H^q(X; M)` for every `k`-module `M`, with inverse `a ↦ c' ⌣ a`. -/
theorem bijective_singularCup_right_of_singularCup_eq_one
    {c c' : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0}
    (hcc' : X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl c c' = X.singularCohomologyZeroOne)
    (M : ModuleCat.{w} k) (q : ℕ) :
    Function.Bijective (X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom 0 q q
      (zero_add q) c) := by
  -- `x ⌣ (y ⌣ a) = (x ⌣ y) ⌣ a = a` whenever `x ⌣ y = 1`.
  have key (x y : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0)
      (hxy : X.singularCup k (λ_ _).inv (λ_ _).hom 0 0 0 rfl x y = X.singularCohomologyZeroOne)
      (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M q) :
      X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom 0 q q (zero_add q) x
        (X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom 0 q q (zero_add q) y a) =
          a := by
    rw [← TopCat.singularCup_assoc _ k (u₁₂ := (λ_ (𝟙_ (ModuleCat.{w} k))).inv)
      (u := (λ_ (𝟙_ (ModuleCat.{w} k))).inv) (u₂₃ := (λ_ (𝟙_ (ModuleCat.{w} k))).inv)
      (u' := (λ_ (𝟙_ (ModuleCat.{w} k))).inv) (μ₁₂ := (λ_ (𝟙_ (ModuleCat.{w} k))).hom)
      (μ := (λ_ M).hom) (μ₂₃ := (λ_ M).hom) (μ' := (λ_ M).hom) (by monoidal) (by monoidal)
      (m := 0) rfl (zero_add q) (zero_add q) (zero_add q), hxy,
      TopCat.singularCup_singularCohomologyZeroOne_left]
  exact Function.bijective_iff_has_inverse.2 ⟨X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv
    (λ_ M).hom 0 q q (zero_add q) c', key c' c (singularCup_eq_one_symm hcc'),
    key c c' hcc'⟩

omit [Fintype ι] [DecidableEq ι] in
/-- **The cup product on the left with a degree-zero class whose values are units is bijective**:
for such a class `u ∈ H⁰(X; k)` and a `k`-module `M`, the map `a ↦ u ⌣ a` on `H^q(X; M)`, along the
left unitor `k ⊗ M ≅ M`, is a bijection. Its inverse is the cup product with the inverse of `u`
given by `TauCeti.exists_singularCup_eq_one`. -/
theorem bijective_singularCup_right_of_forall_isUnit (M : ModuleCat.{w} k)
    (u : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0)
    (hu : ∀ x : X, IsUnit (singularCohomologyZeroEval x u)) (q : ℕ) :
    Function.Bijective (X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom 0 q q
      (zero_add q) u) := by
  obtain ⟨v, h₁, -⟩ := exists_singularCup_eq_one u hu
  exact bijective_singularCup_right_of_singularCup_eq_one h₁ M q

end Invertibility

end TauCeti

namespace TopCat

open CartesianMonoidalCategory

variable {k : Type w} [CommRing k] (M : ModuleCat.{w} k)

/-- Restricting `pr₂^* b + pr₁^* θ ⌣ pr₂^* c` (`θ ∈ H⁰(X; k)`) along
`TopCat.prodFiberInclusion X Y p` yields `b + θ(p) • c`. -/
theorem singularCohomologyMap_prodFiberInclusion_add_singularCup (X Y : TopCat.{w}) (p : X) (n : ℕ)
    (θ : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0)
    (b c : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
    TopCat.singularCohomologyMap (prodFiberInclusion X Y p) n
        (TopCat.singularCohomologyMap (snd X Y) n b +
          (X ⊗ Y).singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ M).hom 0 n n (zero_add n)
            (TopCat.singularCohomologyMap (fst X Y) 0 θ)
            (TopCat.singularCohomologyMap (snd X Y) n c)) =
      b + TauCeti.singularCohomologyZeroEval p θ • c := by
  have hsnd (y : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k M n) :
      TopCat.singularCohomologyMap (prodFiberInclusion X Y p) n
        (TopCat.singularCohomologyMap (snd X Y) n y) = y := by
    rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, prodFiberInclusion_snd,
      TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]
  rw [map_add, hsnd, ← TopCat.singularCup_naturality, hsnd, ← ConcreteCategory.comp_apply,
    ← TopCat.singularCohomologyMap_comp, prodFiberInclusion_fst,
    TauCeti.singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul, map_smul,
    LinearMap.smul_apply, TopCat.singularCohomologyZeroOne_def,
    Y.singularCup_constSingularCocycle_left k (η := 𝟙 _) (by monoidal) (by monoidal) (zero_add n)]

end TopCat

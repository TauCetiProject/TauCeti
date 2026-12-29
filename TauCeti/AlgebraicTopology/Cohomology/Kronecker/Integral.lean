/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.BaseChange
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift

/-!
# Values of cohomology classes on integral homology classes

A class `a ∈ Hⁿ(X; k)` with coefficients in a commutative ring `k` takes values in `k` on the
classes of `Hₙ(X; ℤ)`. The Kronecker map `TopCat.singularKronecker` evaluates
cohomology over `k` on homology over the same ring; this file evaluates on integral homology, by
first reading `a` on integral chains (`TopCat.restrictScalarsCohomologyMap`). On the image of an
integral class the value is the Kronecker number of that class, cast to `k`. This is how rational
classes, such as the first Chern class of an orbifold line bundle, are paired with integral cycles.

For `k = ℤ/2` and homology with coefficients in `ℤ` rather than `ULift ℤ`, the evaluation through
the reduction of homology modulo two is `TopCat.modTwoKronecker`.

## Main definitions and results

* `TopCat.integralKronecker`: the value of a class of `Hⁿ(X; k)` on a class of `Hₙ(X; ℤ)`.
* `TopCat.integralKronecker_singularCohomologyRingCoefficientMap`: its value on the image in
  `Hⁿ(X; k)` of an integral class.
* `TopCat.integralKronecker_naturality`: `⟨f^* a, z⟩ = ⟨a, f_* z⟩`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (the universal coefficient theorem) and Section 3.A (change of coefficients).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

namespace TopCat

variable (X : TopCat.{0}) (k : Type) [CommRing k]

/-- `TopCat.integralKronecker`, with values in the restriction of scalars of `k`. -/
private def integralKroneckerAux (n : ℕ) :
    X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n →+
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X
        →ₗ[ℤ] (ModuleCat.restrictScalars (Int.castRingHom k)).obj (𝟙_ (ModuleCat.{0} k))) :=
  letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  ModuleCat.homAddEquiv.toAddMonoidHom.comp <| (X.singularKronecker ℤ n).toAddMonoidHom.comp
    (X.restrictScalarsCohomologyMap (Int.castRingHom k)
      (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) n).hom.toAddMonoidHom

/-- **The values of a cohomology class on integral homology classes.** A class `a ∈ Hⁿ(X; k)` with
coefficients in a commutative ring `k` has a value `⟨a, z⟩ ∈ k` on every class `z ∈ Hₙ(X; ℤ)`,
additive in `a` and in `z`. -/
def integralKronecker (n : ℕ) :
    X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n →+
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X →+
        k) where
  toFun a := (X.integralKroneckerAux k n a).toAddMonoidHom
  map_zero' := by ext z; exact congr($(map_zero (X.integralKroneckerAux k n)) z)
  map_add' a b := by ext z; exact congr($(map_add (X.integralKroneckerAux k n) a b) z)

/-- The value of `a` on an integral class is the Kronecker number of `a` read on integral chains. -/
theorem integralKronecker_apply (n : ℕ)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    letI : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    X.integralKronecker k n a z =
      (X.singularKronecker ℤ n (X.restrictScalarsCohomologyMap (Int.castRingHom k)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) n a)).hom z :=
  (rfl)

/-- **The value of an integral class is its Kronecker number.** If `a ∈ Hⁿ(X; ℤ)` and
`z ∈ Hₙ(X; ℤ)`, the value on `z` of the image of `a` in `Hⁿ(X; k)` is the integer `⟨a, z⟩`, cast to
`k`. -/
@[simp]
theorem integralKronecker_singularCohomologyRingCoefficientMap (n : ℕ)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    X.integralKronecker k n (X.singularCohomologyRingCoefficientMap (Int.castRingHom k) n
      (X.uliftIntegralCohomologyEquiv n a)) z = (((X.singularKronecker ℤ n a).hom z).down : k) := by
  rw [← X.singularKronecker_uliftIntegralCohomologyEquiv n a z]
  set b := X.uliftIntegralCohomologyEquiv n a
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  have h1 := X.restrictScalarsCohomologyMap_singularCohomologyRingCoefficientMap
    (Int.castRingHom k) n b
  have h2 := X.singularKronecker_singularCohomologyChainCoefficientMap ℤ
    (ModuleCat.ofHom (ULift.moduleEquiv.{0, 0} (R := ℤ) (M := ℤ)).toLinearMap) n
    (X.singularCohomologyValueMap ℤ (ModuleCat.unitToRestrictScalars (Int.castRingHom k)) n b)
  have h3 := X.singularKronecker_coefficient_naturality ℤ
    (ModuleCat.unitToRestrictScalars (Int.castRingHom k)) n b
  have h4 := (congrArg (X.singularKronecker ℤ n) h1).trans
    (h2.trans (congrArg (((singularHomologyFunctor (ModuleCat ℤ) n).map (ModuleCat.ofHom
      (ULift.moduleEquiv.{0, 0} (R := ℤ) (M := ℤ)).toLinearMap)).app X ≫ ·) h3))
  have h5 : uliftIntIso.hom =
      ModuleCat.ofHom (ULift.moduleEquiv.{0, 0} (R := ℤ) (M := ℤ)).toLinearMap := by
    ext n
    exact uliftIntIso_hom_apply n
  rw [uliftIntHomologyIso_hom, h5]
  exact (congrArg (fun φ ↦ φ.hom z) h4).trans
    (ModuleCat.unitToRestrictScalars_apply (Int.castRingHom k) _)

/-- **Naturality.** The value of `f^* a` on `z` is the value of `a` on `f_* z`. -/
theorem integralKronecker_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (a : Y.singularCohomology (𝟙_ (ModuleCat.{0} k)) k (𝟙_ (ModuleCat.{0} k)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    X.integralKronecker k n (TopCat.singularCohomologyMap f n a) z =
      Y.integralKronecker k n a ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map f).hom z) := by
  let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
  have h1 := ConcreteCategory.congr_hom (restrictScalarsCohomologyMap_naturality
    (Int.castRingHom k) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) f n) a
  have h2 := singularKronecker_naturality f ℤ n (Y.restrictScalarsCohomologyMap (Int.castRingHom k)
      (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom k)) n a)
  exact congrArg (fun φ ↦ φ.hom z) ((congrArg (X.singularKronecker ℤ n) h1).trans h2)

end TopCat

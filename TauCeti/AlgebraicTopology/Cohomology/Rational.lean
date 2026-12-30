/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Category.ModuleCat.RatAddCircle

/-!
# The image of integral cohomology in rational cohomology

Rational singular cohomology is taken here in the form `Hⁿ(X; ℤ, ℚ)`: the cohomology of the complex
of homomorphisms from the integral singular chains of `X` to `ℚ`. It is paired with integral
homology by the Kronecker map, with values in `ℚ`. The inclusion `ℤ → ℚ` induces the map

`TopCat.singularCohomologyIntegralToRational X n : Hⁿ(X; ℤ) ⟶ Hⁿ(X; ℚ)`,

which is natural in `X` and compatible with the evaluation on integral homology classes. Since `ℚ`
is uniquely divisible, so is `Hⁿ(X; ℚ)`: a rational class can be defined by prescribing a nonzero
multiple of it (`TopCat.bijective_nsmul_singularCohomology_rat`).

## Main definitions and results

* `TopCat.singularCohomologyIntegralToRational`: the map from integral to rational cohomology.
* `TopCat.singularCohomologyIntegralToRational_singularCohomologyMap`: its naturality.
* `TopCat.singularKronecker_singularCohomologyIntegralToRational`: evaluating the rational image of
  a class is evaluating the class.
* `TopCat.bijective_nsmul_singularCohomology_rat`: multiplication by a nonzero natural number is
  bijective on rational cohomology.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti

namespace TopCat

variable (X : TopCat.{0}) (n : ℕ)

/-- The map `Hⁿ(X; ℤ) ⟶ Hⁿ(X; ℚ)` from integral to rational singular cohomology, induced by the
inclusion `ℤ → ℚ` of cochain values. -/
def singularCohomologyIntegralToRational :
    X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ⟶
      X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℚ) n :=
  X.singularCohomologyValueMap ℤ (uliftIntHom (N := ModuleCat.of ℤ ℚ) (1 : ℚ)) n

/-- The map from integral to rational cohomology is the map induced by the inclusion `ℤ → ℚ` of
cochain values. -/
theorem singularCohomologyIntegralToRational_def :
    X.singularCohomologyIntegralToRational n =
      X.singularCohomologyValueMap ℤ (uliftIntHom (N := ModuleCat.of ℤ ℚ) (1 : ℚ)) n :=
  (rfl)

variable {X n}

/-- The map from integral to rational cohomology commutes with pullback along continuous maps. -/
theorem singularCohomologyIntegralToRational_singularCohomologyMap {Y : TopCat.{0}} (f : X ⟶ Y)
    (c : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n) :
    X.singularCohomologyIntegralToRational n (TopCat.singularCohomologyMap f n c) =
      TopCat.singularCohomologyMap f n (Y.singularCohomologyIntegralToRational n c) :=
  singularCohomologyValueMap_singularCohomologyMap_apply f ℤ _ n c

/-- Evaluating the rational image of an integral cohomology class on an integral homology class is
evaluating the class. -/
theorem singularKronecker_singularCohomologyIntegralToRational
    (c : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) :
    (X.singularKronecker ℤ n (X.singularCohomologyIntegralToRational n c)).hom z =
      (((X.singularKronecker ℤ n c).hom z).down : ℚ) := by
  rw [singularCohomologyIntegralToRational, TopCat.singularCohomologyValueMap,
    singularKronecker_coefficient_naturality, ModuleCat.hom_comp, LinearMap.comp_apply,
    uliftIntHom_apply]
  exact zsmul_one _

/-- **Rational cohomology is uniquely divisible**: multiplication by a nonzero natural number is
bijective on `Hⁿ(X; ℚ)`. -/
theorem bijective_nsmul_singularCohomology_rat {R : ModuleCat.{0} ℤ} {k : ℕ} (hk : k ≠ 0) :
    Function.Bijective fun x : X.singularCohomology R ℤ (ModuleCat.of ℤ ℚ) n ↦ k • x := by
  simpa only [Nat.cast_smul_eq_nsmul] using X.bijective_smul_singularCohomology (R := R) n
    (ModuleCat.isIso_zsmul_id_rat (Int.natCast_ne_zero.2 hk))

end TopCat

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.MonicPolynomial
public import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# Closed point weights and formal logarithms of polynomial L-series

A weight on the closed points of the affine line over a finite field gives a multiplicative
function on monic polynomials by taking a product over the irreducible factors with multiplicity.
The logarithm of its L-series recovers the weighted sums over all finite extensions. This lets
us identify series defined by exponentiating such sums with Euler products, while computing
their coefficients without division.
-/

public section

open PowerSeries UniqueFactorizationMonoid
open scoped Polynomial

namespace TauCeti.Polynomial

/-- Extend weights on monic irreducibles multiplicatively by unique factorization.
The values of `w` on other polynomials are immaterial. -/
theorem isMonicMultiplicative_prod_normalizedFactors {F : Type*} [CommRing F] [IsDomain F]
    [NormalizationMonoid F] [UniqueFactorizationMonoid F[X]]
    {R : Type*} [CommMonoid R] (w : F[X] → R) :
    IsMonicMultiplicative (fun g ↦ ((normalizedFactors g).map w).prod) := by
  rw [isMonicMultiplicative_iff]
  refine ⟨by simp, fun g h hg hh ↦ ?_⟩
  rw [normalizedFactors_mul hg.ne_zero hh.ne_zero, Multiset.map_add, Multiset.prod_add]

variable {F : Type*} [Field F] [Finite F] {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The formal logarithm of the L-series of a multiplicative weight has coefficient
`Sₙ / n` in positive degree `n`, where `Sₙ` is the power sum over closed points. -/
theorem logOf_lSeries {w : F[X] → R} (hw : IsMonicMultiplicative w) :
    logOf (lSeries w) = mk fun n ↦ (n : ℚ)⁻¹ • lSeriesPowerSum w n := by
  rw [logOf_eq_mk_iff (constantCoeff_lSeries_of_isMonicMultiplicative hw)]
  apply X_mul_cancel
  rw [X_mul_derivative_lSeries hw, ← mul_assoc]
  congr 1
  ext (_ | n) <;> simp [coeff_succ_X_mul, lSeriesPowerSum_zero]

/-- For arbitrary local weights `w`, the coefficient of the logarithm of the Euler product
in degree `[E : F]` is the sum of the lifted weights over `E` divided by `[E : F]`. -/
theorem coeff_logOf_lSeries_prod_normalizedFactors [DecidableEq F] (E : Type*) [Field E]
    [Finite E] [Algebra F E] (w : F[X] → R) :
    coeff (Module.finrank F E)
        (logOf (lSeries fun g ↦ ((normalizedFactors g).map w).prod)) =
      (Module.finrank F E : ℚ)⁻¹ • extensionSum E w := by
  rw [logOf_lSeries (isMonicMultiplicative_prod_normalizedFactors w), coeff_mk,
    lSeriesPowerSum_eq_extensionSum]
  congr 1
  apply extensionSum_congr
  intro g hg hi
  simp [normalizedFactors_irreducible hi, hg.normalize_eq_self]

end TauCeti.Polynomial

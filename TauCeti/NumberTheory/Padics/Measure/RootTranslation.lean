/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.PowerSeries.Translation
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Integral root translation of power series

For a `p`-th root of unity `ζ` in the integers of `ℂ_p`, we use
`PowerSeries.cyclotomicTranslate` from `TauCeti.RingTheory.PowerSeries.Translation`
along the inclusion of `ℤ_p`. On polynomials, extending coefficients to `ℂ_p`
gives evaluation at `ζ ^ i * (1 + X) - 1` with the canonical coefficient map
(`map_cyclotomicTranslate_coe`). A polynomial with unit constant coefficient
remains a unit after this evaluation (`isUnit_eval₂_cyclotomicTranslate`).

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  §3.5.3–5, equations (3-5), (3-6), (3-9).
-/

public section

open scoped Topology NNReal PowerSeries.WithPiTopology
open PowerSeries
open PadicComplex (continuous_integralCoefficientMap isTopologicallyNilpotent_sub_one)

namespace TauCeti.IwasawaAveraging

variable (p : ℕ) [Fact p.Prime]

/-- On polynomials, extending a root translation to `ℂ_p` gives evaluation at the same
translated variable with the canonical p-adic coefficient inclusion. -/
theorem map_cyclotomicTranslate_coe (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (P : Polynomial ℤ_[p]) :
    PowerSeries.map (𝓞_ℂ_[p]).subtype (cyclotomicTranslate
      (continuous_integralCoefficientMap p) (isTopologicallyNilpotent_sub_one p ζ hζ) i P) =
      P.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
        (C ((ζ : ℂ_[p]) ^ i) * (1 + X) - 1) := by
  rw [cyclotomicTranslate_coe, Polynomial.hom_eval₂]
  simp only [map_sub, map_mul, map_add, map_one, map_X, map_C]
  congr 1
  ext a
  simp

/-- A polynomial with unit constant term stays a unit after an integral root translation
and extension of coefficients to `ℂ_p`. In particular the translated denominator is nonzero. -/
theorem isUnit_eval₂_cyclotomicTranslate (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0)) :
    IsUnit (Q.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
      (C ((ζ : ℂ_[p]) ^ i) * (1 + X) - 1)) := by
  have hunit : IsUnit (Q : PowerSeries ℤ_[p]) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hQ)
  rw [← map_cyclotomicTranslate_coe p ζ hζ]
  exact (hunit.map (cyclotomicTranslate (continuous_integralCoefficientMap p)
      (isTopologicallyNilpotent_sub_one p ζ hζ) i)).map (PowerSeries.map (𝓞_ℂ_[p]).subtype)

/-! Sanity checks: the zeroth translation fixes `X`; the dyadic first translation retains its
nonzero constant term and its root-of-unity scalar. -/

example (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) :
    cyclotomicTranslate (continuous_integralCoefficientMap p)
      (isTopologicallyNilpotent_sub_one p ζ hζ) 0 X = X := by simp

example : cyclotomicTranslate (continuous_integralCoefficientMap 2)
    (isTopologicallyNilpotent_sub_one 2 (-1) (by norm_num)) 1 X =
    (-2 - X : PowerSeries 𝓞_ℂ_[2]) := by
  simp only [cyclotomicTranslate_X, pow_one, map_neg, map_one]
  ring

example : cyclotomicTranslate (continuous_integralCoefficientMap 2)
    (isTopologicallyNilpotent_sub_one 2 (-1) (by norm_num)) 1 ((1 + X) ^ 3) =
    (-(1 + X) ^ 3 : PowerSeries 𝓞_ℂ_[2]) := by
  simp only [map_pow, cyclotomicTranslate_one_add_X, pow_one, map_neg, map_one]
  ring

end TauCeti.IwasawaAveraging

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

For a `p`-th root of unity `ζ` in the integers of `ℂ_p`, substitution at
`ζ ^ i * (1 + X) - 1` is defined on every integral power series. Its constant term
is topologically nilpotent but need not be zero, so this is topological evaluation,
not formal substitution. The resulting homomorphism is continuous for the
coefficientwise topologies and is given by a convergent sum of translated monomials.
These translations are the summands in integral root-of-unity averaging.
`TauCeti.IwasawaAveraging.rootTranslation` specializes `PowerSeries.cyclotomicTranslate`
to the canonical inclusion of the p-adic integers.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  §3.5.3–5, equations (3-5), (3-6), (3-9).
-/

public section

open scoped Topology NNReal PowerSeries.WithPiTopology
open PowerSeries
open PadicComplex (continuous_integralCoefficientMap)

namespace TauCeti.IwasawaAveraging

variable (p : ℕ) [Fact p.Prime]

/-- Integral translation `F(X) ↦ F(ζ ^ i * (1 + X) - 1)`, by topological evaluation. -/
noncomputable def rootTranslation (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ) :
    PowerSeries ℤ_[p] →+* PowerSeries 𝓞_ℂ_[p] :=
  cyclotomicTranslate (continuous_integralCoefficientMap p)
    (PadicComplex.isTopologicallyNilpotent_sub_one p ζ hζ) i

/-- Integral root translation is cyclotomic translation along the coefficient inclusion. -/
@[simp]
theorem rootTranslation_def (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ) :
    rootTranslation p ζ hζ i = cyclotomicTranslate (continuous_integralCoefficientMap p)
      (PadicComplex.isTopologicallyNilpotent_sub_one p ζ hζ) i :=
  (rfl)

/-- On polynomials, extending a root translation to `ℂ_p` gives evaluation at the same
translated variable with the canonical p-adic coefficient inclusion. -/
-- Apply this before `cyclotomicTranslate_coe` normalizes the inner translation.
@[simp↓]
theorem map_rootTranslation_coe (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (P : Polynomial ℤ_[p]) :
    PowerSeries.map (𝓞_ℂ_[p]).subtype (rootTranslation p ζ hζ i P) =
      P.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
        (C ((ζ : ℂ_[p]) ^ i) * (1 + X) - 1) := by
  rw [rootTranslation_def, cyclotomicTranslate_coe, Polynomial.hom_eval₂]
  simp only [map_sub, map_mul, map_add, map_one, map_X, map_C]
  congr 1
  ext a
  simp

/-- A polynomial with unit constant term stays a unit after an integral root translation
and extension of coefficients to `ℂ_p`. In particular the translated denominator is nonzero. -/
theorem isUnit_eval₂_rootTranslation (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (Q : Polynomial ℤ_[p]) (hQ : IsUnit (Q.coeff 0)) :
    IsUnit (Q.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
      (C ((ζ : ℂ_[p]) ^ i) * (1 + X) - 1)) := by
  have hunit : IsUnit (Q : PowerSeries ℤ_[p]) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simpa using hQ)
  simpa only [map_rootTranslation_coe] using
    (hunit.map (rootTranslation p ζ hζ i)).map (PowerSeries.map (𝓞_ℂ_[p]).subtype)

/-! Sanity checks: the zeroth translation fixes `X`; the dyadic first translation retains its
nonzero constant term and its root-of-unity scalar. -/

example (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) :
    rootTranslation p ζ hζ 0 X = X := by simp

example : rootTranslation 2 (-1) (by norm_num) 1 X =
    (-2 - X : PowerSeries 𝓞_ℂ_[2]) := by
  simp only [rootTranslation_def, cyclotomicTranslate_X, pow_one, map_neg, map_one]
  ring

example : rootTranslation 2 (-1) (by norm_num) 1 ((1 + X) ^ 3) =
    (-(1 + X) ^ 3 : PowerSeries 𝓞_ℂ_[2]) := by
  simp only [rootTranslation_def, cyclotomicTranslate_one_add_X_pow, pow_one, map_neg, map_one]
  ring

end TauCeti.IwasawaAveraging

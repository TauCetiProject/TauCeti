/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.LinearTopology
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.PowerSeries.Evaluation
public import TauCeti.RingTheory.PowerSeries.FrobeniusBasis
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.PiTopology

/-!
# Integral root translation of power series

For a `p`-th root of unity `ζ` in the integers of `ℂ_p`, substitution at
`ζ ^ i * (1 + X) - 1` is defined on every integral power series. Its constant term
is topologically nilpotent but need not be zero, so this is topological evaluation,
not formal substitution. The resulting homomorphism is continuous for the
coefficientwise topologies and is given by a convergent sum of translated monomials.
These translations are the summands in integral root-of-unity averaging.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  §3.5.3–5, equations (3-5), (3-6), (3-9).
-/

public section

open scoped Topology NNReal PowerSeries.WithPiTopology
open PowerSeries
open PadicComplex (integralCoefficientMap continuous_integralCoefficientMap)

namespace TauCeti.IwasawaAveraging

variable (p : ℕ) [Fact p.Prime]

/-- The argument of a root translation is admissible for topological power-series evaluation. -/
theorem hasEval_rootTranslation (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ) :
    HasEval (C (ζ ^ i) * (1 + X) - 1 : PowerSeries 𝓞_ℂ_[p]) :=
  PowerSeries.hasEval_C_pow_mul_one_add_X_sub_one
    (PadicComplex.isTopologicallyNilpotent_sub_one p ζ hζ) i

/-- Integral translation `F(X) ↦ F(ζ ^ i * (1 + X) - 1)`, by topological evaluation. -/
noncomputable def rootTranslation (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ) :
    PowerSeries ℤ_[p] →+* PowerSeries 𝓞_ℂ_[p] :=
  (eval₂Hom PowerSeries.WithPiTopology.continuous_C (hasEval_rootTranslation p ζ hζ i)).comp
    (PowerSeries.map (integralCoefficientMap p))

/-- An integral root translation is topological evaluation after extending coefficients to
`𝓞_ℂ_[p]`. -/
theorem rootTranslation_eq_eval₂_map (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (F : PowerSeries ℤ_[p]) :
    rootTranslation p ζ hζ i F =
      eval₂ C (C (ζ ^ i) * (1 + X) - 1) (PowerSeries.map (integralCoefficientMap p) F) :=
  congrFun (coe_eval₂Hom PowerSeries.WithPiTopology.continuous_C
    (hasEval_rootTranslation p ζ hζ i)) _

/-- The root translation is topological evaluation at the translated variable. -/
theorem rootTranslation_apply (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (F : PowerSeries ℤ_[p]) :
    rootTranslation p ζ hζ i F =
      eval₂ (C.comp (integralCoefficientMap p)) (C (ζ ^ i) * (1 + X) - 1) F := by
  rw [rootTranslation_eq_eval₂_map, PowerSeries.eval₂_map PowerSeries.WithPiTopology.continuous_C
    (PowerSeries.WithPiTopology.continuous_C.comp (continuous_integralCoefficientMap p))
    (hasEval_rootTranslation p ζ hζ i)]

/-- Integral root translation is continuous in the coefficientwise p-adic topologies. -/
theorem continuous_rootTranslation (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ) :
    Continuous (rootTranslation p ζ hζ i) := by
  simp_rw [funext (rootTranslation_eq_eval₂_map p ζ hζ i)]
  exact (continuous_eval₂ PowerSeries.WithPiTopology.continuous_C
    (hasEval_rootTranslation p ζ hζ i)).comp
    (PowerSeries.WithPiTopology.continuous_map (continuous_integralCoefficientMap p))

/-- On polynomials, root translation is polynomial evaluation at `ζ ^ i * (1 + X) - 1`. -/
@[simp]
theorem rootTranslation_coe (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (P : Polynomial ℤ_[p]) :
    rootTranslation p ζ hζ i P =
      P.eval₂ (C.comp (integralCoefficientMap p)) (C (ζ ^ i) * (1 + X) - 1) := by
  rw [rootTranslation_apply, eval₂_coe]

/-- On polynomials, extending a root translation to `ℂ_p` gives evaluation at the same
translated variable with the canonical p-adic coefficient inclusion. -/
-- Apply this before `rootTranslation_coe` normalizes the inner translation.
@[simp↓]
theorem map_rootTranslation_coe (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (P : Polynomial ℤ_[p]) :
    PowerSeries.map (𝓞_ℂ_[p]).subtype (rootTranslation p ζ hζ i P) =
      P.eval₂ (C.comp ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom))
        (C ((ζ : ℂ_[p]) ^ i) * (1 + X) - 1) := by
  rw [rootTranslation_coe, Polynomial.hom_eval₂]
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

/-- Root translation sends `X` to the translated variable `ζ ^ i * (1 + X) - 1`. -/
@[simp]
theorem rootTranslation_X (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ) :
    rootTranslation p ζ hζ i X = C (ζ ^ i) * (1 + X) - 1 := by
  rw [rootTranslation_apply, eval₂_X]

/-- Root translation sends constants through the integral coefficient inclusion. -/
@[simp]
theorem rootTranslation_C (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ) (a : ℤ_[p]) :
    rootTranslation p ζ hζ i (C a) = C (integralCoefficientMap p a) := by
  rw [rootTranslation_apply, eval₂_C, RingHom.comp_apply]

/-- Root translation sends `(1 + X) ^ n` to `(ζ ^ i * (1 + X)) ^ n`. -/
@[simp]
theorem rootTranslation_one_add_X_pow (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i n : ℕ) :
    rootTranslation p ζ hζ i ((1 + X) ^ n) = (C (ζ ^ i) * (1 + X)) ^ n := by
  rw [map_pow, map_add, map_one, rootTranslation_X]
  simp

/-- The translated monomial series converges to the integral root translation. -/
theorem hasSum_rootTranslation (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) (i : ℕ)
    (F : PowerSeries ℤ_[p]) :
    HasSum (fun n ↦ C (integralCoefficientMap p (F.coeff n)) *
      (C (ζ ^ i) * (1 + X) - 1) ^ n) (rootTranslation p ζ hζ i F) := by
  rw [rootTranslation_apply]
  exact hasSum_eval₂ (φ := C.comp (integralCoefficientMap p))
    (PowerSeries.WithPiTopology.continuous_C.comp
      (continuous_integralCoefficientMap p)) (hasEval_rootTranslation p ζ hζ i) F

/-- The zeroth translation is just the coefficient inclusion, on arbitrary integral series. -/
@[simp]
theorem rootTranslation_zero_apply (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1)
    (F : PowerSeries ℤ_[p]) :
    rootTranslation p ζ hζ 0 F = PowerSeries.map (integralCoefficientMap p) F := by
  rw [rootTranslation_eq_eval₂_map]
  simp [PowerSeries.eval₂_C_X]

/-- Every `p`-th root translation fixes series in the image of `Φ`, up to `ℤ_[p] → 𝓞_ℂ_[p]`. -/
@[simp]
theorem rootTranslation_frobeniusSubst (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1)
    (i : ℕ) (g : ℤ_[p]⟦X⟧) :
    rootTranslation p ζ hζ i (frobeniusSubst ℤ_[p] p g) =
      PowerSeries.map (integralCoefficientMap p) (frobeniusSubst ℤ_[p] p g) := by
  rw [rootTranslation_eq_eval₂_map, map_frobeniusSubst,
    PowerSeries.eval₂_frobeniusSubst hζ (PadicComplex.isTopologicallyNilpotent_sub_one p ζ hζ) i,
    ← map_frobeniusSubst]

/-! Sanity checks: the zeroth translation fixes `X`; the dyadic first translation retains its
nonzero constant term and its root-of-unity scalar. -/

example (ζ : 𝓞_ℂ_[p]) (hζ : ζ ^ p = 1) :
    rootTranslation p ζ hζ 0 X = X := by simp

example : rootTranslation 2 (-1) (by norm_num) 1 X =
    (-2 - X : PowerSeries 𝓞_ℂ_[2]) := by
  simp only [rootTranslation_X, pow_one, map_neg, map_one]
  ring

example : rootTranslation 2 (-1) (by norm_num) 1 ((1 + X) ^ 3) =
    (-(1 + X) ^ 3 : PowerSeries 𝓞_ℂ_[2]) := by
  simp only [rootTranslation_one_add_X_pow, pow_one, map_neg, map_one]
  ring

end TauCeti.IwasawaAveraging

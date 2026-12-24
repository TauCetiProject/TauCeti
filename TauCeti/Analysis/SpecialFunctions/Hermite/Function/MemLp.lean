/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Real
public import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments

/-!
# Integrability, `L²` membership, and normalization of the Hermite functions

This file continues the object API for the Hermite functions `ψₙ(x) = Hₙ(x√2) exp(-x²/2) / √(n!√π)`
(`TauCeti.hermiteFunction`), adding its regularity facts:

* `TauCeti.integrable_hermiteFunction` — every `ψₙ` is integrable against Lebesgue measure;
* `TauCeti.memLp_two_hermiteFunction` — every `ψₙ` is in `L²(volume)`, the membership the
  `hermiteFunctionLp`/`hermiteHilbertBasis` layer needs to package `ψₙ` as an `Lp` element;
* `TauCeti.integrable_hermiteFunction_add_mul` — every product `z ↦ ψₐ(x + z) ψ_b(y + z)` of
  translated Hermite functions is integrable;
* `TauCeti.integral_hermiteFunction_zero_mul_self` — the zeroth Hermite function has square
  integral one.

The `L¹` membership uses the reusable engine
`TauCeti.integrable_eval_mul_gaussianEnvelope`: a real polynomial evaluated pointwise, times a
Gaussian envelope `exp(-(x - μ)²/(2v))` of any center `μ` and positive variance `v`, is
Lebesgue-integrable. It is obtained by transporting the polynomial's integrability against the
Gaussian *measure* `gaussianReal μ v` (all of whose moments are finite,
`TauCeti.integrable_pow_gaussianReal`, so `TauCeti.integrable_eval_of_forall_integrable_pow`
applies) across the change of variables `gaussianReal μ v = volume.withDensity (gaussianPDF μ v)`
with `integrable_withDensity_iff`. Applied to the polynomial `Hₙ(·√2)` with `v = 1` this gives the
`L¹` membership. The `L²` membership instead applies
`Polynomial.integrable_eval_mul_exp_neg_mul_sq` with `b = 1` to the square of that polynomial,
since `ψₙ²` is `Hₙ(x√2)² exp(-x²)` up to a constant. The zeroth-mode normalization additionally
uses Mathlib's Gaussian density normalization `integral_gaussianPDFReal_eq_one`.

Mathlib's Gaussian density API (`gaussianReal_of_var_ne_zero`, `measurable_gaussianPDF`,
`gaussianPDFReal_def`), `integrable_withDensity_iff`, `memLp_two_iff_integrable_sq`, and the
`Polynomial` evaluation API are consumed, not re-derived.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory Polynomial

open scoped NNReal ENNReal

/-! ## `L¹` and `L²` membership of the Hermite functions -/

/-- The dilated Hermite polynomial `Hₙ(√2 · X)`, the polynomial whose Gaussian envelope is the
Hermite function `ψₙ`.

It is defined at this layer rather than at the basis layer because every `MemLp` result below is
already about it: `ψₙ` *is* this polynomial times `exp(-x²/2)`, up to normalization. -/
noncomputable def hermiteDilated (n : ℕ) : Polynomial ℝ :=
  (hermiteℝ n).comp (Polynomial.C (Real.sqrt 2) * X)

/-- The defining equation of `TauCeti.hermiteDilated`, exported so that consumers in other modules
can rewrite with it. -/
theorem hermiteDilated_def (n : ℕ) :
    hermiteDilated n
      = (hermiteℝ n).comp (Polynomial.C (Real.sqrt 2) * Polynomial.X) := by
  rw [hermiteDilated]

/-- Evaluating the dilated Hermite polynomial is `aeval (·√2)`. -/
theorem eval_hermiteDilated (n : ℕ) (x : ℝ) :
    (hermiteDilated n).eval x = aeval (x * Real.sqrt 2) (hermite n) := by
  rw [hermiteDilated_def, eval_comp, eval_mul, eval_X, eval_C, eval_hermiteℝ, mul_comm]

/-- **Integrability (`L¹`).** Each Hermite function is integrable against Lebesgue measure: it is a
polynomial in `x` times the Gaussian envelope `exp(-x²/2)`, the `v = 1` case of
`integrable_eval_mul_gaussianEnvelope`. -/
theorem integrable_hermiteFunction (n : ℕ) : Integrable (hermiteFunction n) volume := by
  have h := integrable_eval_mul_gaussianEnvelope 0
    (hermiteDilated n) (w := 1)
    one_ne_zero
  have exponent_one :
      ∀ x : ℝ, (-(x ^ 2 / 2) : ℝ) = -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) := by
    intro x
    push_cast
    ring
  have hfun : hermiteFunction n = fun x =>
      (hermiteDilated n).eval x
        * Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)))
        / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
    funext x
    rw [hermiteFunction_def, ← eval_hermiteDilated, exponent_one x]
  rw [hfun]
  exact h.div_const _

/-- **`L²` membership.** Each Hermite function lies in `L²(volume)`. Its square is
`(Hₙ(x√2))² exp(-x²)` up to the constant `(n!√π)`, integrable by
`Polynomial.integrable_eval_mul_exp_neg_mul_sq`,
and `L²` membership is integrability of the square (`memLp_two_iff_integrable_sq`). This is the
membership `hermiteFunctionLp` needs to realize `ψₙ` as an element of `Lp ℝ 2 volume`. -/
theorem memLp_two_hermiteFunction (n : ℕ) : MemLp (hermiteFunction n) 2 volume := by
  rw [memLp_two_iff_integrable_sq (continuous_hermiteFunction n).aestronglyMeasurable]
  have hfun : (fun x => hermiteFunction n x ^ 2) = fun x =>
      ((hermiteDilated n) ^ 2).eval x
        * Real.exp (-x ^ 2)
        / Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) ^ 2 := by
    funext x
    have henv : Real.exp (-(x ^ 2 / 2)) ^ 2 = Real.exp (-x ^ 2) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    rw [hermiteFunction_def, div_pow, mul_pow, henv, eval_pow, eval_hermiteDilated]
  rw [hfun]
  have hint : Integrable fun x : ℝ => (hermiteDilated n ^ 2).eval x * Real.exp (-x ^ 2) := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, neg_one_mul] using
      Polynomial.integrable_eval_mul_exp_neg_mul_sq (𝕜 := ℝ) (hermiteDilated n ^ 2) one_pos
  exact hint.div_const _

/-- **Integrability of translated products.** For all indices `a, b` and shifts `x, y`, the product
`z ↦ ψₐ(x + z) ψ_b(y + z)` is integrable: translation preserves `L²` membership, and a product of
two `L²` functions is integrable (Hölder). -/
theorem integrable_hermiteFunction_add_mul (a b : ℕ) (x y : ℝ) :
    Integrable fun z => hermiteFunction a (x + z) * hermiteFunction b (y + z) :=
  ((memLp_two_hermiteFunction a).comp_measurePreserving
    (measurePreserving_add_left volume x)).integrable_mul
    ((memLp_two_hermiteFunction b).comp_measurePreserving (measurePreserving_add_left volume y))

/-! ## Zeroth-mode normalization -/

private lemma integral_hermiteFunction_zero_mul_self_expanded :
    ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi) *
      (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (Real.sqrt Real.pi)) = 1 := by
  -- The integrand is the normalized Gaussian density `gaussianPDFReal 0 (1/2)`, so this is the
  -- `μ = 0`, `v = 1/2` case of Mathlib's `integral_gaussianPDFReal_eq_one`.
  rw [← integral_gaussianPDFReal_eq_one 0 (v := (1 / 2 : ℝ≥0)) (by norm_num)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hden : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) =
      Real.sqrt Real.pi := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have hexp : Real.exp (-(x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hv : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by push_cast; ring
  have hpi : (2 : ℝ) * Real.pi * (1 / 2) = Real.pi := by ring
  have htwo : (2 : ℝ) * (1 / 2) = 1 := by ring
  simp only [gaussianPDFReal]
  rw [div_mul_div_comm, hexp, hden, hv, sub_zero, hpi, htwo, div_one, div_eq_inv_mul]

/-- The zeroth Hermite function has square integral one. This is the `n = 0` case of the
orthonormality of the Hermite functions. -/
lemma integral_hermiteFunction_zero_mul_self :
    ∫ x : ℝ, hermiteFunction 0 x * hermiteFunction 0 x = 1 := by
  simpa only [hermiteFunction_zero] using integral_hermiteFunction_zero_mul_self_expanded

end TauCeti

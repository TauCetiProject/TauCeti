/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.Classes
public import TauCeti.Probability.Distributions.Gaussian.Stein.Wasserstein

/-!
# Normal approximation through a Stein kernel

Let `X` be a real random variable and `T` an integrable one with

`E[X f(X)] = E[f′(X) T]`

for the functions `f` of a Stein class. Such a `T`, or its conditional expectation given `X`, is
called a *Stein kernel* of `X`. The constant `v` is a Stein kernel of the normal law `N(0, v)`, and
the distance from the law of `X` to `N(0, v)` is controlled by the mean distance from `T` to `v`:

* `tvDist (X, N(0, v)) ≤ (4 / v) E|v - T|` for every `v > 0`;
* `kolmogorovDist (X, N(0, v)) ≤ (1 / v) E|v - T|` for every `v > 0`;
* `W₁ (X, N(0, 1)) ≤ √(2/π) E|1 - T|`.

No relation between `v` and the variance of `X` is assumed.

## Main results

* `TauCeti.Probability.abs_integral_stein_map_le_of_integral_mul_comp_eq`: the Stein operator
  `v f′(x) - x f(x)` integrated against the law of `X` is at most `B E|v - T|` if `|f′(X)| ≤ B`.
* `TauCeti.Probability.tvDist_map_le_of_integral_mul_comp_eq`: the total variation bound.
* `TauCeti.Probability.kolmogorovDist_map_le_of_integral_mul_comp_eq`: the Kolmogorov bound.
* `TauCeti.Probability.wassersteinEDist_map_le_of_integral_mul_comp_eq`: the Wasserstein bound.

## References

* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 5.1.3, p. 91.
* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, Theorem 8.2.1, p. 136, and (8.16), p. 138.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X T : Ω → ℝ}

/-- **The Stein operator through a Stein kernel.** If `T` is integrable, `|f′(X)| ≤ B` almost
surely and `E[X f(X)] = E[f′(X) T]`, then `|∫ (v f′(x) - x f(x)) dμ(x)| ≤ B E|v - T|` for the law
`μ` of `X` and every real `v`. -/
theorem abs_integral_stein_map_le_of_integral_mul_comp_eq [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hT : Integrable T P) {f : ℝ → ℝ} {B : ℝ}
    (hB : ∀ᵐ ω ∂P, |deriv f (X ω)| ≤ B)
    (h : ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) * T ω ∂P) (v : ℝ) :
    |∫ x, (v * deriv f x - x * f x) ∂P.map X| ≤ B * ∫ ω, |v - T ω| ∂P := by
  have hnn : 0 ≤ B * ∫ ω, |v - T ω| ∂P := by
    rw [← integral_const_mul]
    exact integral_nonneg_of_ae (hB.mono fun ω hω ↦
      mul_nonneg ((abs_nonneg _).trans hω) (abs_nonneg _))
  -- If the Stein operator is not integrable, the left side is `0`.
  by_cases hi : Integrable (fun x ↦ v * deriv f x - x * f x) (P.map X)
  swap
  · simpa [integral_undef hi] using hnn
  have hm : AEStronglyMeasurable (fun ω ↦ deriv f (X ω)) P :=
    ((measurable_deriv f).comp_aemeasurable hX).aestronglyMeasurable
  have hv : Integrable (fun ω ↦ v * deriv f (X ω)) P :=
    (Integrable.of_bound hm B hB).const_mul v
  have hXf : Integrable (fun ω ↦ X ω * f (X ω)) P :=
    (hv.sub (hi.comp_aemeasurable hX)).congr
      (.of_forall fun ω ↦ by simp only [Pi.sub_apply, Function.comp_apply, sub_sub_cancel])
  have hfT : Integrable (fun ω ↦ deriv f (X ω) * T ω) P := hT.bdd_mul hm hB
  -- Otherwise the integral of the Stein operator is `E[f′(X) (v - T)]`.
  have heq : ∫ x, (v * deriv f x - x * f x) ∂P.map X = ∫ ω, deriv f (X ω) * (v - T ω) ∂P := by
    rw [integral_map hX hi.aestronglyMeasurable, integral_sub hv hXf, h, ← integral_sub hv hfT]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  rw [heq, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((integrable_const v).sub hT).abs.const_mul B)
    (hB.mono fun ω hω ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)

variable [IsProbabilityMeasure P]

/-- **Total variation to a normal law through a Stein kernel.** If `T` is integrable and
`E[X f(X)] = E[f′(X) T]` for every `f` in the total variation Stein class of variance `v > 0`, then
the total variation distance from the law of `X` to `N(0, v)` is at most `(4 / v) E|v - T|`. -/
theorem tvDist_map_le_of_integral_mul_comp_eq (hX : AEMeasurable X P) (hT : Integrable T P)
    {v : ℝ≥0} (hv : v ≠ 0)
    (h : ∀ f ∈ tvSteinClass v, ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) * T ω ∂P) :
    tvDist (P.map X) (gaussianReal 0 v) ≤ 4 / v * ∫ ω, |(v : ℝ) - T ω| ∂P := by
  have hsup : ⨆ f ∈ tvSteinClass v,
      ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂P.map X| ≤
        ENNReal.ofReal (2 / v * ∫ ω, |(v : ℝ) - T ω| ∂P) :=
    iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal
      (abs_integral_stein_map_le_of_integral_mul_comp_eq hX hT
        (.of_forall fun ω ↦ (mem_tvSteinClass.1 hf).2.2 (X ω)) (h f hf) v)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((tvDist_le_iSup_tvSteinClass _ hv).trans
    ((mul_le_mul_right hsup 2).trans_eq ?_))
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

/-- **Kolmogorov distance to a normal law through a Stein kernel.** If `T` is integrable and
`E[X f(X)] = E[f′(X) T]` for every `f` in the Kolmogorov Stein class of variance `v > 0`, then the
Kolmogorov distance from the law of `X` to `N(0, v)` is at most `(1 / v) E|v - T|`. -/
theorem kolmogorovDist_map_le_of_integral_mul_comp_eq (hX : AEMeasurable X P)
    (hT : Integrable T P) {v : ℝ≥0} (hv : v ≠ 0)
    (h : ∀ f ∈ kolSteinClass v, ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) * T ω ∂P) :
    kolmogorovDist (P.map X) (gaussianReal 0 v) ≤ 1 / v * ∫ ω, |(v : ℝ) - T ω| ∂P := by
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((kolmogorovDist_le_iSup_kolSteinClass _ hv).trans (iSup₂_le fun f hf ↦ ?_))
  exact ENNReal.ofReal_le_ofReal (abs_integral_stein_map_le_of_integral_mul_comp_eq hX hT
    (.of_forall fun ω ↦ (mem_kolSteinClass.1 hf).2.2 (X ω)) (h f hf) v)

/-- **Wasserstein distance to the standard normal law through a Stein kernel.** If `T` is
integrable and `E[X f(X)] = E[f′(X) T]` for every `f` in the Stein class, then the `1`-Wasserstein
distance from the law of `X` to `N(0, 1)` is at most `√(2/π) E|1 - T|`. -/
theorem wassersteinEDist_map_le_of_integral_mul_comp_eq (hX : AEMeasurable X P)
    (hT : Integrable T P)
    (h : ∀ f ∈ steinClass, ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) * T ω ∂P) :
    wassersteinEDist 1 (P.map X) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / π) * ∫ ω, |1 - T ω| ∂P) := by
  refine (wassersteinEDist_le_iSup_steinClass _).trans (iSup₂_le fun f hf ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [one_mul] using abs_integral_stein_map_le_of_integral_mul_comp_eq hX hT
    (.of_forall fun ω ↦ (mem_steinClass.1 hf).2.2.1 (X ω)) (h f hf) 1

end TauCeti.Probability

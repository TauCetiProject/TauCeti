/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.Classes
public import TauCeti.Probability.Distributions.Gaussian.Stein.Wasserstein

/-!
# Normal approximation through a random variance

Let `X` be an almost everywhere measurable and `T` an integrable random variable on a probability
space such that

`E[X f(X)] = E[f′(X) T]`

for every bounded `C¹` function `f` with bounded derivative. Taking `f = 1` shows that this forces
`E X = 0`. For `X` centred normal of variance `v` the constant `T = v` works: this is Stein's
identity. In general `T` plays the role of a *random variance* of `X`, and the law of `X` is close
to `N(0, v)` when `T` is close to `v` in `L¹`. Indeed, the Stein operator of `N(0, v)` integrated
against the law of `X` is `E[v f′(X) - X f(X)] = E[f′(X) (v - T)]`, at most `B E|v - T|` when
`|f′| ≤ B`, and the Stein classes of the total variation, Kolmogorov and Wasserstein distances
bound `f′` by `2 / v`, `1 / v` and `√(2/π)`. This gives

* `tvDist (X, N(0, v)) ≤ (4 / v) E|v - T|` for every `v > 0`;
* `|P(X ≤ z) - P(N(0, v) ≤ z)| ≤ (1 / v) E|v - T|` at every `z`, for every `v > 0`;
* `W₁ (X, N(0, 1)) ≤ √(2/π) E|1 - T|`.

The total variation distance `tvDist` takes values in `[0, 2]` and is twice the one of the
references, which explains the constant `4 / v` rather than `2 / v`. No relation between `v` and
the variance of `X` is assumed, and the law of `X` needs no density. This is the form in which
Stein's method is combined with the Malliavin calculus, where `T = ⟪DX, u⟫` for a divergence
`X = δ(u)`, or `T = ⟪DX, -DL⁻¹X⟫` for a centred `X`. For `X = g(Z)` with `Z` a standard Gaussian
vector, `T` is the Stein factor of `g`.

## Main results

* `TauCeti.Probability.abs_integral_stein_map_le_of_integral_mul_comp_eq`: the Stein operator
  against the law of `X` is at most `B E|v - T|` for a `C¹` test function `f` with `|f′| ≤ B` that
  satisfies the identity.
* `TauCeti.Probability.tvDist_map_le_of_integral_mul_comp_eq`: the total variation bound.
* `TauCeti.Probability.abs_cdf_map_sub_le_of_integral_mul_comp_eq`: the Kolmogorov bound, at a
  point.
* `TauCeti.Probability.wassersteinEDist_map_le_of_integral_mul_comp_eq`: the Wasserstein bound.

## References

* D. Nualart and E. Nualart, *Introduction to Malliavin Calculus*, Cambridge University Press,
  2018, Theorem 8.2.1, p. 136, and (8.16), p. 138.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 5.1.3, p. 91.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X T : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- **The Stein operator through a random variance.** On a finite measure space, let `T` be
integrable, `X` almost everywhere measurable and `f` a `C¹` function with `|f′| ≤ B` such that
`E[X f(X)] = E[f′(X) T]`. Then for any `v`, `|E[v f′(X) - X f(X)]| ≤ B E|v - T|`. When `X f(X)` is
not integrable, neither is the Stein operator, and the left side is `0`. -/
theorem abs_integral_stein_map_le_of_integral_mul_comp_eq [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hT : Integrable T P) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (h : ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) * T ω ∂P) (v : ℝ) {B : ℝ}
    (hB : ∀ x, |deriv f x| ≤ B) :
    |∫ x, (v * deriv f x - x * f x) ∂P.map X| ≤ B * ∫ ω, |v - T ω| ∂P := by
  have hf'c : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfc := hf.continuous
  have hd : AEStronglyMeasurable (fun ω ↦ deriv f (X ω)) P :=
    hf'c.comp_aestronglyMeasurable hX.aestronglyMeasurable
  have hB' : ∀ᵐ ω ∂P, ‖deriv f (X ω)‖ ≤ B := .of_forall fun ω ↦ hB (X ω)
  -- integrability of the two remaining terms
  have hvf : Integrable (fun ω ↦ v * deriv f (X ω)) P :=
    ((integrable_const v).bdd_mul hd hB').congr (.of_forall fun _ ↦ mul_comm _ _)
  have hfT : Integrable (fun ω ↦ deriv f (X ω) * T ω) P := hT.bdd_mul hd hB'
  have hS : AEStronglyMeasurable (fun y ↦ v * deriv f y - y * f y) (P.map X) :=
    (by fun_prop : Continuous fun y ↦ v * deriv f y - y * f y).aestronglyMeasurable
  by_cases hXf : Integrable (fun ω ↦ X ω * f (X ω)) P
  swap
  · -- the Stein operator is not integrable either, so the left side is `0`
    rw [integral_undef fun hi ↦ hXf ((hvf.sub ((integrable_map_measure hS hX).1 hi)).congr
      (.of_forall fun ω ↦ by simp)), abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hB 0)) (integral_nonneg fun _ ↦ abs_nonneg _)
  -- the identity turns the Stein operator into `E[f′(X) (v - T)]`
  have heq : ∫ ω, (v * deriv f (X ω) - X ω * f (X ω)) ∂P =
      ∫ ω, deriv f (X ω) * (v - T ω) ∂P := by
    rw [integral_sub hvf hXf, h, ← integral_sub hvf hfT]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  rw [integral_map hX hS, heq, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((integrable_const v).sub hT).abs.const_mul B)
    (hB'.mono fun ω hω ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs (v - _)]
  exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)

/-- The Stein operator bound for a bounded test function, when the identity holds for every
bounded `C¹` function with bounded derivative. -/
private theorem abs_integral_stein_map_le_of_forall (hX : AEMeasurable X P) (hT : Integrable T P)
    (hXT : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |deriv f x| ≤ C) →
      ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) * T ω ∂P)
    (v : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {A : ℝ} (hA : ∀ x, |f x| ≤ A) {B : ℝ}
    (hB : ∀ x, |deriv f x| ≤ B) :
    |∫ x, (v * deriv f x - x * f x) ∂P.map X| ≤ B * ∫ ω, |v - T ω| ∂P :=
  abs_integral_stein_map_le_of_integral_mul_comp_eq hX hT hf (hXT f hf ⟨A, hA⟩ ⟨B, hB⟩) v hB

/-- **Total variation to a normal law through a random variance.** Let `X` be almost everywhere
measurable and `T` integrable, with `E[X f(X)] = E[f′(X) T]` for every bounded `C¹` function `f`
with bounded derivative. Then for every `v > 0`, the total variation distance from the law of `X`
to `N(0, v)` is at most `(4 / v) E|v - T|`. -/
theorem tvDist_map_le_of_integral_mul_comp_eq (hX : AEMeasurable X P) (hT : Integrable T P)
    (hXT : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |deriv f x| ≤ C) →
      ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) * T ω ∂P)
    {v : ℝ≥0} (hv : v ≠ 0) :
    tvDist (P.map X) (gaussianReal 0 v) ≤ 4 / v * ∫ ω, |(v : ℝ) - T ω| ∂P := by
  have hsup : ⨆ f ∈ tvSteinClass v,
      ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂P.map X| ≤
        ENNReal.ofReal (2 / v * ∫ ω, |(v : ℝ) - T ω| ∂P) :=
    iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal
      (abs_integral_stein_map_le_of_forall hX hT hXT v (mem_tvSteinClass.1 hf).1
        (mem_tvSteinClass.1 hf).2.1 (mem_tvSteinClass.1 hf).2.2)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((tvDist_le_iSup_tvSteinClass _ hv).trans
    ((mul_le_mul_right hsup 2).trans_eq ?_))
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  ring_nf

/-- **The Kolmogorov bound through a random variance.** Let `X` be almost everywhere measurable
and `T` integrable, with `E[X f(X)] = E[f′(X) T]` for every bounded `C¹` function `f` with bounded
derivative. Then for every `v > 0` and every `z`, the cumulative distribution functions of the law
of `X` and of `N(0, v)` differ at `z` by at most `(1 / v) E|v - T|`. -/
theorem abs_cdf_map_sub_le_of_integral_mul_comp_eq (hX : AEMeasurable X P) (hT : Integrable T P)
    (hXT : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |deriv f x| ≤ C) →
      ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) * T ω ∂P)
    {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    |cdf (P.map X) z - cdf (gaussianReal 0 v) z| ≤ 1 / v * ∫ ω, |(v : ℝ) - T ω| ∂P := by
  have hsup : ⨆ f ∈ kolSteinClass v,
      ENNReal.ofReal |∫ x, ((v : ℝ) * deriv f x - x * f x) ∂P.map X| ≤
        ENNReal.ofReal (1 / v * ∫ ω, |(v : ℝ) - T ω| ∂P) :=
    iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal
      (abs_integral_stein_map_le_of_forall hX hT hXT v (mem_kolSteinClass.1 hf).1
        (mem_kolSteinClass.1 hf).2.1 (mem_kolSteinClass.1 hf).2.2)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((abs_cdf_sub_le_iSup_kolSteinClass _ hv z).trans hsup)

/-- **The Wasserstein distance to the standard normal law through a random variance.** Let `X`
be almost everywhere measurable and `T` integrable, with `E[X f(X)] = E[f′(X) T]` for every
bounded `C¹` function `f` with bounded derivative. Then the Wasserstein distance `W₁` from the law
of `X` to `N(0, 1)` is at most `√(2/π) E|1 - T|`. -/
theorem wassersteinEDist_map_le_of_integral_mul_comp_eq (hX : AEMeasurable X P)
    (hT : Integrable T P)
    (hXT : ∀ f : ℝ → ℝ, ContDiff ℝ 1 f → (∃ C, ∀ x, |f x| ≤ C) → (∃ C, ∀ x, |deriv f x| ≤ C) →
      ∫ ω, X ω * f (X ω) ∂P = ∫ ω, deriv f (X ω) * T ω ∂P) :
    wassersteinEDist 1 (P.map X) (gaussianReal 0 1) ≤
      ENNReal.ofReal (√(2 / π) * ∫ ω, |1 - T ω| ∂P) := by
  refine (wassersteinEDist_le_iSup_steinClass _).trans (iSup₂_le fun f hf ↦ ?_)
  obtain ⟨hfd, hf1, hf', hlip⟩ := mem_steinClass.1 hf
  -- a function in the Stein class has a Lipschitz, hence continuous, derivative
  have h := abs_integral_stein_map_le_of_forall hX hT hXT 1
    (contDiff_one_iff_deriv.2 ⟨hfd, hlip.continuous⟩) hf1 hf'
  simp only [one_mul] at h
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal h

end TauCeti.Probability

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.MeasureTheory.Integral.Bochner.VanishingIntegral

/-!
# The isolation estimate

Let `F : X → ℂ` be a bounded function on a space `X` on which a measure space `(G, μ)` acts on
the right by `act`, and let `K₀` be a function on `G`. Suppose that at every peak `y` of `F`
(`TauCeti.IsPeak`: `‖F y‖` exceeds half of `sup ‖F‖`) some kernel `K` of a class `P`, within
`δ w` of `K₀`, is orthogonal to the translate of `F`: `∫ conj (F (y h)) K(h) m'(h) dh = 0`.
If the weighted integral of `m'` is controlled by the squared norm of `m`,
`∫ ‖m'‖ w ≤ B ∫ ‖m‖²`, and `w e = 1`, then `‖K₀ e‖ ≤ (4 B + 1) δ`.

This abstracts the isolation estimate for theta kernels on the real points `G` of a unitary
group: `F` is holomorphic of weight `u` in the archimedean variable, `e = 1`, `m = m_u` and
`m' = m_{u'}` are the basic holomorphic functions, `P` is holomorphy of weight `u - u'`,
`w h = ‖h‖ ^ (6 n_*)`, and `B = b ^ n_*` comes from the integral bound for `m_{u'}`. The input
from holomorphy enters through three hypotheses:

* the peak `z` has a family `x θ` of rotated points, with `‖F z‖ ≤ ‖F (x θ)‖` (so each is a
  peak), phases `‖a θ‖ ≤ 1`, and mean `∫ conj (F (x θ h) a θ) dν(θ) = conj (m(h) F z)`
  over a probability space `(Θ, ν)`;
* the reproducing formula `∫ K m' conj m = (∫ ‖m‖²) K(e)` for kernels `K` of class `P`
  (this includes the normalization `m'(e) = 1`);
* the integrability of the integrands for the kernels of class `P` within `δ w` of `K₀`, jointly
  in `(θ, h)` for the averaged one. When `F` and the kernels are continuous, `K₀` is bounded and
  `1 ≤ w`, this follows from the integrability of `‖m'‖ w`.

The proof averages the orthogonality relations over `θ`: replacing the kernel at `x θ` by the
kernel at `z` costs at most `2 δ (2 ‖F z‖) B ∫ ‖m‖²`
(`TauCeti.norm_integral_le_of_norm_sub_le_of_integral_eq_zero`), as `‖F‖ ≤ 2 ‖F z‖` at a peak;
the mean over `θ` and the reproducing formula turn the averaged integral into
`(∫ ‖m‖²) K(e) conj (F z)`, and `F z ≠ 0`.

## Main results

* `TauCeti.ThetaLift.norm_apply_le_of_forall_isPeak`: the isolation estimate
  `‖K₀ e‖ ≤ (4 B + 1) δ`.

## References

* `https://github.com/lsernau/grh-lean` (`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0,
  Copyright 2026 Anthropic, PBC),
  `grh/src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean`:
  `New.Data.norm_apply_one_le_of_forall_isPeak` and
  `New.Data.integral_mul_norm_apply_one_mul_le`, with the holomorphic input made explicit.

Adapted from Tau Ceti PR #48150 by suii00.
-/

public section

open MeasureTheory
open scoped ComplexConjugate

namespace TauCeti.ThetaLift

/-- **The isolation estimate.** Suppose that at every peak `y` of `F` some kernel `K` of class
`P` with `‖K - K₀‖ ≤ δ w` satisfies `∫ conj (F (act y h)) K(h) m'(h) dh = 0`. If the peak `z`
has rotated points `x θ` whose phase-corrected translates average to `conj (m(h) F z)`, the
kernels of class `P` satisfy the reproducing formula `∫ K m' conj m = (∫ ‖m‖²) K(e)`, the
integrands are integrable for the kernels of class `P` within `δ w` of `K₀`,
`∫ ‖m'‖ w ≤ B ∫ ‖m‖²` and `w e = 1`, then `‖K₀ e‖ ≤ (4 B + 1) δ`. -/
theorem norm_apply_le_of_forall_isPeak {X G Θ : Type*} [MeasurableSpace G] [MeasurableSpace Θ]
    {μ : Measure G} {ν : Measure Θ} [SFinite μ] [IsProbabilityMeasure ν]
    {act : X → G → X} {F : X → ℂ} {z : X} {x : Θ → X} {a : Θ → ℂ} {P : (G → ℂ) → Prop}
    {K₀ m m' : G → ℂ} {w : G → ℝ} {e : G} {B δ : ℝ}
    (hz : IsPeak F z) (hx : ∀ θ, ‖F z‖ ≤ ‖F (x θ)‖) (ha : ∀ θ, ‖a θ‖ ≤ 1)
    (hmean : ∀ h, ∫ θ, conj (F (act (x θ) h) * a θ) ∂ν = conj (m h * F z))
    (hm : 0 < ∫ h, ‖m h‖ ^ 2 ∂μ)
    (hrepr : ∀ K, P K → Integrable (fun h ↦ K h * m' h * conj (m h)) μ →
      ∫ h, K h * m' h * conj (m h) ∂μ = (∫ h, ‖m h‖ ^ 2 ∂μ : ℝ) * K e)
    (hint : ∀ K, P K → (∀ h, ‖K h - K₀ h‖ ≤ δ * w h) → Integrable
      (Function.uncurry fun θ h ↦ conj (F (act (x θ) h) * a θ) * K h * m' h) (ν.prod μ))
    (hint' : ∀ K, P K → (∀ h, ‖K h - K₀ h‖ ≤ δ * w h) → ∀ θ,
      Integrable (fun h ↦ conj (F (act (x θ) h)) * K h * m' h) μ)
    (hmw : Integrable (fun h ↦ ‖m' h‖ * w h) μ)
    (hB : ∫ h, ‖m' h‖ * w h ∂μ ≤ B * ∫ h, ‖m h‖ ^ 2 ∂μ) (hwe : w e = 1)
    (horth : ∀ y, IsPeak F y → ∃ K, P K ∧ (∀ h, ‖K h - K₀ h‖ ≤ δ * w h) ∧
      ∫ h, conj (F (act y h)) * K h * m' h ∂μ = 0) :
    ‖K₀ e‖ ≤ (4 * B + 1) * δ := by
  set I := ∫ h, ‖m h‖ ^ 2 ∂μ
  obtain ⟨K, hKP, hK, -⟩ := horth z hz
  have hKe₀ : ‖K e - K₀ e‖ ≤ δ := by simpa [hwe] using hK e
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hKe₀
  choose K' hK'P hK' hK'orth using fun θ ↦ horth (x θ) (hz.of_norm_le (hx θ))
  let W (θ : Θ) (h : G) : ℂ := conj (F (act (x θ) h) * a θ)
  have hW (θ : Θ) (h : G) : ‖W θ h‖ ≤ 2 * ‖F z‖ := by
    simpa [W] using mul_le_mul (hz.norm_le (act (x θ) h)) (ha θ) (norm_nonneg _) (by positivity)
  have hWK' (θ : Θ) (h : G) : W θ h * K' θ h * m' h =
      conj (F (act (x θ) h)) * K' θ h * m' h * conj (a θ) := by
    simp only [W, map_mul]; ring
  -- Replacing the kernel `K' θ` at the peak `x θ` by `K` costs `2 δ (2 ‖F z‖) B I`.
  have hslice (θ : Θ) : ‖∫ h, W θ h * K h * m' h ∂μ‖ ≤ 2 * δ * (2 * ‖F z‖) * (B * I) := by
    refine (norm_integral_le_of_norm_sub_le_of_integral_eq_zero
      (f' := fun h ↦ W θ h * K' θ h * m' h) ?_ ?_ (hmw.const_mul (2 * δ * (2 * ‖F z‖)))
      (.of_forall fun h ↦ ?_)).trans ?_
    · simpa only [hWK'] using (hint' _ (hK'P θ) (hK' θ) θ).mul_const (conj (a θ))
    · simp only [hWK', integral_mul_const, hK'orth θ, zero_mul]
    · calc ‖W θ h * K h * m' h - W θ h * K' θ h * m' h‖ = ‖W θ h * (K h - K' θ h) * m' h‖ := by
            rw [mul_sub, sub_mul]
        _ ≤ ‖W θ h‖ * ‖K h - K' θ h‖ * ‖m' h‖ := norm_mul₃_le
        _ ≤ 2 * ‖F z‖ * (δ * w h + δ * w h) * ‖m' h‖ := by
            grw [hW θ h, norm_sub_le_norm_sub_add_norm_sub _ (K₀ h), norm_sub_rev (K₀ h), hK,
              hK' θ]
        _ = 2 * δ * (2 * ‖F z‖) * (‖m' h‖ * w h) := by ring
    · rw [integral_const_mul]; gcongr
  have havg : ‖∫ θ, ∫ h, W θ h * K h * m' h ∂μ ∂ν‖ ≤ 2 * δ * (2 * ‖F z‖) * (B * I) := by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall hslice)
  -- The mean over `θ` and the reproducing formula evaluate the averaged integral.
  have hinner (h : G) :
      ∫ θ, W θ h * K h * m' h ∂ν = K h * m' h * conj (m h) * conj (F z) := by
    calc ∫ θ, W θ h * K h * m' h ∂ν = ∫ θ, K h * m' h * W θ h ∂ν := by
          congr with θ; ring
      _ = _ := by rw [integral_const_mul, show ∫ θ, W θ h ∂ν = _ from hmean h, map_mul]; ring
  have hKint : Integrable (fun h ↦ K h * m' h * conj (m h)) μ := by
    rw [← integrable_mul_const_iff (c := conj (F z)) (by simpa using hz.ne_zero)]
    exact (hint K hKP hK).integral_prod_right.congr (.of_forall hinner)
  have hmain : I * ‖K e‖ * ‖F z‖ ≤ 2 * δ * (2 * ‖F z‖) * (B * I) := by
    calc I * ‖K e‖ * ‖F z‖ = ‖∫ h, ∫ θ, W θ h * K h * m' h ∂ν ∂μ‖ := by
          simp only [hinner, integral_mul_const, hrepr K hKP hKint, norm_mul,
            Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hm.le]
      _ = ‖∫ θ, ∫ h, W θ h * K h * m' h ∂μ ∂ν‖ := by
          rw [integral_integral_swap (hint K hKP hK)]
      _ ≤ _ := havg
  have hKe : ‖K e‖ ≤ 4 * B * δ := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hm (norm_pos_iff.2 hz.ne_zero))
    linarith
  linarith [norm_le_insert (K e) (K₀ e)]

end TauCeti.ThetaLift

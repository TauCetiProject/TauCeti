/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic

/-!
# Infinitely divisible laws on the half-line

A law `μ` with Lévy–Khintchine triplet `T = (b, σ², ν)` is carried by `[0, ∞)` when

* there is no Gaussian part, `σ² = 0`;
* the Lévy measure `ν` is carried by `[0, ∞)`, hence by `(0, ∞)` since `ν {0} = 0`;
* `ν` integrates `min 1 x`, so the jumps have bounded variation;
* the drift `b - ∫_{(0, 1]} x dν` left once the small jumps are no longer compensated is
  nonnegative.

These are the triplets of the laws of subordinators, the Lévy processes with nondecreasing paths.
Under the four conditions the Laplace exponent `ψ_T(s)` of the triplet is
`-(b - ∫_{(0, 1]} x dν) s + ∫ (e^{-s x} - 1) dν`, which is nonpositive for `s ≥ 0`
(`TauCeti.tripletLogLaplace_eq_of_integrable_min_one`). So `∫ e^{-s x} dμ = exp ψ_T(s) ≤ 1` for
all `s ≥ 0` (`TauCeti.HasLevyTriplet.mgf_id_neg`), and Chernoff's bound gives
`μ (-∞, -δ] ≤ e^{-s δ}` for every `δ > 0`; letting `s → ∞` shows that `μ` does not charge
`(-∞, 0)`.

The four conditions are also necessary; that converse is not proved here.

## Main results

* `TauCeti.HasLevyTriplet.measure_Iio_zero_eq_zero`: a law whose triplet satisfies the four
  conditions does not charge `(-∞, 0)`.

## References

* A. Klenke, *Probability Theory*, 3rd ed., Universitext, Springer, 2020, Theorem 16.14.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 7.5(ii).
* K. Sato, *Lévy Processes and Infinitely Divisible Distributions*, Cambridge University Press,
  1999, Theorem 24.11.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology

namespace TauCeti

variable {μ : Measure ℝ} {T : LevyTriplet}

/-- **Infinitely divisible laws on the half-line.** A law whose triplet `(b, σ², ν)` has `σ² = 0`,
`ν` carried by `[0, ∞)` and integrating `min 1 x`, and `b - ∫_{(0, 1]} x dν ≥ 0`, does not charge
`(-∞, 0)`. -/
theorem HasLevyTriplet.measure_Iio_zero_eq_zero (h : HasLevyTriplet μ T)
    (hσ : T.gaussVar = 0) (hν : ∀ᵐ x ∂T.levyMeasure, 0 ≤ x)
    (hint : Integrable (fun x ↦ min 1 x) T.levyMeasure)
    (hb : 0 ≤ T.drift - ∫ x in Ioc 0 1, x ∂T.levyMeasure) : μ (Iio 0) = 0 := by
  have := h.isProbabilityMeasure
  -- The Laplace transform is at most `1` on `[0, ∞)`.
  have hmgf {s : ℝ} (hs : 0 ≤ s) : mgf id μ (-s) ≤ 1 := by
    rw [h.mgf_id_neg hν hs, Real.exp_le_one_iff,
      tripletLogLaplace_eq_of_integrable_min_one hν hint hs, hσ, NNReal.coe_zero, zero_mul,
      zero_div, add_zero]
    have hjump : ∫ x, (Real.exp (-s * x) - 1) ∂T.levyMeasure ≤ 0 :=
      integral_nonpos_of_ae (hν.mono fun x hx ↦ by
        simpa using Real.exp_le_one_iff.2 (by nlinarith : -s * x ≤ 0))
    nlinarith
  -- Chernoff's bound then makes `μ (-∞, -δ]` at most `e^{-s δ}` for every `s ≥ 0`.
  have hδ {δ : ℝ} (hδ : 0 < δ) : μ (Iic (-δ)) = 0 := by
    have hle : ∀ᶠ s in atTop, μ.real (Iic (-δ)) ≤ Real.exp (-(s * δ)) := by
      filter_upwards [eventually_ge_atTop 0] with s hs
      have hint : Integrable (fun x ↦ Real.exp (-s * id x)) μ := h.integrable_exp_neg_mul hν hs
      have := measure_le_le_exp_mul_mgf (X := id) (μ := μ) (-δ) (neg_nonpos.2 hs) hint
      calc μ.real (Iic (-δ)) = μ.real {x | id x ≤ -δ} := rfl
        _ ≤ Real.exp (- -s * -δ) * mgf id μ (-s) := this
        _ ≤ Real.exp (-(s * δ)) * 1 := by
          rw [show - -s * -δ = -(s * δ) by ring]
          gcongr
          exact hmgf hs
        _ = Real.exp (-(s * δ)) := mul_one _
    have hlim : Tendsto (fun s ↦ Real.exp (-(s * δ))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hδ)
    have h0 : μ.real (Iic (-δ)) ≤ 0 := ge_of_tendsto hlim hle
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h0 measureReal_nonneg)
  -- `(-∞, 0)` is the union of the rays `(-∞, -1/(n+1)]`.
  refine measure_mono_null (fun x (hx : x < 0) ↦ ?_)
    (measure_iUnion_null fun n : ℕ ↦ hδ (Nat.one_div_pos_of_nat (n := n)))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 hx)
  exact mem_iUnion.2 ⟨n, mem_Iic.2 (by linarith)⟩

end TauCeti

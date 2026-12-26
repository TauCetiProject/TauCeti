/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Ergodic.PointwiseErgodic

/-!
# Growth of an integrable function along orbits

Let `T` preserve a finite measure and let `f` be integrable with values in a normed space.
Birkhoff's pointwise ergodic theorem for `‖f‖` gives `f (T^n x) / n → 0` for almost every `x`,
because the terms of a sequence with convergent averages are `o(n)`. Applied to `log⁺ ‖A‖` for an
operator-valued function `A`, this is the temperedness of the factors of a linear cocycle.

## Main results

* `MeasureTheory.MeasurePreserving.ae_tendsto_inv_smul_iterate`: `(1 / n) f (T^n x) → 0`.

## References

* L. Barreira, *Lyapunov Exponents*, Birkhäuser, 2017, Lemma 10.1.9, p. 207.
-/

public section

open Filter MeasureTheory Topology

namespace MeasureTheory.MeasurePreserving

/-- For an integrable function `f` with values in a normed space and a map `T` preserving a finite
measure, `(1 / n) f (T^n x) → 0` for almost every `x`. -/
theorem ae_tendsto_inv_smul_iterate {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {T : Ω → Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hT : MeasurePreserving T μ μ) {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • f (T^[n] x)) atTop (𝓝 0) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hf.norm] with x hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  -- `(1 / n) ‖f (T^n x)‖ = ((n + 1) / n) (S_{n+1} / (n + 1)) - S_n / n` for the Birkhoff sums `S_n`
  -- of `‖f‖`.
  have h1 : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have h2 := (h1.smul (hx.comp (tendsto_add_atTop_nat 1))).sub hx
  rw [one_smul, sub_self] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hc : (1 + (n : ℝ)⁻¹) * ((n + 1 : ℕ) : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    push_cast
    field_simp
  rw [Function.comp_apply, birkhoffAverage, birkhoffAverage, birkhoffSum_succ_apply, smul_smul, hc,
    smul_add, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_natCast, smul_eq_mul]

end MeasureTheory.MeasurePreserving

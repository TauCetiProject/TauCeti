/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.InfiniteEndpoint
import Mathlib.Analysis.MeanInequalities

/-!
# The identity operator: the Marcinkiewicz constant is not sharp

The diagonal Marcinkiewicz theorem between weak type `(1, 1)` and `L^∞`,
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`, turns a subadditive operator
`T` with

`s * ν {T g > s} ≤ A * ∫⁻ ‖g‖ ∂μ` and `T g ≤ b ‖g‖_∞`

into one of strong type `(p, p)` for every `1 < p < ∞`, with the bound
`∫⁻ (T v) ^ p ≤ K · A · ∫⁻ ‖v‖ ^ p` for the constant `K = p c ^ (1 - p) / (p - 1) · d⁻¹`, where the
splitting parameters `c, d > 0` are subject only to `b c + d ≤ 1`. This file computes the best
constant this theorem can give, and compares it with the true constant on the simplest example,
the identity operator.

* **The optimal splitting.** For `b > 0` the least value of `K` over all admissible `c, d` is
  `b ^ (p - 1) · p (p / (p - 1)) ^ p`, attained at `c = (p - 1) / (p b)` and `d = 1 / p`
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_mul_rpow_one_sub_div_mul_inv`). The lower bound
  is the weighted arithmetic-geometric mean inequality for the weights `(p - 1) / p` and `1 / p`.
* **It exceeds `1` and blows up at `p = 1`.** The factor `p (p / (p - 1)) ^ p` is greater than
  `1` for every `p > 1` (`TauCeti.Examples.MarcinkiewiczIdentity.one_lt_mul_div_sub_one_rpow`) and
  tends to `∞` as `p → 1⁺` (`TauCeti.Examples.MarcinkiewiczIdentity.tendsto_mul_div_sub_one_rpow`).
* **The identity operator.** The modulus `g ↦ ‖g‖` of the identity is subadditive, so the theorem
  applies to it. Its weak type `(1, 1)` constant is `A = 1`, by Markov's inequality
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_mul_meas_lt_enorm_le_mul_lintegral_enorm`), and
  its `L^∞` constant is `b = 1`
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_enorm_ae_le_ofReal_mul_eLpNormEssSup`); neither
  can be lowered as soon as some set has positive finite measure, for instance for Lebesgue
  measure on `ℝ`. So the best bound the theorem gives for the identity is
  `∫⁻ ‖v‖ ^ p ≤ p (p / (p - 1)) ^ p · ∫⁻ ‖v‖ ^ p`, with a constant greater than `1` and unbounded
  as `p → 1⁺`, while the true constant is `1`: it is the least `C` with
  `∫⁻ ‖v‖ ^ p ≤ C ∫⁻ ‖v‖ ^ p` for all `v`
  (`TauCeti.Examples.MarcinkiewiczIdentity.isLeast_lintegral_enorm_rpow_le_mul`).

So the interpolation theorem loses a constant even on an operator of norm `1`, and the loss
degenerates at the endpoint `p = 1`; a non-sharp constant is a feature of the real interpolation
method, not a defect of the theorem. The complex method of Riesz–Thorin
(`TauCeti/MeasureTheory/Integral/RieszThorin.lean`) has the exact constant `M₀ ^ (1 - θ) M₁ ^ θ`
instead, which is `1` for the identity.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249, Springer,
  2014, Theorem 1.3.2 (the Marcinkiewicz interpolation theorem and its constant).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

public section

namespace TauCeti.Examples.MarcinkiewiczIdentity

variable {p b : ℝ}

/-! ### The optimal constant of the diagonal theorem -/

/-- The constant at `c = (p - 1) / (p b)` and `d = 1 / p`. -/
private theorem mul_rpow_one_sub_div_mul_inv_eq (hp : 1 < p) (hb : 0 < b) :
    p * ((p - 1) / (p * b)) ^ (1 - p) / (p - 1) * (1 / p)⁻¹ =
      b ^ (p - 1) * (p * (p / (p - 1)) ^ p) := by
  -- Write both sides through `X = (p / (p - 1)) ^ (p - 1)` and `Y = b ^ (p - 1)`.
  have hX : ((p - 1) / (p * b)) ^ (1 - p) = (p / (p - 1)) ^ (p - 1) * b ^ (p - 1) := by
    rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg (by positivity), ← Real.inv_rpow
      (by positivity), inv_div, mul_div_right_comm, Real.mul_rpow (by positivity) hb.le]
  have hXp : (p / (p - 1)) ^ p = (p / (p - 1)) ^ (p - 1) * (p / (p - 1)) := by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
  rw [hX, hXp]
  field_simp

/-- **The lower bound for `b = 1`**, by the weighted arithmetic-geometric mean inequality: if
`c + d ≤ 1`, then `(c p / (p - 1)) ^ (p - 1) (d p) ≤ 1`, which rearranges to the bound. -/
private theorem mul_div_sub_one_rpow_le (hp : 1 < p) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hcd : c + d ≤ 1) : p * (p / (p - 1)) ^ p ≤ p * c ^ (1 - p) / (p - 1) * d⁻¹ := by
  have hp0 : 0 < p := by linarith
  obtain ⟨t, ht_def⟩ : ∃ t, t = c * p / (p - 1) := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s, s = d * p := ⟨_, rfl⟩
  have ht : 0 < t := by rw [ht_def]; positivity
  have hs : 0 < s := by rw [hs_def]; positivity
  -- The weighted mean of `t` and `s` with weights `(p - 1) / p` and `1 / p` is `c + d ≤ 1`.
  have hamgm : t ^ ((p - 1) / p) * s ^ (1 / p) ≤ 1 := by
    refine (Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity) ht.le hs.le
      (by field_simp; ring)).trans (le_of_eq_of_le ?_ hcd)
    rw [ht_def, hs_def]
    field_simp
  have hprod : t ^ (p - 1) * s ≤ 1 := by
    have h := Real.rpow_le_rpow (by positivity) hamgm hp0.le
    rwa [Real.one_rpow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le,
      ← Real.rpow_mul hs.le, div_mul_cancel₀ _ hp0.ne', one_div_mul_cancel hp0.ne',
      Real.rpow_one] at h
  -- In terms of `t` and `s` the constant is `p (p / (p - 1)) ^ p / (t ^ (p - 1) s)`.
  have htc : t ^ (p - 1) = c ^ (p - 1) * (p / (p - 1)) ^ (p - 1) := by
    rw [ht_def, mul_div_assoc, Real.mul_rpow hc.le (by positivity)]
  have hc1 : c ^ (1 - p) = (c ^ (p - 1))⁻¹ := by
    rw [← Real.rpow_neg hc.le, neg_sub]
  have hXp : (p / (p - 1)) ^ p = (p / (p - 1)) ^ (p - 1) * (p / (p - 1)) := by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
  have key : p * c ^ (1 - p) / (p - 1) * d⁻¹ = p * (p / (p - 1)) ^ p / (t ^ (p - 1) * s) := by
    rw [hc1, htc, hs_def, hXp]
    field_simp
  rw [key]
  exact le_div_self (by positivity) (by positivity) hprod

/-- **The optimal constant of Marcinkiewicz interpolation between weak type `(1, 1)` and `L^∞`.**
For `p > 1` and an `L^∞` bound with constant `b > 0`, the constant
`p c ^ (1 - p) / (p - 1) · d⁻¹` of
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`, over all splitting parameters
`c, d > 0` with `b c + d ≤ 1`, has least value `b ^ (p - 1) · p (p / (p - 1)) ^ p`. -/
theorem isLeast_mul_rpow_one_sub_div_mul_inv (hp : 1 < p) (hb : 0 < b) :
    IsLeast {K | ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ b * c + d ≤ 1 ∧ p * c ^ (1 - p) / (p - 1) * d⁻¹ = K}
      (b ^ (p - 1) * (p * (p / (p - 1)) ^ p)) := by
  have hp0 : 0 < p := by linarith
  refine ⟨⟨(p - 1) / (p * b), 1 / p, by positivity, by positivity, by field_simp; linarith,
    mul_rpow_one_sub_div_mul_inv_eq hp hb⟩, ?_⟩
  rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
  -- With `e = b c`, the constant at `c` is `b ^ (p - 1)` times the constant at `e` for `b = 1`.
  have hce : c ^ (1 - p) = b ^ (p - 1) * (b * c) ^ (1 - p) := by
    rw [Real.mul_rpow hb.le hc.le, ← mul_assoc, ← Real.rpow_add hb,
      show p - 1 + (1 - p) = 0 by ring, Real.rpow_zero, one_mul]
  rw [hce]
  calc b ^ (p - 1) * (p * (p / (p - 1)) ^ p)
      ≤ b ^ (p - 1) * (p * (b * c) ^ (1 - p) / (p - 1) * d⁻¹) := by
        exact mul_le_mul_of_nonneg_left (mul_div_sub_one_rpow_le hp (mul_pos hb hc) hd hcd)
          (by positivity)
    _ = p * (b ^ (p - 1) * (b * c) ^ (1 - p)) / (p - 1) * d⁻¹ := by ring

/-- The optimal factor `p (p / (p - 1)) ^ p` is at least `p ^ 2 / (p - 1)`. -/
private theorem sq_div_sub_one_le_mul_div_sub_one_rpow (hp : 1 < p) :
    p ^ 2 / (p - 1) ≤ p * (p / (p - 1)) ^ p := by
  have hp1 : 0 < p - 1 := by linarith
  have h1 : 1 ≤ p / (p - 1) := (one_le_div hp1).2 (by linarith)
  calc p ^ 2 / (p - 1) = p * (p / (p - 1)) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
    _ ≤ p * (p / (p - 1)) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 hp.le) (by linarith)

/-- **The optimal constant exceeds `1`**: `1 < p (p / (p - 1)) ^ p` for every `p > 1`. -/
theorem one_lt_mul_div_sub_one_rpow (hp : 1 < p) : 1 < p * (p / (p - 1)) ^ p := by
  have hp1 : 0 < p - 1 := by linarith
  refine lt_of_lt_of_le ?_ (sq_div_sub_one_le_mul_div_sub_one_rpow hp)
  rw [lt_div_iff₀ hp1]
  nlinarith

/-- **The optimal constant blows up at the endpoint**: `p (p / (p - 1)) ^ p → ∞` as `p → 1⁺`. -/
theorem tendsto_mul_div_sub_one_rpow :
    Tendsto (fun p : ℝ => p * (p / (p - 1)) ^ p) (𝓝[>] 1) atTop := by
  have hsub : Tendsto (fun p : ℝ => p - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_sub_nhds_zero_iff.2 (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with p hp
      exact sub_pos.2 hp
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp hsub)
  filter_upwards [self_mem_nhdsWithin] with p (hp : 1 < p)
  refine le_trans ?_ (sq_div_sub_one_le_mul_div_sub_one_rpow hp)
  rw [Function.comp_apply, inv_eq_one_div]
  gcongr
  nlinarith

/-! ### The identity operator -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The indicator of a measurable set `s` has `∫⁻ ‖v‖ ^ p = μ s`. -/
private theorem lintegral_enorm_indicator_one_rpow (hp : 0 < p) {s : Set α} (hs : MeasurableSet s) :
    ∫⁻ x, ‖s.indicator (fun _ => (1 : ℝ)) x‖ₑ ^ p ∂μ = μ s := by
  rw [← lintegral_indicator_one hs]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx, ENNReal.zero_rpow_of_pos hp]

/-- **The weak type `(1, 1)` constant of the identity is `1`.** By Markov's inequality the modulus
`g ↦ ‖g‖` satisfies the weak type `(1, 1)` hypothesis
`r * μ {‖g‖ > r} ≤ A * ∫⁻ ‖g‖ ∂μ` of
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup` with `A = 1`, and if some set
has positive finite measure, no smaller `A` does. -/
theorem isLeast_mul_meas_lt_enorm_le_mul_lintegral_enorm {s : Set α} (hs0 : μ s ≠ 0)
    (hst : μ s ≠ ∞) :
    IsLeast {A : ℝ≥0∞ | ∀ g : α → ℝ, AEMeasurable g μ → ∀ r : ℝ≥0∞,
      r * μ {x | r < ‖g x‖ₑ} ≤ A * ∫⁻ x, ‖g x‖ₑ ∂μ} 1 := by
  refine ⟨fun g hg r => ?_, fun A hA => ?_⟩
  · calc r * μ {x | r < ‖g x‖ₑ} ≤ r * μ {x | r ≤ ‖g x‖ₑ} := by
          gcongr with x
          exact le_of_lt
      _ ≤ 1 * ∫⁻ x, ‖g x‖ₑ ∂μ := by rw [one_mul]; exact mul_meas_ge_le_lintegral₀ hg.eNorm r
  -- Test against the indicator `g` of a measurable hull `u` of `s`, at every level `r < 1`.
  set u := toMeasurable μ s
  have hu : MeasurableSet u := measurableSet_toMeasurable μ s
  have hμu : μ u = μ s := measure_toMeasurable s
  have hint : ∫⁻ x, ‖u.indicator (fun _ => (1 : ℝ)) x‖ₑ ∂μ = μ u := by
    simpa using lintegral_enorm_indicator_one_rpow (μ := μ) one_pos hu
  refine le_of_forall_lt_imp_le_of_dense fun r hr => ?_
  have hsub : u ⊆ {x | r < ‖u.indicator (fun _ => (1 : ℝ)) x‖ₑ} := fun x hx => by
    simpa [hx] using hr
  have h := (mul_le_mul_right (measure_mono hsub) r).trans
    (hA _ ((aemeasurable_const (b := (1 : ℝ))).indicator hu) r)
  rw [hint, hμu] at h
  exact (ENNReal.mul_le_mul_iff_left hs0 hst).1 h

/-- **The `L^∞` constant of the identity is `1`.** The modulus `g ↦ ‖g‖` satisfies the `L^∞`
hypothesis `‖g‖ ≤ b ‖g‖_∞` almost everywhere of
`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup` with `b = 1`, and for a nonzero
measure no smaller `b` does. -/
theorem isLeast_enorm_ae_le_ofReal_mul_eLpNormEssSup (hμ : μ ≠ 0) :
    IsLeast {b : ℝ | ∀ g : α → ℝ, AEMeasurable g μ →
      (fun x => ‖g x‖ₑ) ≤ᵐ[μ] fun _ => ENNReal.ofReal b * eLpNormEssSup g μ} 1 := by
  refine ⟨fun g _ => ?_, fun b hb => ?_⟩
  · filter_upwards [ae_le_eLpNormEssSup (f := g)] with x hx
    rwa [ENNReal.ofReal_one, one_mul]
  -- Test against the constant `1`: if `b < 1`, the bound fails everywhere.
  by_contra hb1
  have h := hb (fun _ => (1 : ℝ)) aemeasurable_const
  have hE : eLpNormEssSup (fun _ : α => (1 : ℝ)) μ ≤ 1 :=
    eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun _ => by simp)
  have hlt : ENNReal.ofReal b * eLpNormEssSup (fun _ : α => (1 : ℝ)) μ < 1 :=
    (mul_le_of_le_one_right' hE).trans_lt (ENNReal.ofReal_lt_one.2 (not_le.1 hb1))
  refine hμ (Measure.measure_univ_eq_zero.1 (measure_mono_null (fun x _ => ?_) (ae_iff.1 h)))
  simpa using hlt

/-- **The true constant of the identity operator is `1`.** If some set has positive finite
measure, then for every `p > 0` the least `C` with `∫⁻ ‖v‖ ^ p ≤ C ∫⁻ ‖v‖ ^ p` for all
measurable real functions `v` is `1`. -/
theorem isLeast_lintegral_enorm_rpow_le_mul (hp : 0 < p) {s : Set α} (hs0 : μ s ≠ 0)
    (hst : μ s ≠ ∞) :
    IsLeast {C : ℝ≥0∞ | ∀ v : α → ℝ, AEMeasurable v μ →
      ∫⁻ x, ‖v x‖ₑ ^ p ∂μ ≤ C * ∫⁻ x, ‖v x‖ₑ ^ p ∂μ} 1 := by
  refine ⟨fun v _ => (one_mul _).ge, fun C hC => ?_⟩
  -- Test against the indicator of a measurable hull `u` of `s`.
  have hu : MeasurableSet (toMeasurable μ s) := measurableSet_toMeasurable μ s
  have h := hC _ ((aemeasurable_const (b := (1 : ℝ))).indicator hu)
  rw [lintegral_enorm_indicator_one_rpow hp hu, measure_toMeasurable] at h
  exact (ENNReal.mul_le_mul_iff_left hs0 hst).1 (by rwa [one_mul])

end TauCeti.Examples.MarcinkiewiczIdentity

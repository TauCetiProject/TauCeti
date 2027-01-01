/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Markov's inequality for a natural power and at a point

For any measure and any real function `Y` whose `k`-th power is integrable and almost everywhere
nonnegative, the set where `Y` is at least `c > 0` has extended measure at most
`(∫ Y ^ k) / c ^ k`. This is Mathlib's `MeasureTheory.Integrable.measure_le_integral` applied to
`Y ^ k / c ^ k`. Taking `Y = ‖Z‖` bounds the set where the norm of a function `Z` is at least `c`
by its `k`-th absolute moment, and so also the set where it exceeds `c`.

If `∫ f ≤ ∫ g`, a lower bound of `f` on a set and an upper bound of `g`, which is at most zero
off another set, compare the measures of the two sets.

On a finite measure space an almost everywhere bound `|f| ≤ c` bounds every moment of `f`.
Conversely, for `c ≥ 0`, if the even powers of `f` are integrable and `∫ f ^ (2n) ≤ M c ^ (2n)` for
all `n`, then `|f| ≤ c` almost everywhere. With a weight `w ≥ 0`, if `∫ f ^ (2n) w ≤ M c ^ (2n)` for
all `n`, then `|f| ≤ c` almost everywhere where `w ≠ 0`.

## Main results

* `TauCeti.meas_ge_le_integral_pow_div_pow`: `μ {c ≤ Y} ≤ (∫ Y ^ k) / c ^ k` for `0 < c`.
* `TauCeti.meas_norm_gt_le_integral_norm_pow_div_pow`: `μ {c < ‖Z‖} ≤ (∫ ‖Z‖ ^ k) / c ^ k` for
  `0 < c`.
* `MeasureTheory.Integrable.ofReal_mul_measure_le_of_integral_le`: `c⁺ μ(s) ≤ d⁺ μ(t)` if
  `∫ f ≤ ∫ g`, where `f` is integrable, nonnegative and at least `c` on `s`, and `g` is at most `d`
  on `t` and at most zero off `t`;
  `MeasureTheory.Integrable.measure_le_ofReal_div_mul_of_integral_le` divides by `c > 0`.
* `TauCeti.integral_pow_le_of_ae_abs_le`: `∫ f ^ k ≤ μ(univ) c ^ k` for a finite measure when
  `|f| ≤ c` almost everywhere.
* `TauCeti.measure_lt_abs_eq_zero_of_integral_pow_le`: `μ {c < |f|} = 0` when `0 ≤ c`, the even
  powers of `f` are integrable and `∫ f ^ (2n) ≤ M c ^ (2n)` for all `n`.
* `TauCeti.ae_abs_le_of_integral_pow_mul_le`: `|f| ≤ c` almost everywhere on `{w ≠ 0}` when `0 ≤ c`,
  `0 ≤ w` almost everywhere, the products `f ^ (2n) w` are integrable and
  `∫ f ^ (2n) w ≤ M c ^ (2n)` for all `n`.
* `TauCeti.measureReal_singleton_mul_le_integral`: `μ {x} g(x) ≤ ∫ g dμ` for an integrable `g` that
  is nonnegative almost everywhere.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017,
  Proposition 12.15, p. 291.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Markov's inequality at a point.** For any measure, if `g` is integrable and nonnegative almost
everywhere, then `μ {x} g(x) ≤ ∫ g dμ` for every point `x`, where `μ {x}` is the real mass. -/
theorem measureReal_singleton_mul_le_integral {g : Ω → ℝ} (hg : 0 ≤ᵐ[μ] g) (hgi : Integrable g μ)
    (x : Ω) : μ.real {x} * g x ≤ ∫ y, g y ∂μ := by
  rcases le_or_gt (g x) 0 with hx | hx
  · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg hx).trans (integral_nonneg_of_ae hg)
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (by simp) (hgi.measure_ge_lt_top hx).ne)
      hx.le).trans (mul_meas_ge_le_integral_of_nonneg hg hgi _)

/-- **Markov's inequality for a natural power.** For any measure, if `Y ^ k` is integrable and
almost everywhere nonnegative and `0 < c`, the set where `Y` is at least `c` has measure at most
`(∫ Y ^ k) / c ^ k`. Taking `Y = ‖Z‖` gives the bound for the set where `‖Z‖` is at least `c`. -/
theorem meas_ge_le_integral_pow_div_pow {Y : Ω → ℝ} (k : ℕ) (hY : Integrable (fun ω ↦ Y ω ^ k) μ)
    (hn : ∀ᵐ ω ∂μ, 0 ≤ Y ω ^ k) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ Y ω} ≤ ENNReal.ofReal ((∫ ω, Y ω ^ k ∂μ) / c ^ k) := by
  have hck : 0 < c ^ k := pow_pos hc k
  rw [← integral_div]
  exact (hY.div_const _).measure_le_integral (hn.mono fun _ h ↦ div_nonneg h hck.le)
    fun _ hω ↦ (one_le_div hck).2 (pow_le_pow_left₀ hc.le hω k)

/-- **Markov's inequality for the norm.** For any measure, if `‖Z‖ ^ k` is integrable and
`0 < c`, the set where `‖Z‖` exceeds `c` has measure at most `(∫ ‖Z‖ ^ k) / c ^ k`. -/
theorem meas_norm_gt_le_integral_norm_pow_div_pow {E : Type*} [SeminormedAddGroup E] {Z : Ω → E}
    (k : ℕ) (hZ : Integrable (fun ω ↦ ‖Z ω‖ ^ k) μ) {c : ℝ} (hc : 0 < c) :
    μ {ω | c < ‖Z ω‖} ≤ ENNReal.ofReal ((∫ ω, ‖Z ω‖ ^ k ∂μ) / c ^ k) :=
  (measure_mono (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)).trans
    (meas_ge_le_integral_pow_div_pow k hZ (.of_forall fun _ ↦ by positivity) hc)

/-- **Comparison of measures from a comparison of integrals.** If `∫ f ≤ ∫ g`, the function `f` is
integrable, almost everywhere nonnegative and at least `c` on `s`, and `g` is at most `d` on `t` and
at most zero off `t`, then `c⁺ μ(s) ≤ d⁺ μ(t)`, where `c⁺ = max c 0` is the positive part. The real
numbers `c` and `d` may have any sign, and the sets need not be measurable. -/
theorem _root_.MeasureTheory.Integrable.ofReal_mul_measure_le_of_integral_le {f g : Ω → ℝ}
    {c d : ℝ} {s t : Set Ω} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfg : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ)
    (hs : ∀ᵐ ω ∂μ, ω ∈ s → c ≤ f ω) (ht : g ≤ᵐ[μ] t.indicator fun _ ↦ d) :
    ENNReal.ofReal c * μ s ≤ ENNReal.ofReal d * μ t := by
  calc ENNReal.ofReal c * μ s
      ≤ ENNReal.ofReal c * μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (f ω)} := by
        refine mul_le_mul_right (measure_mono_ae ?_) _
        filter_upwards [hs] with ω h hω using ENNReal.ofReal_le_ofReal (h hω)
    _ ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ :=
        mul_meas_ge_le_lintegral₀ hf.aemeasurable.ennreal_ofReal _
    _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hf hf0]
        exact (ENNReal.ofReal_le_ofReal hfg).trans
          TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
    _ ≤ ∫⁻ ω, t.indicator (fun _ ↦ ENNReal.ofReal d) ω ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ht] with ω h
        refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
        by_cases hω : ω ∈ t <;> simp [hω]
    _ ≤ ENNReal.ofReal d * μ t := lintegral_indicator_const_le _ _

/-- The comparison `MeasureTheory.Integrable.ofReal_mul_measure_le_of_integral_le` solved for the
measure of `s`: for `0 < c`, `μ(s) ≤ (d / c)⁺ μ(t)`, where `⁺` denotes the positive part. -/
theorem _root_.MeasureTheory.Integrable.measure_le_ofReal_div_mul_of_integral_le {f g : Ω → ℝ}
    {c d : ℝ} {s t : Set Ω} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfg : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ) (hc : 0 < c) (hs : ∀ᵐ ω ∂μ, ω ∈ s → c ≤ f ω)
    (ht : g ≤ᵐ[μ] t.indicator fun _ ↦ d) :
    μ s ≤ ENNReal.ofReal (d / c) * μ t := by
  rw [ENNReal.ofReal_div_of_pos hc, ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hc).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact hf.ofReal_mul_measure_le_of_integral_le hf0 hfg hs ht

/-- An almost everywhere bound `|f| ≤ c` on a finite measure space bounds every moment:
`∫ f ^ k ≤ μ(univ) * c ^ k`. -/
theorem integral_pow_le_of_ae_abs_le [IsFiniteMeasure μ] {f : Ω → ℝ} {c : ℝ}
    (h : ∀ᵐ ω ∂μ, |f ω| ≤ c) (k : ℕ) :
    ∫ ω, f ω ^ k ∂μ ≤ μ.real Set.univ * c ^ k := by
  have hb : ∀ᵐ ω ∂μ, ‖f ω ^ k‖ ≤ c ^ k := h.mono fun ω hω ↦ by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω k
  exact (Real.le_norm_self _).trans
    ((norm_integral_le_of_norm_le_const hb).trans_eq (mul_comm _ _))

open Filter Set Topology in
/-- **Markov's inequality for even moments.** If `0 ≤ c` and `∫ f^{2n} dμ ≤ M c^{2n}` for all `n`,
with `f^{2n}` integrable, then `|f| ≤ c` almost everywhere. -/
theorem measure_lt_abs_eq_zero_of_integral_pow_le {f : Ω → ℝ} {c M : ℝ}
    (hc : 0 ≤ c) (hf : ∀ n : ℕ, Integrable (fun x ↦ f x ^ (2 * n)) μ)
    (hM : ∀ n : ℕ, ∫ x, f x ^ (2 * n) ∂μ ≤ M * c ^ (2 * n)) :
    μ {x | c < |f x|} = 0 := by
  -- the sets `{γ ≤ |f|}` with `γ > c` are null
  have hγ (γ : ℝ) (hcγ : c < γ) : μ {x | γ ≤ |f x|} = 0 := by
    have hγ0 : 0 < γ := hc.trans_lt hcγ
    have hle (n : ℕ) : μ {x | γ ≤ |f x|} ≤ ENNReal.ofReal (M * (c / γ) ^ (2 * n)) := by
      have h := meas_ge_le_integral_pow_div_pow (μ := μ) (Y := fun x ↦ |f x|) (2 * n)
        (by simpa only [(even_two_mul n).pow_abs] using hf n)
        (Eventually.of_forall fun x ↦ (even_two_mul n).pow_nonneg _) hγ0
      simp only [(even_two_mul n).pow_abs] at h
      rw [div_pow, mul_div_assoc']
      exact h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hM n) (by positivity)))
    have hlim : Tendsto (fun n : ℕ ↦ M * (c / γ) ^ (2 * n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ ((c / γ) ^ 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (pow_lt_one₀ (by positivity) ((div_lt_one hγ0).2 hcγ) two_ne_zero)
      simpa [← pow_mul] using this.const_mul M
    simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal hlim) hle
  -- `{c < |f|}` is the union of `{c + 1/(k+1) ≤ |f|}`
  have : {x | c < |f x|} = ⋃ k : ℕ, {x | c + 1 / (k + 1) ≤ |f x|} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_lt_of_le (lt_add_of_pos_right c (by positivity)) hk⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    exact ⟨k, by linarith⟩
  rw [this, measure_iUnion_null_iff]
  exact fun k ↦ hγ _ (lt_add_of_pos_right c (by positivity))

/-- **Markov's inequality for weighted even moments.** Let `w ≥ 0` almost everywhere and `0 ≤ c`. If
`∫ f^{2n} w dμ ≤ M c^{2n}` for all `n`, with `f^{2n} w` integrable, then `|f| ≤ c` almost everywhere
on the set where `w ≠ 0`. -/
theorem ae_abs_le_of_integral_pow_mul_le {f w : Ω → ℝ} {c M : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ᵐ[μ] w)
    (hf : ∀ n : ℕ, Integrable (fun x ↦ f x ^ (2 * n) * w x) μ)
    (hM : ∀ n : ℕ, ∫ x, f x ^ (2 * n) * w x ∂μ ≤ M * c ^ (2 * n)) :
    ∀ᵐ x ∂μ, w x ≠ 0 → |f x| ≤ c := by
  have hwm : AEMeasurable (fun x ↦ ENNReal.ofReal (w x)) μ := by
    simpa using (hf 0).aemeasurable.ennreal_ofReal
  have hwt : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hsmul (n : ℕ) : (fun x ↦ (ENNReal.ofReal (w x)).toReal • f x ^ (2 * n)) =ᵐ[μ]
      fun x ↦ f x ^ (2 * n) * w x := by
    filter_upwards [hw] with x hx
    rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  -- apply the unweighted statement to the measure `w μ`
  have h : ∀ᵐ x ∂μ.withDensity fun x ↦ ENNReal.ofReal (w x), |f x| ≤ c := by
    simpa only [ae_iff, not_le] using measure_lt_abs_eq_zero_of_integral_pow_le hc
      (fun n ↦ (integrable_withDensity_iff_integrable_smul₀' hwm hwt).2 <|
        (hf n).congr (hsmul n).symm)
      (fun n ↦ (integral_withDensity_eq_integral_toReal_smul₀ hwm hwt _).trans_le <|
        (integral_congr_ae (hsmul n)).trans_le (hM n))
  filter_upwards [(ae_withDensity_iff' hwm).1 h, hw] with x hx hx0 hne
  exact hx (ENNReal.ofReal_pos.2 (hx0.lt_of_ne' hne)).ne'

end TauCeti

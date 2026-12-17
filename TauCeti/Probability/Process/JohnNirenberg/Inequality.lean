/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.JohnNirenberg.Oscillation
public import TauCeti.Probability.Process.JohnNirenberg.StoppedOscillation
import TauCeti.Probability.Process.Adapted

/-!
# The John–Nirenberg inequality for adapted sequences

Let `f : ℤ → Ω → E` be strongly adapted to a filtration `ℱ` indexed by `ℤ`, on a measure space
that is σ-finite on every level of `ℱ`. Write `A_q` for the conditional oscillation
`TauCeti.conditionalOscillation μ ℱ f q` and `B_p` for the maximal conditional oscillation
`TauCeti.maximalConditionalOscillation μ ℱ f p`. The **John–Nirenberg inequality for adapted
sequences** (`TauCeti.maximalConditionalOscillation_le_johnNirenbergFactor_mul`) states that for
all exponents `p, q > 0`,

`B_p ≤ K(p, q) A_q`, where `K(p, q) = 2^max(1, 1/q) (1 + q/m)^(m/q) (1 + m/q)` and `m = max(p, 1)`.

The constant `K(p, q)` is `TauCeti.johnNirenbergFactor p q`; for instance `K(1, 1) = 8`
(`TauCeti.johnNirenbergFactor_one_one`). For `1 ≤ q` it is at most `2e (1 + m/q)`
(`TauCeti.johnNirenbergFactor_le_of_one_le`), so it grows linearly in `p / q` for `1 ≤ q ≤ p`:
`K(p, q) ≤ 4e p/q` (`TauCeti.johnNirenbergFactor_le_mul_div`). Together with `A_p ≤ B_p`
(`TauCeti.conditionalOscillation_le_maximalConditionalOscillation`), any one of the oscillations
controls all the others: a bound on the increments `fₙ - fₖ₋₁` in one `L^q` average on the sets of
`ℱₖ` gives bounds in every `L^p` average, even for the running oscillation `⨆ n ≥ k, ‖fₙ - fₖ₋₁‖`.

The proof combines two steps.

* **Markov.** By the stopped moment bound `∫_A ‖f_τ - fₖ₋₁‖^q ≤ 2^max(q, 1) A_q^q μ(A)`, the
  stopped oscillation exceeds the height `a` on at most the fraction `η` of each `A ∈ ℱₖ` as soon
  as `2^max(q, 1) A_q^q ≤ η a^q`
  (`TauCeti.stoppedOscillationBound_of_two_rpow_mul_conditionalOscillation_rpow_le`).
* **Recursion.** Such a stopped oscillation bound gives `B_p ≤ a (1 - η^(1/p))⁻¹` for `p ≥ 1`
  (`TauCeti.StoppedOscillationBound.maximalConditionalOscillation_le`), through the geometric
  decay of the distribution of the running oscillation.

With `m = max(p, 1)` choose `η = (m / (m + q))^m` and `a = 2^max(1, 1/q) η^(-1/q) c` for `c > A_q`.
Then `η^(-1/q) = (1 + q/m)^(m/q)` and `(1 - η^(1/m))⁻¹ = 1 + m/q`, so `B_m ≤ K(p, q) c`. Since
power means increase with the exponent, `B_p ≤ B_m`, and letting `c` decrease to `A_q` gives the
inequality.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Section 3.2.d, pp. 187–191.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} [SeminormedAddCommGroup E] {μ : Measure Ω}
  {F : Filtration ℤ m} {f : ℤ → Ω → E} {a : ℝ≥0} {η : ℝ≥0∞} {p q : ℝ}

/-- **Markov's step.** On a filtration with σ-finite levels, if
`2^max(q, 1) A_q^q ≤ η a^q` for the conditional oscillation `A_q`, then `f` satisfies the stopped
oscillation bound with height `a` and fraction `η`. -/
theorem stoppedOscillationBound_of_two_rpow_mul_conditionalOscillation_rpow_le
    [SigmaFiniteFiltration μ F] (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hq : 0 ≤ q)
    (ha : 0 < a) (h : 2 ^ max q 1 * conditionalOscillation μ F f q ^ q ≤ η * (a : ℝ≥0∞) ^ q) :
    StoppedOscillationBound μ F f a η := by
  refine stoppedOscillationBound_def.2 fun k A hA τ hτ hk ↦ ?_
  have h0 : (a : ℝ≥0∞) ^ q ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.coe_pos.2 ha) ENNReal.coe_ne_top).ne'
  have htop : (a : ℝ≥0∞) ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq ENNReal.coe_ne_top
  refine (ENNReal.mul_le_mul_iff_right h0 htop).1 ?_
  calc (a : ℝ≥0∞) ^ q * μ (A ∩ {ω | ∃ j : ℤ, τ ω = j ∧ (a : ℝ≥0∞) < ‖f j ω - f (k - 1) ω‖ₑ})
      ≤ 2 ^ max q 1 * conditionalOscillation μ F f q ^ q * μ A :=
        rpow_mul_measure_inter_lt_eNorm_sub_le_conditionalOscillation hf hq hτ hA hk a
    _ ≤ η * (a : ℝ≥0∞) ^ q * μ A := by gcongr
    _ = (a : ℝ≥0∞) ^ q * (η * μ A) := by ring

/-- **Moments of the running oscillation from a stopped bound.** If `f` satisfies the stopped
oscillation bound with height `a > 0` and fraction `η`, then its maximal conditional
`p`-oscillation is at most `a (1 - η^(1/p))⁻¹`, for every `p ≥ 1`. -/
theorem StoppedOscillationBound.maximalConditionalOscillation_le (hf : StronglyAdapted F f)
    (h : StoppedOscillationBound μ F f a η) (ha : 0 < a) (hp : 1 ≤ p) :
    maximalConditionalOscillation μ F f p ≤ a * (1 - η ^ p⁻¹)⁻¹ := by
  have hp0 : 0 < p := one_pos.trans_le hp
  refine maximalConditionalOscillation_le_iff.2 fun k A hA h₀ h_top ↦ ?_
  have hbound := h.eLpNorm_restrict_iSup_le hf ha hA (ENNReal.one_le_ofReal.2 hp)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    (hf.measurable_iSup_eNorm_sub k (k - 1)).aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, one_div] at hbound
  simp only [eNorm_eq_self] at hbound
  have hA0 : μ A ^ p⁻¹ ≠ 0 := (ENNReal.rpow_pos h₀ h_top.ne).ne'
  have hAtop : μ A ^ p⁻¹ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp0.le) h_top.ne
  rw [setLAverage_eq, ENNReal.div_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le)]
  calc _ ≤ a * (1 - η ^ p⁻¹)⁻¹ * μ A ^ p⁻¹ / μ A ^ p⁻¹ := by gcongr
    _ = a * (1 - η ^ p⁻¹)⁻¹ := ENNReal.mul_div_cancel_right hA0 hAtop

/-- The constant `K(p, q) = 2^max(1, 1/q) (1 + q/m)^(m/q) (1 + m/q)`, with `m = max(p, 1)`, of the
John–Nirenberg inequality `B_p ≤ K(p, q) A_q` for adapted sequences. The three factors come from
the stopped moment bound, the choice of the height and the geometric decay. -/
noncomputable def johnNirenbergFactor (p q : ℝ) : ℝ :=
  2 ^ max 1 (1 / q) * (1 + q / max p 1) ^ (max p 1 / q) * (1 + max p 1 / q)

/-- Unfolding of `TauCeti.johnNirenbergFactor` into its three factors. -/
theorem johnNirenbergFactor_def (p q : ℝ) : johnNirenbergFactor p q =
    2 ^ max 1 (1 / q) * (1 + q / max p 1) ^ (max p 1 / q) * (1 + max p 1 / q) := by
  rw [johnNirenbergFactor]

/-- The John–Nirenberg factor is positive for `q > 0`. -/
theorem johnNirenbergFactor_pos (p : ℝ) (hq : 0 < q) : 0 < johnNirenbergFactor p q := by
  have : 0 < max p 1 := lt_max_of_lt_right one_pos
  rw [johnNirenbergFactor_def]
  positivity

/-- The John–Nirenberg factor at `p = q = 1` is `2 · 2 · 2 = 8`. -/
@[simp]
theorem johnNirenbergFactor_one_one : johnNirenbergFactor 1 1 = 8 := by
  norm_num [johnNirenbergFactor_def]

/-- For `1 ≤ q`, the John–Nirenberg factor satisfies `K(p, q) ≤ 2e (1 + m/q)`, with
`m = max(p, 1)`. -/
theorem johnNirenbergFactor_le_of_one_le (p : ℝ) (hq : 1 ≤ q) :
    johnNirenbergFactor p q ≤ 2 * Real.exp 1 * (1 + max p 1 / q) := by
  have hq0 : 0 < q := one_pos.trans_le hq
  have hm : 0 < max p 1 := lt_max_of_lt_right one_pos
  have htwo : (2 : ℝ) ^ max 1 (1 / q) = 2 := by
    rw [max_eq_left ((div_le_one hq0).2 hq), Real.rpow_one]
  have hexp : (1 + q / max p 1) ^ (max p 1 / q) ≤ Real.exp 1 := by
    calc (1 + q / max p 1) ^ (max p 1 / q) ≤ Real.exp (q / max p 1) ^ (max p 1 / q) := by
          gcongr
          linarith [Real.add_one_le_exp (q / max p 1)]
      _ = Real.exp 1 := by
          rw [← Real.exp_mul, div_mul_div_cancel₀ hm.ne', div_self hq0.ne']
  rw [johnNirenbergFactor_def, htwo]
  gcongr

/-- **Linear growth of the John–Nirenberg factor.** For `1 ≤ q ≤ p`,
`K(p, q) ≤ 4e p/q`. -/
theorem johnNirenbergFactor_le_mul_div (hq : 1 ≤ q) (hqp : q ≤ p) :
    johnNirenbergFactor p q ≤ 4 * Real.exp 1 * (p / q) := by
  have hpq : 1 ≤ p / q := (one_le_div (one_pos.trans_le hq)).2 hqp
  calc johnNirenbergFactor p q ≤ 2 * Real.exp 1 * (1 + p / q) := by
        simpa [max_eq_left (hq.trans hqp)] using johnNirenbergFactor_le_of_one_le p hq
    _ ≤ 2 * Real.exp 1 * (p / q + p / q) := by gcongr
    _ = 4 * Real.exp 1 * (p / q) := by ring

/-- The fraction `η = (m / (m + q))^m` and the height `2^max(1, 1/q) (1 + q/m)^(m/q) c` balance
the Markov step: `η a^q = 2^max(q, 1) c^q`. -/
private theorem rpow_mul_height_rpow {m c : ℝ} (hm : 0 < m) (hq : 0 < q) (hc : 0 ≤ c) :
    (m / (m + q)) ^ m * (2 ^ max 1 (1 / q) * (1 + q / m) ^ (m / q) * c) ^ q =
      2 ^ max q 1 * c ^ q := by
  have hmq : max 1 (1 / q) * q = max q 1 := by
    rw [max_mul_of_nonneg _ _ hq.le, one_mul, one_div, inv_mul_cancel₀ hq.ne', max_comm]
  have hprod : m / (m + q) * (1 + q / m) = 1 := by
    field_simp
  calc (m / (m + q)) ^ m * (2 ^ max 1 (1 / q) * (1 + q / m) ^ (m / q) * c) ^ q
      = (m / (m + q)) ^ m * ((2 ^ max 1 (1 / q)) ^ q * ((1 + q / m) ^ (m / q)) ^ q * c ^ q) := by
        rw [Real.mul_rpow (by positivity) hc, Real.mul_rpow (by positivity) (by positivity)]
    _ = (m / (m + q)) ^ m * (2 ^ max q 1 * (1 + q / m) ^ m * c ^ q) := by
        simp (disch := positivity) only [← Real.rpow_mul, hmq, div_mul_cancel₀ m hq.ne']
    _ = (m / (m + q) * (1 + q / m)) ^ m * 2 ^ max q 1 * c ^ q := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        ring
    _ = 2 ^ max q 1 * c ^ q := by rw [hprod, Real.one_rpow, one_mul]

/-- The fraction `η = (m / (m + q))^m` satisfies `1 - η^(1/m) = q / (m + q)`. -/
private theorem one_sub_rpow_rpow_inv {m : ℝ} (hm : 0 < m) (hq : 0 < q) :
    1 - ((m / (m + q)) ^ m) ^ m⁻¹ = q / (m + q) := by
  rw [Real.rpow_rpow_inv (by positivity) hm.ne']
  field_simp
  ring

/-- The geometric factor of the fraction `η = (m / (m + q))^m` is
`(1 - η^(1/m))⁻¹ = 1 + m/q`. -/
private theorem inv_one_sub_rpow_rpow_inv {m : ℝ} (hm : 0 < m) (hq : 0 < q) :
    (1 - ((m / (m + q)) ^ m) ^ m⁻¹)⁻¹ = 1 + m / q := by
  rw [one_sub_rpow_rpow_inv hm hq]
  field_simp
  ring

/-- **The John–Nirenberg inequality for adapted sequences.** Let `f` be strongly adapted to a
filtration indexed by `ℤ` with σ-finite levels. For all exponents `p, q > 0`, the maximal
conditional `p`-oscillation is bounded by the conditional `q`-oscillation:
`B_p ≤ K(p, q) A_q`, with `K(p, q) = TauCeti.johnNirenbergFactor p q`. -/
theorem maximalConditionalOscillation_le_johnNirenbergFactor_mul [SigmaFiniteFiltration μ F]
    (hf : StronglyAdapted F f) (hp : 0 < p) (hq : 0 < q) :
    maximalConditionalOscillation μ F f p ≤
      ENNReal.ofReal (johnNirenbergFactor p q) * conditionalOscillation μ F f q := by
  set M := max p 1
  have hM0 : 0 < M := lt_max_of_lt_right one_pos
  have hK0 : ENNReal.ofReal (johnNirenbergFactor p q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (johnNirenbergFactor_pos p hq)).ne'
  refine (maximalConditionalOscillation_le_maximalConditionalOscillation_of_exponent_le hp
    (le_max_left p 1)).trans ?_
  rw [mul_comm, ← ENNReal.div_le_iff hK0 ENNReal.ofReal_ne_top]
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases eq_or_ne c ∞ with rfl | hc_top
  · exact le_top
  lift c to ℝ≥0 using hc_top
  rw [ENNReal.div_le_iff hK0 ENNReal.ofReal_ne_top, mul_comm]
  have hc0 : 0 < (c : ℝ) := NNReal.coe_pos.2 (ENNReal.coe_pos.1 (pos_of_gt hc))
  -- The height `a` and the fraction `η` of the stopped oscillation bound.
  set r : ℝ := M / (M + q)
  set x : ℝ := 2 ^ max 1 (1 / q) * (1 + q / M) ^ (M / q) * c
  have hx : 0 < x := by positivity
  have hbound : StoppedOscillationBound μ F f x.toNNReal (ENNReal.ofReal (r ^ M)) := by
    refine stoppedOscillationBound_of_two_rpow_mul_conditionalOscillation_rpow_le
      (fun n ↦ ((hf n).mono (F.le n)).aestronglyMeasurable) hq.le (Real.toNNReal_pos.2 hx) ?_
    calc 2 ^ max q 1 * conditionalOscillation μ F f q ^ q
        ≤ 2 ^ max q 1 * (c : ℝ≥0∞) ^ q := by gcongr
      _ = ENNReal.ofReal (2 ^ max q 1 * c ^ q) := by
        simp (disch := positivity) [ENNReal.ofReal_mul, ← ENNReal.ofReal_rpow_of_nonneg]
      _ = ENNReal.ofReal (r ^ M * x ^ q) :=
        congrArg ENNReal.ofReal (rpow_mul_height_rpow hM0 hq c.coe_nonneg).symm
      _ = ENNReal.ofReal (r ^ M) * (x.toNNReal : ℝ≥0∞) ^ q := by
        simp (disch := positivity) [ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_mul,
          ← ENNReal.ofReal_rpow_of_nonneg]
  calc maximalConditionalOscillation μ F f M
      ≤ x.toNNReal * (1 - ENNReal.ofReal (r ^ M) ^ M⁻¹)⁻¹ :=
        hbound.maximalConditionalOscillation_le hf (Real.toNNReal_pos.2 hx) (le_max_right p 1)
    _ = ENNReal.ofReal (x * (1 - (r ^ M) ^ M⁻¹)⁻¹) := by
        have hr1 : 0 < 1 - (r ^ M) ^ M⁻¹ := by
          rw [one_sub_rpow_rpow_inv hM0 hq]
          positivity
        simp (disch := positivity) only [ENNReal.ofNNReal_toNNReal, ENNReal.ofReal_mul,
          ENNReal.ofReal_inv_of_pos hr1, ENNReal.ofReal_sub, ENNReal.ofReal_one,
          ← ENNReal.ofReal_rpow_of_nonneg]
    _ = ENNReal.ofReal (johnNirenbergFactor p q * c) := by
        rw [inv_one_sub_rpow_rpow_inv hM0 hq, johnNirenbergFactor_def]
        congr 1
        ring
    _ = ENNReal.ofReal (johnNirenbergFactor p q) * c := by
        simp [ENNReal.ofReal_mul (johnNirenbergFactor_pos p hq).le]

end TauCeti

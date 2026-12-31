/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.MeasureTheory.Integral.EReal.Basic
import TauCeti.Analysis.Subadditive
import TauCeti.MeasureTheory.Integral.EReal.Linear
import TauCeti.Probability.Ergodic.Kingman
import TauCeti.Topology.Instances.EReal.Truncation

/-!
# Averaged growth rates of submultiplicative processes

For functions `g n` with values in `[0, ∞]`, the averaged growth rate
`TauCeti.averagedGrowthRate μ g` is `⨅ n > 0, (1 / n) ∫ log (g n) dμ`, where `log 0 = -∞` and the
integral is `MeasureTheory.erealIntegral`. If `g` is submultiplicative over a map `T` that preserves
`μ`, that is, `g (m + n) ≤ g m * g n ∘ T^[m]` almost everywhere, and the positive part of
`log (g 1)` has finite integral, then it is a limit by Fekete's lemma. The functions may vanish on
sets of positive measure, and the rate may be `-∞`.

This is the counterpart, for `g n = exp (f n)`, of the constant `TauCeti.subadditiveRate` of a
subadditive process `f` of real functions, whose integrals are Bochner integrals.

## Main definitions

* `TauCeti.averagedGrowthRate`: the averaged growth rate.

## Main results

* `TauCeti.tendsto_averagedGrowthRate`: `(1 / n) ∫ log (g n) dμ` converges to it.
* `TauCeti.averagedGrowthRate_mul`: the process `n ↦ g (n * m)` has `m` times the rate of `g`.
* `TauCeti.natCast_mul_averagedGrowthRate_le`, `TauCeti.averagedGrowthRate_add_le_two_mul`:
  inequalities between processes give inequalities between their averaged growth rates.
* `TauCeti.ae_tendsto_limsup_and_averagedGrowthRate_eq`: **Kingman's theorem** for processes that
  may vanish. On a finite measure space `(1 / n) log (g n)` converges almost everywhere in
  `[-∞, ∞)`, and the integral of the limit is the averaged growth rate.
* `TauCeti.tendsto_erealIntegral_log_div_sub`: the averages of the logarithm of a quotient converge
  to the difference of the rates.
* `TauCeti.averagedGrowthRate_eq_erealIntegral`: for a multiplicative process the averaged growth
  rate is `∫ log (g 1) dμ`.

The theorem on almost everywhere convergence is derived from
`TauCeti.IsSubadditiveProcess.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate`,
applied to the real processes `max (log (g n)) (-c n)`, in the limit `c → ∞`.

## References

* M. Viana, *Lectures on Lyapunov Exponents*, Cambridge University Press, 2014, Lemma 3.4, p. 21.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {g h s : ℕ → Ω → ℝ≥0∞}

/-- The averaged growth rate `⨅ n > 0, (1 / n) ∫ log (g n) dμ` in `[-∞, ∞]` of a sequence of
functions with values in `[0, ∞]`, where `log 0 = -∞`. -/
noncomputable def averagedGrowthRate (μ : Measure Ω) (g : ℕ → Ω → ℝ≥0∞) : EReal :=
  ⨅ (n : ℕ) (_ : 0 < n), erealIntegral μ (fun x ↦ ENNReal.log (g n x)) / n

/-- Unfolds the averaged growth rate. -/
theorem averagedGrowthRate_def (μ : Measure Ω) (g : ℕ → Ω → ℝ≥0∞) :
    averagedGrowthRate μ g =
      ⨅ (n : ℕ) (_ : 0 < n), erealIntegral μ (fun x ↦ ENNReal.log (g n x)) / n := (rfl)

/-- The averaged growth rate is at most each normalized integral. -/
theorem averagedGrowthRate_le_div {n : ℕ} (hn : 0 < n) :
    averagedGrowthRate μ g ≤ erealIntegral μ (fun x ↦ ENNReal.log (g n x)) / n :=
  iInf₂_le n hn

/-- The averaged growth rate depends only on the almost everywhere classes of the functions. -/
theorem averagedGrowthRate_congr_ae (hgh : ∀ n, 0 < n → g n =ᵐ[μ] h n) :
    averagedGrowthRate μ g = averagedGrowthRate μ h :=
  iInf_congr fun n ↦ iInf_congr fun hn ↦ by
    rw [erealIntegral_congr_ae ((hgh n hn).mono fun x hx ↦ congrArg ENNReal.log hx)]

/-- If the integral of `log (g n)` is `n` times a constant, the constant is the averaged growth
rate. -/
theorem averagedGrowthRate_eq_of_forall_eq_mul {c : EReal}
    (hc : ∀ n : ℕ, 0 < n → erealIntegral μ (fun x ↦ ENNReal.log (g n x)) = n * c) :
    averagedGrowthRate μ g = c := by
  have h (n : ℕ) (hn : 0 < n) : erealIntegral μ (fun x ↦ ENNReal.log (g n x)) / n = c := by
    rw [hc n hn, mul_comm, ← EReal.mul_div, EReal.div_self (EReal.natCast_ne_bot n)
      (EReal.natCast_ne_top n) (by exact_mod_cast hn.ne'), mul_one]
  rw [averagedGrowthRate, iInf_congr fun n ↦ iInf_congr (h n)]
  exact le_antisymm (iInf₂_le 1 one_pos) (le_iInf₂ fun _ _ ↦ le_rfl)

/-- A measure-preserving map does not change the extended integral. -/
private theorem erealIntegral_comp {S : Ω → Ω} (hS : MeasurePreserving S μ μ) {f : Ω → EReal}
    (hf : AEMeasurable f μ) : erealIntegral μ (fun x ↦ f (S x)) = erealIntegral μ f := by
  rw [erealIntegral_def, erealIntegral_def, hS.lintegral_comp' hf.ereal_toENNReal,
    hS.lintegral_comp' (f := fun x ↦ (-f x).toENNReal) hf.neg.ereal_toENNReal]

/-- **Averaged growth rate of a multiplicative process.** Let `T` preserve the measure `μ`. If
`g (n + 1) = g n * g 1 ∘ T^[n]` almost everywhere, then the averaged growth rate of `g` is
`∫ log (g 1) dμ`. -/
theorem averagedGrowthRate_eq_erealIntegral (hT : MeasurePreserving T μ μ)
    (hg : ∀ n, 0 < n → AEMeasurable (g n) μ)
    (hmul : ∀ n, 0 < n → ∀ᵐ x ∂μ, g (n + 1) x = g n x * g 1 (T^[n] x)) :
    averagedGrowthRate μ g = erealIntegral μ (fun x ↦ ENNReal.log (g 1 x)) := by
  have hlog {n : ℕ} (hn : 0 < n) : AEMeasurable (fun x ↦ ENNReal.log (g n x)) μ :=
    ENNReal.measurable_log.comp_aemeasurable (hg n hn)
  by_cases hbot : erealIntegral μ (fun x ↦ ENNReal.log (g 1 x)) = ⊥
  · rw [hbot, ← le_bot_iff]
    refine (averagedGrowthRate_le_div one_pos).trans_eq ?_
    rw [hbot, Nat.cast_one, div_one]
  refine averagedGrowthRate_eq_of_forall_eq_mul fun n hn ↦ ?_
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hcomp := erealIntegral_comp (hT.iterate n) (hlog one_pos)
    have hn' : erealIntegral μ (fun x ↦ ENNReal.log (g n x)) ≠ ⊥ := by
      rw [ih, Ne, EReal.mul_eq_bot]
      simp [hbot, Nat.cast_nonneg' (α := EReal) n, not_lt_of_ge]
    rw [erealIntegral_congr_ae ((hmul n hn).mono fun x hx ↦
        (congrArg ENNReal.log hx).trans ENNReal.log_mul_add),
      erealIntegral_add_of_ne_bot (g := fun x ↦ ENNReal.log (g 1 (T^[n] x))) (hlog hn)
        ((hlog one_pos).comp_quasiMeasurePreserving (hT.iterate n).quasiMeasurePreserving)
        hn' (hcomp.trans_ne hbot),
      ih, hcomp, Nat.cast_add, Nat.cast_one,
      EReal.right_distrib_of_nonneg (Nat.cast_nonneg' n) zero_le_one, one_mul]

section Submultiplicative

variable (hT : MeasurePreserving T μ μ) (hg : ∀ n, 0 < n → AEMeasurable (g n) μ)
  (hsub : ∀ m n, 0 < m → 0 < n → ∀ᵐ x ∂μ, g (m + n) x ≤ g m x * g n (T^[m] x))
  (h1 : ∫⁻ x, (ENNReal.log (g 1 x)).toENNReal ∂μ ≠ ∞)

include hT hg h1

/-- If `g (n + 1) ≤ g n * g 1 ∘ T^[n]` almost everywhere and the positive part of `log (g 1)` has
finite integral, then so has the positive part of every `log (g n)` with `n > 0`. -/
theorem lintegral_toENNReal_log_ne_top_of_submultiplicative
    (hsub : ∀ n, 0 < n → ∀ᵐ x ∂μ, g (n + 1) x ≤ g n x * g 1 (T^[n] x)) {n : ℕ} (hn : 0 < n) :
    ∫⁻ x, (ENNReal.log (g n x)).toENNReal ∂μ ≠ ∞ := by
  have hlog {n : ℕ} (hn : 0 < n) : AEMeasurable (fun x ↦ ENNReal.log (g n x)) μ :=
    ENNReal.measurable_log.comp_aemeasurable (hg n hn)
  induction n, hn using Nat.le_induction with
  | base => exact h1
  | succ n hn ih =>
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ih, h1⟩) ?_
    rw [← (hT.iterate n).lintegral_comp' (hlog one_pos).ereal_toENNReal,
      ← lintegral_add_left' (hlog hn).ereal_toENNReal]
    refine lintegral_mono_ae ((hsub n hn).mono fun x hx ↦ ?_)
    refine (EReal.toENNReal_le_toENNReal (ENNReal.log_monotone hx)).trans ?_
    rw [ENNReal.log_mul_add]
    exact EReal.toENNReal_add_le

include hsub

/-- **The averaged growth rate as a limit.** Let `T` preserve the measure `μ` and let `g` be a
submultiplicative process over `T`, that is, `g (m + n) ≤ g m * g n ∘ T^[m]` almost everywhere. If
the positive part of `log (g 1)` has finite integral, then `(1 / n) ∫ log (g n) dμ` converges in
`[-∞, ∞)` to the averaged growth rate of `g`. -/
theorem tendsto_averagedGrowthRate :
    Tendsto (fun n : ℕ ↦ erealIntegral μ (fun x ↦ ENNReal.log (g n x)) / n) atTop
      (𝓝 (averagedGrowthRate μ g)) := by
  have hfin {n : ℕ} (hn : 0 < n) :=
    lintegral_toENNReal_log_ne_top_of_submultiplicative hT hg h1
      (fun n hn ↦ hsub n 1 hn one_pos) hn
  have hlog {n : ℕ} (hn : 0 < n) : AEMeasurable (fun x ↦ ENNReal.log (g n x)) μ :=
    ENNReal.measurable_log.comp_aemeasurable (hg n hn)
  have htop {n : ℕ} (hn : 0 < n) : erealIntegral μ (fun x ↦ ENNReal.log (g n x)) ≠ ⊤ :=
    fun h ↦ hfin hn (erealIntegral_eq_top_iff.1 h).1
  refine tendsto_div_of_subadditive_ereal (htop one_pos) fun m n hm hn ↦ ?_
  have hcomp := erealIntegral_comp (hT.iterate m) (hlog hn)
  rw [← hcomp, ← erealIntegral_add (g := fun x ↦ ENNReal.log (g n (T^[m] x))) (hlog hm)
    ((hlog hn).comp_quasiMeasurePreserving (hT.iterate m).quasiMeasurePreserving)
    (.inl ⟨hlog hm, .inl (hfin hm)⟩) (.inr (hcomp.trans_ne (htop hn))) (.inl (htop hm))]
  refine erealIntegral_mono_ae ((hsub m n hm hn).mono fun x hx ↦ ?_)
  exact (ENNReal.log_monotone hx).trans_eq ENNReal.log_mul_add

/-- **Averaged growth rate along multiples.** For `m > 0`, the process `n ↦ g (n * m)`, which is
submultiplicative over `T^[m]`, has `m` times the averaged growth rate of `g`. -/
theorem averagedGrowthRate_mul {m : ℕ} (hm : 0 < m) :
    averagedGrowthRate μ (fun n ↦ g (n * m)) = m * averagedGrowthRate μ g := by
  have hlim := tendsto_averagedGrowthRate (g := fun n ↦ g (n * m)) (hT.iterate m)
    (fun n hn ↦ hg _ (Nat.mul_pos hn hm)) (fun a b ha hb ↦ by
      simpa only [← Function.iterate_mul, mul_comm m, add_mul] using
        hsub (a * m) (b * m) (Nat.mul_pos ha hm) (Nat.mul_pos hb hm))
    (lintegral_toENNReal_log_ne_top_of_submultiplicative hT hg h1
      (fun n hn ↦ hsub n 1 hn one_pos) (Nat.mul_pos one_pos hm))
  have hlim' := (tendsto_averagedGrowthRate hT hg hsub h1).comp (tendsto_id.atTop_mul_const' hm)
  have hm₀ : (m : EReal) ≠ 0 := by exact_mod_cast hm.ne'
  have hmul := EReal.Tendsto.const_mul (a := m) hlim'
    (.inl (EReal.natCast_ne_bot m)) (.inl (EReal.natCast_ne_top m))
  refine tendsto_nhds_unique hlim (hmul.congr fun n ↦ ?_)
  simp only [Function.comp_apply, id_eq]
  rw [EReal.natCast_mul, EReal.mul_div, mul_comm (m : EReal),
    EReal.mul_div_mul_cancel (EReal.natCast_ne_bot m) (EReal.natCast_ne_top m) hm₀]

end Submultiplicative

/-- The averaged growth rate is not `∞` if the positive part of `log (g 1)` has finite integral. -/
theorem averagedGrowthRate_lt_top (h1 : ∫⁻ x, (ENNReal.log (g 1 x)).toENNReal ∂μ ≠ ∞) :
    averagedGrowthRate μ g < ⊤ := by
  refine (averagedGrowthRate_le_div one_pos).trans_lt ?_
  rw [Nat.cast_one, div_one, lt_top_iff_ne_top]
  exact fun h ↦ h1 (erealIntegral_eq_top_iff.1 h).1

/-- If `(h n) ^ a ≤ (g n) ^ b` almost everywhere, then the averaged growth rates satisfy
`a * rate h ≤ b * rate g`. -/
theorem natCast_mul_averagedGrowthRate_le {a b : ℕ}
    (hle : ∀ n, 0 < n → ∀ᵐ x ∂μ, h n x ^ a ≤ g n x ^ b) :
    a * averagedGrowthRate μ h ≤ b * averagedGrowthRate μ g := by
  have hint {n : ℕ} (hn : 0 < n) : (a : EReal) * erealIntegral μ (fun x ↦ ENNReal.log (h n x)) ≤
      b * erealIntegral μ (fun x ↦ ENNReal.log (g n x)) := by
    rw [← EReal.coe_natCast, ← EReal.coe_natCast, ← erealIntegral_coe_mul_of_nonneg a.cast_nonneg,
      ← erealIntegral_coe_mul_of_nonneg b.cast_nonneg]
    refine erealIntegral_mono_ae ((hle n hn).mono fun x hx ↦ ?_)
    simpa only [ENNReal.log_pow, EReal.coe_natCast] using ENNReal.log_monotone hx
  rcases b.eq_zero_or_pos with rfl | hb
  · have h₁ := hint one_pos
    rw [Nat.cast_zero, zero_mul] at h₁ ⊢
    refine (mul_le_mul_of_nonneg_left (averagedGrowthRate_le_div one_pos)
      (Nat.cast_nonneg' a)).trans ?_
    rwa [Nat.cast_one, div_one]
  have hb₀ : (0 : EReal) < b := by exact_mod_cast hb
  rw [← EReal.div_le_iff_le_mul hb₀ (EReal.natCast_ne_top b)]
  refine le_iInf₂ fun n hn ↦ ?_
  have hn₀ : (0 : EReal) < n := by exact_mod_cast hn
  rw [EReal.div_le_iff_le_mul hb₀ (EReal.natCast_ne_top b), EReal.mul_div,
    EReal.le_div_iff_mul_le hn₀ (EReal.natCast_ne_top n), mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((EReal.le_div_iff_mul_le hn₀ (EReal.natCast_ne_top n)).1
    (averagedGrowthRate_le_div hn)) (Nat.cast_nonneg' a)).trans (hint hn)

/-- If `g n * h n ≤ (s n) ^ 2` almost everywhere, then the sum of the averaged growth rates of `g`
and `h` is at most twice that of `s`. -/
theorem averagedGrowthRate_add_le_two_mul (hg : ∀ n, 0 < n → AEMeasurable (g n) μ)
    (hh : ∀ n, 0 < n → AEMeasurable (h n) μ)
    (hle : ∀ n, 0 < n → ∀ᵐ x ∂μ, g n x * h n x ≤ s n x ^ 2) :
    averagedGrowthRate μ g + averagedGrowthRate μ h ≤ 2 * averagedGrowthRate μ s := by
  rw [← EReal.div_le_iff_le_mul two_pos (EReal.natCast_ne_top 2)]
  refine le_iInf₂ fun n hn ↦ ?_
  rw [EReal.div_le_iff_le_mul two_pos (EReal.natCast_ne_top 2), EReal.mul_div]
  refine (add_le_add (averagedGrowthRate_le_div hn) (averagedGrowthRate_le_div hn)).trans ?_
  rw [← EReal.add_div_of_nonneg_right (Nat.cast_nonneg' n)]
  refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n) ?_
  have hlog {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) : AEMeasurable (fun x ↦ ENNReal.log (f x)) μ :=
    ENNReal.measurable_log.comp_aemeasurable hf
  by_cases hgn : erealIntegral μ (fun x ↦ ENNReal.log (g n x)) = ⊥
  · simp [hgn]
  by_cases hhn : erealIntegral μ (fun x ↦ ENNReal.log (h n x)) = ⊥
  · simp [hhn]
  rw [← erealIntegral_add_of_ne_bot (hlog (hg n hn)) (hlog (hh n hn)) hgn hhn]
  refine le_of_le_of_eq (erealIntegral_mono_ae ((hle n hn).mono fun x hx ↦ ?_))
    (erealIntegral_coe_mul_of_nonneg (Nat.cast_nonneg 2) fun x ↦ ENNReal.log (s n x))
  simpa only [ENNReal.log_pow, ENNReal.log_mul_add, EReal.coe_natCast] using
    ENNReal.log_monotone hx

/-- **Growth rate of a quotient.** Let `h n = g n * s n` almost everywhere, where the logarithm of
`g n` has positive part of finite integral, and let the averages of `log (g n)` and
`log (h n)` converge to the averaged growth rates `a` and `b`. If `a ≠ -∞`, then the averages of
`log (s n)` converge to `b - a`. -/
theorem tendsto_erealIntegral_log_div_sub (hg : ∀ n, 0 < n → AEMeasurable (g n) μ)
    (hs : ∀ n, 0 < n → AEMeasurable (s n) μ)
    (hg₁ : ∀ n, 0 < n → ∫⁻ x, (ENNReal.log (g n x)).toENNReal ∂μ ≠ ∞)
    (hmul : ∀ n, 0 < n → ∀ᵐ x ∂μ, h n x = g n x * s n x)
    (hglim : Tendsto (fun n : ℕ ↦ erealIntegral μ (fun x ↦ ENNReal.log (g n x)) / n) atTop
      (𝓝 (averagedGrowthRate μ g)))
    (hhlim : Tendsto (fun n : ℕ ↦ erealIntegral μ (fun x ↦ ENNReal.log (h n x)) / n) atTop
      (𝓝 (averagedGrowthRate μ h))) (hbot : averagedGrowthRate μ g ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ erealIntegral μ (fun x ↦ ENNReal.log (s n x)) / n) atTop
      (𝓝 (averagedGrowthRate μ h - averagedGrowthRate μ g)) := by
  have htop := (averagedGrowthRate_lt_top (hg₁ 1 one_pos)).ne
  have hsub := (EReal.continuousAt_add (p := (averagedGrowthRate μ h, -averagedGrowthRate μ g))
    (.inr (by simpa using htop)) (.inr (by simpa using hbot))).tendsto.comp
      (hhlim.prodMk_nhds (continuous_neg.tendsto _ |>.comp hglim))
  refine hsub.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hlog {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) : AEMeasurable (fun x ↦ ENNReal.log (f x)) μ :=
    ENNReal.measurable_log.comp_aemeasurable hf
  have hgtop : erealIntegral μ (fun x ↦ ENNReal.log (g n x)) ≠ ⊤ :=
    fun h ↦ hg₁ n hn (erealIntegral_eq_top_iff.1 h).1
  have hgbot : erealIntegral μ (fun x ↦ ENNReal.log (g n x)) ≠ ⊥ := fun h ↦ hbot <| by
    refine le_bot_iff.1 ((averagedGrowthRate_le_div hn).trans_eq ?_)
    rw [h, EReal.bot_div_of_pos_ne_top (by exact_mod_cast hn) (EReal.natCast_ne_top n)]
  have hadd : erealIntegral μ (fun x ↦ ENNReal.log (h n x)) =
      erealIntegral μ (fun x ↦ ENNReal.log (g n x)) +
        erealIntegral μ (fun x ↦ ENNReal.log (s n x)) := by
    rw [← erealIntegral_add (hlog (hg n hn)) (hlog (hs n hn))
      (.inl ⟨hlog (hg n hn), .inl (hg₁ n hn)⟩) (.inl hgbot) (.inl hgtop)]
    exact erealIntegral_congr_ae ((hmul n hn).mono fun x hx ↦ by
      simp only [hx, ENNReal.log_mul_add])
  simp only [Function.comp_apply, hadd]
  lift erealIntegral μ (fun x ↦ ENNReal.log (g n x)) to ℝ using ⟨hgtop, hgbot⟩ with a
  rw [EReal.add_div_of_nonneg_right (Nat.cast_nonneg' n), ← EReal.coe_natCast, ← EReal.coe_div,
    add_comm (a := ((a / n : ℝ) : EReal)), add_assoc, ← EReal.coe_neg, ← EReal.coe_add,
    add_neg_cancel, EReal.coe_zero, add_zero]

/-! ### Kingman's theorem for processes that may vanish -/

section Kingman

variable [IsFiniteMeasure μ]

/-- The truncated logarithm `max (log (g n)) (-c n)`. -/
private noncomputable def truncLog (g : ℕ → Ω → ℝ≥0∞) (c n : ℕ) (x : Ω) : EReal :=
  max (ENNReal.log (g n x)) ((-(c * n) : ℝ) : EReal)

/-- The truncated logarithm is almost everywhere real and integrable. -/
private theorem truncLog_integrable {c n : ℕ} (hgn : AEMeasurable (g n) μ)
    (h₁ : ∫⁻ x, (ENNReal.log (g n x)).toENNReal ∂μ ≠ ∞) :
    (∀ᵐ x ∂μ, ((truncLog g c n x).toReal : EReal) = truncLog g c n x) ∧
      Integrable (fun x ↦ (truncLog g c n x).toReal) μ ∧
      erealIntegral μ (truncLog g c n) = ((∫ x, (truncLog g c n x).toReal ∂μ : ℝ) : EReal) := by
  have hm : AEMeasurable (truncLog g c n) μ :=
    (ENNReal.measurable_log.comp_aemeasurable hgn).sup_const _
  have hpos : ∫⁻ x, (truncLog g c n x).toENNReal ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top h₁ (lintegral_mono fun x ↦ ?_)
    rcases max_choice (ENNReal.log (g n x)) ((-(c * n) : ℝ) : EReal) with h | h
    · rw [truncLog, h]
    · rw [truncLog, h,
        EReal.toENNReal_of_nonpos (EReal.coe_nonpos.2 (neg_nonpos.2 (by positivity)))]
      exact zero_le
  have hbot : erealIntegral μ (truncLog g c n) ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot ?_ (erealIntegral_mono fun x ↦ le_max_right _ _)
    rw [erealIntegral_const, ← EReal.coe_mul]
    exact EReal.coe_ne_bot _
  have htop : erealIntegral μ (truncLog g c n) ≠ ⊤ :=
    fun h ↦ hpos (erealIntegral_eq_top_iff.1 h).1
  refine ⟨?_, integrable_toReal_of_erealIntegral_ne_bot_of_ne_top hm hbot htop,
    erealIntegral_eq_integral_toReal hm hbot htop⟩
  filter_upwards [ae_lt_top' hm.ereal_toENNReal hpos] with x hx
  exact EReal.coe_toReal (fun h ↦ by simp [h] at hx)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_max_right _ _))

/-- Kingman's theorem for the truncated logarithms. -/
private theorem exists_tendsto_truncLog (hT : MeasurePreserving T μ μ)
    (hg : ∀ n, 0 < n → AEMeasurable (g n) μ)
    (hsub : ∀ m n, 0 < m → 0 < n → ∀ᵐ x ∂μ, g (m + n) x ≤ g m x * g n (T^[m] x))
    (h1 : ∫⁻ x, (ENNReal.log (g 1 x)).toENNReal ∂μ ≠ ∞) (c : ℕ) :
    ∃ G : Ω → ℝ, Integrable G μ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ truncLog g c n x / n) atTop (𝓝 (G x))) ∧
      ((∫ x, G x ∂μ : ℝ) : EReal) =
        ⨅ (n : ℕ) (_ : 0 < n), erealIntegral μ (truncLog g c n) / n := by
  set f : ℕ → Ω → ℝ := fun n x ↦ (truncLog g c n x).toReal
  have hf (n : ℕ) (hn : 0 < n) := truncLog_integrable (c := c) (hg n hn)
    (lintegral_toENNReal_log_ne_top_of_submultiplicative hT hg h1
      (fun n hn ↦ hsub n 1 hn one_pos) hn)
  have hproc : IsSubadditiveProcess μ T f := by
    refine ⟨fun n hn ↦ (hf n hn).2.1.aestronglyMeasurable, fun m n hm hn ↦ ?_⟩
    filter_upwards [(hf _ (Nat.add_pos_left hm n)).1, (hf m hm).1,
      (hT.iterate m).quasiMeasurePreserving.ae (hf n hn).1, hsub m n hm hn] with x h₀ h₂ h₃ hx
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, h₀, h₂, h₃]
    refine max_le ?_ ?_
    · exact ((ENNReal.log_monotone hx).trans_eq ENNReal.log_mul_add).trans
        (add_le_add (le_max_left _ _) (le_max_left _ _))
    · refine le_of_eq_of_le ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
      rw [← EReal.coe_add]
      exact congrArg Real.toEReal (by push_cast; ring)
  have hγ : ⊥ < subadditiveRate μ f := by
    refine bot_lt_subadditiveRate_of_eventually_mul_le_integral (c := -(μ.real Set.univ * c))
      ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    rw [← EReal.coe_le_coe_iff, ← (hf n hn).2.2]
    refine le_of_eq_of_le ?_ (erealIntegral_mono fun x ↦ le_max_right _ _)
    rw [erealIntegral_const, ← EReal.coe_mul]
    congr 1
    ring
  obtain ⟨G, hG, -, hlim, -, hrate⟩ :=
    hproc.exists_tendsto_integral_abs_sub_and_integral_eq_subadditiveRate hT
      (fun n hn ↦ (hf n hn).2.1) hγ
  refine ⟨G, hG, ?_, hrate.trans ?_⟩
  · filter_upwards [hlim, ae_all_iff.2 fun n ↦ ae_all_iff.2 fun hn ↦ (hf n hn).1] with x hx hx'
    refine (EReal.tendsto_coe.2 hx).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    rw [EReal.coe_div, EReal.coe_natCast, hx' n hn]
  · rw [subadditiveRate_def]
    refine iInf_congr fun n ↦ iInf_congr fun hn ↦ ?_
    rw [EReal.coe_div, EReal.coe_natCast, (hf n hn).2.2]

/-- **Kingman's theorem for submultiplicative processes that may vanish.** Let `T` preserve a finite
measure and let `g` be a submultiplicative process over `T` such that the positive part of
`log (g 1)` has finite integral. Then `(1 / n) log (g n)` converges almost everywhere in
`[-∞, ∞)` to its upper limit, and the integral of the limit is the averaged growth rate of `g`,
which may be `-∞`. -/
theorem ae_tendsto_limsup_and_averagedGrowthRate_eq (hT : MeasurePreserving T μ μ)
    (hg : ∀ n, 0 < n → AEMeasurable (g n) μ)
    (hsub : ∀ m n, 0 < m → 0 < n → ∀ᵐ x ∂μ, g (m + n) x ≤ g m x * g n (T^[m] x))
    (h1 : ∫⁻ x, (ENNReal.log (g 1 x)).toENNReal ∂μ ≠ ∞) :
    (∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ ENNReal.log (g n x) / n) atTop
      (𝓝 (limsup (fun n : ℕ ↦ ENNReal.log (g n x) / n) atTop))) ∧
    averagedGrowthRate μ g =
      erealIntegral μ (fun x ↦ limsup (fun n : ℕ ↦ ENNReal.log (g n x) / n) atTop) := by
  choose G hG hlim hrate using exists_tendsto_truncLog hT hg hsub h1
  set χ : Ω → EReal := fun x ↦ limsup (fun n : ℕ ↦ ENNReal.log (g n x) / n) atTop
  have hχ : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ ENNReal.log (g n x) / n) atTop (𝓝 (χ x)) ∧
      ∀ c : ℕ, (G c x : EReal) = max (χ x) (-(c : ℝ) : ℝ) := by
    filter_upwards [ae_all_iff.2 hlim] with x hx
    refine EReal.tendsto_limsup_of_forall_tendsto_max fun c ↦
      (hx c).congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn₀ : (n : ℝ) ≠ 0 := by positivity
    rw [truncLog, (EReal.monotone_div_right_of_nonneg (Nat.cast_nonneg' n)).map_max,
      ← EReal.coe_natCast (n := n), ← EReal.coe_div, neg_div, mul_div_cancel_right₀ _ hn₀,
      EReal.coe_natCast]
  refine ⟨hχ.mono fun x hx ↦ hx.1, ?_⟩
  -- The integral of `χ` is the infimum of the integrals of its truncations.
  have hGm (c : ℕ) : AEMeasurable (fun x ↦ (G c x : EReal)) μ :=
    (hG c).aemeasurable.coe_real_ereal
  have hanti : ∀ᵐ x ∂μ, Antitone fun c ↦ (G c x : EReal) := hχ.mono fun x hx ↦ by
    simpa only [hx.2, mul_one] using EReal.antitone_max_neg_natCast_mul (χ x) zero_le_one
  have hinf : ∀ᵐ x ∂μ, χ x = ⨅ c, (G c x : EReal) := hχ.mono fun x hx ↦ by
    simpa only [hx.2, mul_one] using (EReal.iInf_max_neg_natCast_mul (χ x) one_pos).symm
  have hint : erealIntegral μ χ = ⨅ c, ((∫ x, G c x ∂μ : ℝ) : EReal) := by
    rw [erealIntegral_congr_ae hinf, erealIntegral_iInf hGm hanti
      (by simpa only [EReal.real_coe_toENNReal] using
        ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt (hG 0).hasFiniteIntegral).ne)]
    exact iInf_congr fun c ↦ erealIntegral_coe (hG c)
  refine le_antisymm ?_ (le_iInf₂ fun n hn ↦ ?_)
  · rw [hint]
    refine le_iInf fun c ↦ (hrate c).symm ▸ le_iInf₂ fun n hn ↦ ?_
    exact (averagedGrowthRate_le_div hn).trans (EReal.div_le_div_right_of_nonneg
      (Nat.cast_nonneg' n) (erealIntegral_mono fun x ↦ le_max_left _ _))
  · have hn₀ : (0 : EReal) < n := by exact_mod_cast hn
    have hrepr : erealIntegral μ (fun x ↦ ENNReal.log (g n x)) =
        ⨅ c, erealIntegral μ (truncLog g c n) := by
      have hfin := lintegral_toENNReal_log_ne_top_of_submultiplicative hT hg h1
        (fun n hn ↦ hsub n 1 hn one_pos) hn
      rw [← erealIntegral_iInf (g := fun c ↦ truncLog g c n)
        (fun c ↦ (ENNReal.measurable_log.comp_aemeasurable (hg n hn)).sup_const _)
        (ae_of_all _ fun x ↦ EReal.antitone_max_neg_natCast_mul _ n.cast_nonneg)
        (by simpa [truncLog, Monotone.map_max fun _ _ ↦ EReal.toENNReal_le_toENNReal] using hfin)]
      simp_rw [truncLog, EReal.iInf_max_neg_natCast_mul _ (Nat.cast_pos.2 hn)]
    rw [EReal.le_div_iff_mul_le hn₀ (EReal.natCast_ne_top n), hrepr]
    refine le_iInf fun c ↦ (EReal.le_div_iff_mul_le hn₀ (EReal.natCast_ne_top n)).1 ?_
    exact (hint.trans_le (iInf_le _ c)).trans ((hrate c).trans_le (iInf₂_le n hn))

end Kingman

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.NumberTheory.LSeries.HigherPole.Dirichlet
public import TauCeti.NumberTheory.LSeries.Summatory.Mellin
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.NumberTheory.LSeries.Convolution
import TauCeti.NumberTheory.LSeries.HigherPole.DivisorSum
import TauCeti.NumberTheory.LSeries.HigherPole.Perturbation
import TauCeti.NumberTheory.LSeries.Twist

/-!
# Checks of Delange's counting theorems

Write `S_c(X) = ∑_{1 ≤ n ≤ X} c n` for the summatory function
`TauCeti.summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X`, the form in which
Delange's counting theorem `TauCeti.HigherPoleTauberian.delangeDirichlet_positiveAbscissa` and
its perturbation theorems are stated. This file runs those theorems on explicit sequences whose
counts are known independently, and shows by explicit sequences that three of their hypotheses
cannot be dropped.

* The logarithmic counting function `t ↦ S_δ(eᵗ)` of `δ` (the sequence `1, 0, 0, …`) is `1` on
  `[0, ∞)`, so its Laplace transform exists exactly for `Re s > 0`, with value `1 / s`, while the
  series of `δ` converges everywhere. Hence the hypothesis `0 < s.re` of
  `TauCeti.hasLaplace_logSummatory` cannot be dropped.
* The constant sequence `1`, with series `ζ(s)`: `S(X) / X → 1`, in agreement with
  `S(X) = ⌊X⌋₊`.
* The identity sequence `n`, with series `ζ(s - 1)` and a simple pole at `2`:
  `S(X) / X ^ 2 → 1 / 2`, in agreement with `S(X) = ⌊X⌋₊ (⌊X⌋₊ + 1) / 2`. The constant is the
  leading coefficient `1` divided by the abscissa `2`.
* At abscissa `0` the counting theorem fails: the sequence `1 / n` has series `ζ(s + 1)`,
  convergent on `Re s > 0` with a simple pole at `0` and leading coefficient `1`, but its count is
  the harmonic sum, which tends to infinity.
* The divisor function `σ₀`: `S(X) / (X log X) → 1`. Adding `7` at `n = 1` (a finite change) or
  adding `(-1) ^ n` at every `n` (a change dominated by the constant sequence, whose series has a
  simple pole) keeps the limit.
* The strict inequality between the pole orders in
  `TauCeti.HigherPoleTauberian.tendsto_summatory_div_rpow_mul_log_pow_of_lowerPole` cannot be
  relaxed: for `c = b = 1` and `d = 2` the majorant `b` has the same simple pole as `c`, and the
  limit of `S(X) / X` moves from `1` to `2`.

## References

* H. Delange, *Généralisation du théorème de Ikehara*, Ann. Sci. École Norm. Sup. (3) **71**
  (1954), 213–242: Theorem III, §5.2.1, pp. 235–238.
* M. M. Wood, *Nonabelian Cohen–Lenstra moments*, Duke Math. J. **168** (2019), 377–427: §7,
  pp. 416–417, for the two perturbation steps.
-/

public section

open Filter Finset
open scoped Topology ArithmeticFunction.sigma ArithmeticFunction.zeta LSeries.notation

namespace TauCeti.HigherPoleTauberian.Examples

/-- The summatory function with the coefficient at `0` suppressed is the sum over `1, …, ⌊X⌋₊`. -/
private theorem summatory_ite_eq_sum_Icc (c : ℕ → ℝ) (X : ℝ) :
    summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X = ∑ n ∈ Icc 1 ⌊X⌋₊, c n := by
  rw [summatory_id_eq_sum_Icc (by simp)]
  exact sum_congr rfl fun n hn ↦ by grind

/-! ### The counting function of `δ` and the condition `0 < Re s` -/

/-- The logarithmic counting function `t ↦ S_δ(eᵗ)` of `δ` is `1` on `[0, ∞)`. -/
theorem logSummatory_delta_of_nonneg {t : ℝ} (ht : 0 ≤ t) : logSummatory δ t = 1 := by
  have h1 : 1 ≤ ⌊Real.exp t⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp ht)
  rw [logSummatory_eq_sum_Icc]
  simp [LSeries.delta, h1]

/-- The logarithmic counting function of `δ` has a Laplace transform at `s` exactly when
`0 < s.re`, and its value is then `1 / s`. -/
theorem hasLaplace_logSummatory_delta_iff {s z : ℂ} :
    HasLaplace (logSummatory δ) s z ↔ 0 < s.re ∧ z = s⁻¹ := by
  rw [hasLaplace_congr_Ioi (g := fun _ ↦ (1 : ℂ))
    (fun t ht ↦ logSummatory_delta_of_nonneg (Set.mem_Ioi.mp ht).le)]
  simp

/-- **`0 < s.re` cannot be dropped** from `TauCeti.hasLaplace_logSummatory`. The series of `δ`
converges at `s = 0` with sum `1`, but its logarithmic counting function, which is `1` on
`[0, ∞)`, has no Laplace transform at `0`. -/
theorem not_forall_hasLaplace_logSummatory :
    ¬ ∀ (a : ℕ → ℂ) (s F : ℂ), LSeriesHasSum a s F → HasLaplace (logSummatory a) s (F / s) := by
  intro h
  have hδ : LSeriesHasSum δ 0 1 :=
    ArithmeticFunction.one_eq_delta ▸ ArithmeticFunction.LSeriesHasSum_one 0
  simpa using hasLaplace_logSummatory_delta_iff.mp (h δ 0 1 hδ)

/-! ### The constant and identity sequences -/

/-- The count of the constant sequence `1` is `⌊X⌋₊`. -/
theorem summatory_one_eq_floor (X : ℝ) :
    summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else (1 : ℝ)) X = ⌊X⌋₊ := by
  simp [summatory_ite_eq_sum_Icc]

/-- Delange's counting theorem for the constant sequence `1`, whose series is `ζ(s)`, gives
`S(X) / X → 1`. -/
theorem tendsto_summatory_one_div :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else (1 : ℝ)) X / X)
      atTop (𝓝 1) := by
  have h := delangeDirichlet (c := fun _ ↦ (1 : ℝ)) (.of_forall fun _ ↦ zero_le_one)
    (fun s hs ↦ by simpa only [Complex.ofReal_one, Pi.one_def] using LSeriesHasSum_one hs)
    poleBoundary_riemannZeta
  simpa using h

/-- The count of the identity sequence `n` is `⌊X⌋₊ (⌊X⌋₊ + 1) / 2`. -/
theorem summatory_natCast_eq (X : ℝ) :
    summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else (n : ℝ)) X =
      ⌊X⌋₊ * (⌊X⌋₊ + 1) / 2 := by
  rw [summatory_ite_eq_sum_Icc]
  induction ⌊X⌋₊ with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- Delange's counting theorem at abscissa `2` for the identity sequence `n`, whose series
`ζ(s - 1)` has a simple pole at `2` with leading coefficient `1`, gives `S(X) / X ^ 2 → 1 / 2`:
the leading coefficient divided by the abscissa. -/
theorem tendsto_summatory_natCast_div_sq :
    Tendsto (fun X : ℝ ↦
      summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else (n : ℝ)) X / X ^ 2)
      atTop (𝓝 (1 / 2)) := by
  have hF (s : ℂ) (hs : 2 < s.re) :
      LSeriesHasSum (fun n ↦ ((n : ℝ) : ℂ)) s (riemannZeta (s - 1)) := by
    have hs' : 1 < (s - 1).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    simpa using (LSeries.LSeriesHasSum_mul_natCast_cpow_iff 1 1 s _).mpr (LSeriesHasSum_one hs')
  have hbd : PoleBoundary (fun s ↦ riemannZeta (s - 1)) 2 0 1 := by
    have h := poleBoundary_riemannZeta.comp_add_right (-1)
    norm_num [← sub_eq_add_neg] at h
    exact h
  have h := delangeDirichlet_positiveAbscissa two_pos (.of_forall fun n ↦ Nat.cast_nonneg n)
    hF hbd
  norm_num at h
  exact h

/-! ### Abscissa zero -/

/-- The count of `1 / n` is the harmonic sum, which tends to infinity. -/
theorem tendsto_summatory_inv_natCast_atTop :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else (n : ℝ)⁻¹) X)
      atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop 0] with X hX
  rw [summatory_ite_eq_sum_Icc]
  simpa [harmonic_eq_sum_Icc] using log_le_harmonic_floor X hX

/-- **`0 < a` cannot be dropped** from `delangeDirichlet_positiveAbscissa`. The sequence `1 / n` is
nonnegative, and its series converges to `ζ(s + 1)` on `Re s > 0`, with a simple pole at `0` and
leading coefficient `1`; but its count, the harmonic sum, divided by `X ^ 0 (log X) ^ 0 = 1` has no
finite limit. -/
theorem not_forall_exists_tendsto_summatory_of_abscissa_zero :
    ¬ ∀ (c : ℕ → ℝ) (F : ℂ → ℂ), (∀ n, 0 ≤ c n) →
      (∀ s : ℂ, 0 < s.re → LSeriesHasSum (fun n ↦ (c n : ℂ)) s (F s)) →
      PoleBoundary F 0 0 1 → ∃ C : ℝ,
        Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X /
          (X ^ (0 : ℝ) * Real.log X ^ 0)) atTop (𝓝 C) := by
  intro h
  have hF (s : ℂ) (hs : 0 < s.re) :
      LSeriesHasSum (fun n ↦ (((n : ℝ)⁻¹ : ℝ) : ℂ)) s (riemannZeta (s + 1)) := by
    have hs' : 1 < (s - -1).re := by
      rw [sub_neg_eq_add, Complex.add_re, Complex.one_re]
      linarith
    simpa [Complex.cpow_neg_one] using
      (LSeries.LSeriesHasSum_mul_natCast_cpow_iff 1 (-1) s _).mpr (LSeriesHasSum_one hs')
  have hbd : PoleBoundary (fun s ↦ riemannZeta (s + 1)) 0 0 1 := by
    simpa using poleBoundary_riemannZeta.comp_add_right 1
  obtain ⟨C, hC⟩ := h (fun n ↦ (n : ℝ)⁻¹) _ (fun n ↦ inv_nonneg.mpr n.cast_nonneg) hF hbd
  simp only [Real.rpow_zero, pow_zero, mul_one, div_one] at hC
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_summatory_inv_natCast_atTop C hC

/-! ### The divisor function and its perturbations -/

/-- The sums of the divisor function `σ₀` satisfy `S(X) / (X log X) → 1`. -/
theorem tendsto_summatory_sigma_zero_div :
    Tendsto (fun X : ℝ ↦
      summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else (σ 0 n : ℝ)) X / (X * Real.log X))
      atTop (𝓝 1) := by
  have hσ : (ζ ^ 2 : ArithmeticFunction ℕ) = σ 0 := by
    rw [sq]
    nth_rw 2 [← ArithmeticFunction.pow_zero_eq_zeta]
    exact ArithmeticFunction.zeta_mul_pow_eq_sigma
  have h := ArithmeticFunction.tendsto_sum_Ioc_zeta_pow_succ_div 1
  simp only [Nat.reduceAdd, hσ, pow_one, Nat.factorial_one, Nat.cast_one, inv_one] at h
  refine h.congr fun X ↦ ?_
  rw [summatory_ite_eq_sum_Icc, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

/-- **A finite change.** Adding `7` to the divisor function at `n = 1` keeps the limit of
`S(X) / (X log X)` equal to `1`. -/
theorem tendsto_summatory_sigma_zero_add_ite_div :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else (σ 0 n : ℝ) + if n = 1 then 7 else 0) X / (X * Real.log X))
      atTop (𝓝 1) := by
  have hcd : (fun n ↦ (σ 0 n : ℝ)) =ᶠ[cofinite] fun n ↦ (σ 0 n : ℝ) + if n = 1 then 7 else 0 := by
    filter_upwards [eventually_cofinite_ne 1] with n hn
    simp [hn]
  simpa using LSeries.tendsto_summatory_div_rpow_mul_log_pow_of_eventuallyEq (a := 1) (k := 1)
    (Or.inl one_pos) hcd (by simpa using tendsto_summatory_sigma_zero_div)

/-- **A change dominated by a lower-order pole.** Adding `(-1) ^ n` to the divisor function at
every `n` keeps the limit of `S(X) / (X log X)` equal to `1`: the change is bounded by the constant
sequence `1`, whose series `ζ(s)` has a simple pole, one order below the double pole of
`ζ(s) ^ 2`. -/
theorem tendsto_summatory_sigma_zero_add_neg_one_pow_div :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n)
      (fun n ↦ if n = 0 then 0 else (σ 0 n : ℝ) + (-1) ^ n) X / (X * Real.log X))
      atTop (𝓝 1) := by
  simpa using tendsto_summatory_div_rpow_mul_log_pow_of_lowerPole
    (c := fun n ↦ (σ 0 n : ℝ)) (d := fun n ↦ (σ 0 n : ℝ) + (-1) ^ n) (b := fun _ ↦ 1)
    (a := 1) (l := 0) (k := 1) one_pos zero_lt_one (fun n _ ↦ by simp)
    (fun s hs ↦ by simpa only [Complex.ofReal_one, Pi.one_def] using LSeriesHasSum_one hs)
    poleBoundary_riemannZeta (by simpa using tendsto_summatory_sigma_zero_div)

/-! ### Strictness of the pole orders in the perturbation theorem -/

/-- The constant sequence `2` satisfies `S(X) / X → 2`. -/
theorem tendsto_summatory_two_div :
    Tendsto (fun X : ℝ ↦ summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else (2 : ℝ)) X / X)
      atTop (𝓝 2) := by
  have h := tendsto_summatory_one_div.const_mul 2
  rw [mul_one] at h
  refine h.congr fun X ↦ ?_
  simp only [summatory_ite_eq_sum_Icc, sum_const, nsmul_eq_mul, mul_one]
  ring

/-- **The pole orders must differ** in `tendsto_summatory_div_rpow_mul_log_pow_of_lowerPole`.
For `c = b = 1` and `d = 2` at positive indices, `|d n - c n| ≤ b n`, and the majorant's series
`ζ(s)` has the same simple pole at `1` as the series of `c`; but `S_c(X) / X → 1` while
`S_d(X) / X → 2`. -/
theorem not_forall_tendsto_summatory_of_abs_sub_le_of_same_order :
    ¬ ∀ (c d b : ℕ → ℝ) (G : ℂ → ℂ) (C : ℝ), (∀ n > 0, |d n - c n| ≤ b n) →
      (∀ s : ℂ, 1 < s.re → LSeriesHasSum (fun n ↦ (b n : ℂ)) s (G s)) → PoleBoundary G 1 0 1 →
      Tendsto (fun X : ℝ ↦
        summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else c n) X / X) atTop (𝓝 C) →
      Tendsto (fun X : ℝ ↦
        summatory (fun n : ℕ ↦ n) (fun n ↦ if n = 0 then 0 else d n) X / X) atTop (𝓝 C) := by
  intro h
  have h2 := h (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) riemannZeta 1 (fun n _ ↦ by norm_num)
    (fun s hs ↦ by simpa only [Complex.ofReal_one, Pi.one_def] using LSeriesHasSum_one hs)
    poleBoundary_riemannZeta tendsto_summatory_one_div
  exact absurd (tendsto_nhds_unique h2 tendsto_summatory_two_div) (by norm_num)

end TauCeti.HigherPoleTauberian.Examples

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.Pincherle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.SpecificLimits.VanishingMultiplier

/-!
# Continued fractions from a backward recurrence

Let `a, b : ℕ → K` be 1-indexed coefficient sequences, and let `g : ℕ → K` satisfy
`g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)` for every `n`. Dividing by `g(n + 1)` gives
`g(n)/g(n + 1) = bₙ₊₁ + aₙ₊₂/(g(n + 1)/g(n + 2))`, so that formally
`a₁ g(1)/g(0) = a₁/(b₁ + a₂/(b₂ + ⋯))` is the value of `contFrac a b`. This is how the continued
fractions of Gauss for ratios of contiguous hypergeometric functions arise.

The recurrence for `g` is adjoint to the three-term recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)`
of the continuants: for every solution `y` the quantity `y(n + 1) g(n) + aₙ₊₁ y(n) g(n + 1)` does
not depend on `n` (`TauCeti.IsRecurrenceSolution.mul_add_mul_eq`). For the numerators and
denominators it has the values `a₁ g(1)` and `g(0)`. This gives the value of the continued fraction
in the three cases below. None needs the partial numerators to be nonzero, so a convergence theorem
and its terminating cases can be proved together.

## Main results

* `TauCeti.contFrac_convs_eq_of_partNum_eq_zero`: if `aₙ₊₂ = 0` and `g(0) ≠ 0`, the convergent of
  index `n + 1` is exactly `a₁ g(1)/g(0)`. Here the recurrence for `g` is needed only at the indices
  `k ≤ n`.
* `TauCeti.tendsto_convs_contFrac_of_backward`, `TauCeti.isMinimalSolution_of_backward`: over `ℝ`,
  if `g(0) ≠ 0` and eventually `g(n) > 0`, `aₙ ≤ 0` and `-aₙ₊₂ g(n + 2) ≤ ρ g(n)` with `ρ < 1`, the
  convergents tend to `a₁ g(1)/g(0)`, and the solution `(-1)ⁿ a₁ ⋯ aₙ g(n)` of the recurrence of
  the continuants (`TauCeti.isRecurrenceSolution_of_backward`) is minimal.
* `TauCeti.tendsto_convs_contFrac_of_backward_of_tendsto_div`: over a normed field, if `g(0) ≠ 0`
  and `bₙ₊₁ g(n + 1)/g(n) → 1`, the convergents tend to `a₁ g(1)/g(0)`.

## References

* W. B. Jones, W. J. Thron, *Continued Fractions: Analytic Theory and Applications*,
  Encyclopedia of Mathematics and its Applications 11, Addison-Wesley, 1980, Chapter 6.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

section Field

variable {K : Type*} [Field K] {a b g : ℕ → K}

/-- If `g` solves the backward recurrence `g(k) = bₖ₊₁ g(k + 1) + aₖ₊₂ g(k + 2)` for `k ≤ n`, the
denominators `Bₙ` of `contFrac a b` satisfy `Bₙ₊₁ g(n + 1) + aₙ₊₂ Bₙ g(n + 2) = g(0)`. -/
theorem contFrac_dens_mul_add_mul_eq {n : ℕ}
    (hg : ∀ k ≤ n, g k = b (k + 1) * g (k + 1) + a (k + 2) * g (k + 2)) :
    (contFrac a b).dens (n + 1) * g (n + 1) + a (n + 2) * (contFrac a b).dens n * g (n + 2) =
      g 0 := by
  simpa [contFrac_dens_eq] using
    (contFrac_contsAux_b_recurrence a b).mul_add_mul_eq fun k hk => hg k (Nat.le_of_lt_succ hk)

/-- If `g` solves the backward recurrence `g(k) = bₖ₊₁ g(k + 1) + aₖ₊₂ g(k + 2)` for `k ≤ n`, the
numerators `Aₙ` of `contFrac a b` satisfy `Aₙ₊₁ g(n + 1) + aₙ₊₂ Aₙ g(n + 2) = a₁ g(1)`. -/
theorem contFrac_nums_mul_add_mul_eq {n : ℕ}
    (hg : ∀ k ≤ n, g k = b (k + 1) * g (k + 1) + a (k + 2) * g (k + 2)) :
    (contFrac a b).nums (n + 1) * g (n + 1) + a (n + 2) * (contFrac a b).nums n * g (n + 2) =
      a 1 * g 1 := by
  simpa [contFrac_nums_eq] using
    (contFrac_contsAux_a_recurrence a b).mul_add_mul_eq fun k hk => hg k (Nat.le_of_lt_succ hk)

/-- **A terminating continued fraction, denominators.** If `aₙ₊₂ = 0`, then `Bₙ₊₁ g(n + 1) = g(0)`
for every `g` that solves the backward recurrence at the indices `k ≤ n`. -/
theorem contFrac_dens_mul_eq_of_partNum_eq_zero {n : ℕ}
    (hg : ∀ k ≤ n, g k = b (k + 1) * g (k + 1) + a (k + 2) * g (k + 2))
    (hn : a (n + 2) = 0) : (contFrac a b).dens (n + 1) * g (n + 1) = g 0 := by
  simpa [hn] using contFrac_dens_mul_add_mul_eq hg

/-- **A terminating continued fraction, numerators.** If `aₙ₊₂ = 0`, then `Aₙ₊₁ g(n + 1) = a₁ g(1)`
for every `g` that solves the backward recurrence at the indices `k ≤ n`. -/
theorem contFrac_nums_mul_eq_of_partNum_eq_zero {n : ℕ}
    (hg : ∀ k ≤ n, g k = b (k + 1) * g (k + 1) + a (k + 2) * g (k + 2))
    (hn : a (n + 2) = 0) : (contFrac a b).nums (n + 1) * g (n + 1) = a 1 * g 1 := by
  simpa [hn] using contFrac_nums_mul_add_mul_eq hg

/-- **The value of a terminating continued fraction.** If `aₙ₊₂ = 0`, the convergent of index
`n + 1` of `contFrac a b` is `a₁ g(1)/g(0)`, for every `g` that solves the backward recurrence at
the indices `k ≤ n` and has `g(0) ≠ 0`. -/
theorem contFrac_convs_eq_of_partNum_eq_zero {n : ℕ}
    (hg : ∀ k ≤ n, g k = b (k + 1) * g (k + 1) + a (k + 2) * g (k + 2))
    (hg0 : g 0 ≠ 0) (hn : a (n + 2) = 0) : (contFrac a b).convs (n + 1) = a 1 * g 1 / g 0 := by
  have hB := contFrac_dens_mul_eq_of_partNum_eq_zero hg hn
  rw [GenContFract.conv_eq_num_div_den, ← contFrac_nums_mul_eq_of_partNum_eq_zero hg hn, ← hB,
    mul_div_mul_right _ _ (right_ne_zero_of_mul (hB ▸ hg0))]

end Field

section Real

variable {a b g : ℕ → ℝ} {ρ : ℝ}

/-- If eventually `g(n) > 0`, `aₙ ≤ 0` and `-aₙ₊₂ g(n + 2) ≤ ρ g(n)`, then for large `n` the
multiplier `-aₙ₊₂ g(n + 2)/g(n)` of one step of the homogeneous form of the invariant
`TauCeti.contFrac_dens_mul_add_mul_eq` lies in `[0, ρ]`. This is stated without division, for the
products with `t g(n)`, `t ≥ 0`. -/
private theorem eventually_backward_step (hpos : ∀ᶠ n in atTop, 0 < g n)
    (ha : ∀ᶠ n in atTop, a n ≤ 0)
    (hle : ∀ᶠ n in atTop, -a (n + 2) * g (n + 2) ≤ ρ * g n) :
    ∀ᶠ n in atTop, 0 < g n ∧ ∀ t, 0 ≤ t →
      0 ≤ -a (n + 2) * t * g (n + 2) ∧ -a (n + 2) * t * g (n + 2) ≤ ρ * (t * g n) := by
  filter_upwards [hpos, (tendsto_add_atTop_nat 2).eventually hpos,
    (tendsto_add_atTop_nat 2).eventually ha, hle] with n h0 h2 h1 h
  exact ⟨h0, fun t ht => ⟨mul_nonneg (mul_nonneg (neg_nonneg.2 h1) ht) h2.le, by
    linarith [mul_le_mul_of_nonneg_left h ht]⟩⟩

/-- Let `Bₙ₊₁ g(n + 1) + aₙ₊₂ Bₙ g(n + 2) = c > 0` for all `n`. If eventually `g(n) > 0`, `aₙ ≤ 0`
and `-aₙ₊₂ g(n + 2) ≤ ρ g(n)` with a constant `ρ < 1`, then `Bₙ g(n)` is eventually at least `c/2`:
its negative part tends to `0`, because for large `n` each step adds `c` to a multiple of `Bₙ g(n)`
by a factor in `[0, ρ]`. -/
private theorem eventually_half_le_mul {B : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hB : ∀ n, B (n + 1) * g (n + 1) + a (n + 2) * B n * g (n + 2) = c)
    (hpos : ∀ᶠ n in atTop, 0 < g n) (ha : ∀ᶠ n in atTop, a n ≤ 0) (hρ : ρ < 1)
    (hle : ∀ᶠ n in atTop, -a (n + 2) * g (n + 2) ≤ ρ * g n) :
    ∀ᶠ n in atTop, c / 2 ≤ B n * g n := by
  have hneg : ∀ᶠ n in atTop, -(B (n + 1) * g (n + 1)) ≤ ρ * max (-(B n * g n)) 0 - c ∧
      0 ≤ ρ * max (-(B n * g n)) 0 := by
    filter_upwards [eventually_backward_step hpos ha hle] with n ⟨h0, h⟩
    have hB := hB n
    rcases le_total 0 (B n) with hBn | hBn
    · rw [max_eq_right (neg_nonpos.2 (mul_nonneg hBn h0.le))]
      constructor <;> linarith [(h _ hBn).1]
    · rw [max_eq_left (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hBn h0.le)), ← neg_mul]
      have := h _ (neg_nonneg.2 hBn)
      constructor <;> linarith
  have hN : Tendsto (fun n => ρ * max (-(B n * g n)) 0) atTop (𝓝 0) := by
    suffices h : Tendsto (fun n => max (-(B n * g n)) 0) atTop (𝓝 0) by
      simpa only [mul_zero] using h.const_mul ρ
    refine (summable_of_ratio_norm_eventually_le hρ ?_).tendsto_atTop_zero
    filter_upwards [hneg] with n hn
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hn.1]) hn.2
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [hneg.and (hN.eventually_lt_const (half_pos hc))] with n hn
  linarith [hn.1.1, hn.2]

/-- `tendsto_div_of_mul_add_mul_eq`, under the same eventual hypotheses, for `c > 0`: the error
`(d Bₙ - c Aₙ) g(n)` satisfies the homogeneous relation. -/
private theorem tendsto_div_of_mul_add_mul_eq_of_pos {A B : ℕ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hA : ∀ n, A (n + 1) * g (n + 1) + a (n + 2) * A n * g (n + 2) = d)
    (hB : ∀ n, B (n + 1) * g (n + 1) + a (n + 2) * B n * g (n + 2) = c)
    (hpos : ∀ᶠ n in atTop, 0 < g n) (ha : ∀ᶠ n in atTop, a n ≤ 0) (hρ : ρ < 1)
    (hle : ∀ᶠ n in atTop, -a (n + 2) * g (n + 2) ≤ ρ * g n) :
    (∀ᶠ n in atTop, B n ≠ 0) ∧ Tendsto (fun n => A n / B n) atTop (𝓝 (d / c)) := by
  have hBg := eventually_half_le_mul hc hB hpos ha hρ hle
  have hB0 : ∀ᶠ n in atTop, B n ≠ 0 := by
    filter_upwards [hBg] with n hn h
    rw [h, zero_mul] at hn
    linarith
  have hE : Tendsto (fun n => (d * B n - c * A n) * g n) atTop (𝓝 0) := by
    refine (summable_of_ratio_norm_eventually_le hρ ?_).tendsto_atTop_zero
    filter_upwards [eventually_backward_step hpos ha hle] with n ⟨h0, h⟩
    have e : (d * B (n + 1) - c * A (n + 1)) * g (n + 1) =
        (d * B n - c * A n) * (-a (n + 2) * 1 * g (n + 2)) := by
      linear_combination d * hB n - c * hA n
    have h1 := h 1 zero_le_one
    rw [Real.norm_eq_abs, Real.norm_eq_abs, e, abs_mul, abs_mul _ (g n),
      abs_of_nonneg h1.1, abs_of_pos h0]
    exact (mul_le_mul_of_nonneg_left h1.2 (abs_nonneg _)).trans_eq (by ring)
  refine ⟨hB0, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ =>
    norm_nonneg _) ?_ (by simpa only [abs_zero, mul_zero] using hE.abs.const_mul (c * (c / 2))⁻¹))⟩
  filter_upwards [hpos, hBg, hB0] with n h0 hn hBn
  have e : A n / B n - d / c = -((c * (B n * g n))⁻¹ * ((d * B n - c * A n) * g n)) := by
    field_simp
    ring
  rw [e, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (mul_pos hc ((half_pos hc).trans_le hn)))]
  exact mul_le_mul_of_nonneg_right (by gcongr) (abs_nonneg _)

/-- Let `Aₙ₊₁ g(n + 1) + aₙ₊₂ Aₙ g(n + 2) = d` and `Bₙ₊₁ g(n + 1) + aₙ₊₂ Bₙ g(n + 2) = c ≠ 0` for
all `n`. If eventually `g(n) > 0`, `aₙ ≤ 0` and `-aₙ₊₂ g(n + 2) ≤ ρ g(n)` with a constant `ρ < 1`,
then `Bₙ` is eventually nonzero and `Aₙ/Bₙ → d/c`. For `c < 0`, replace `A`, `B`, `d`, `c` by their
negatives. -/
private theorem tendsto_div_of_mul_add_mul_eq {A B : ℕ → ℝ} {c d : ℝ} (hc : c ≠ 0)
    (hA : ∀ n, A (n + 1) * g (n + 1) + a (n + 2) * A n * g (n + 2) = d)
    (hB : ∀ n, B (n + 1) * g (n + 1) + a (n + 2) * B n * g (n + 2) = c)
    (hpos : ∀ᶠ n in atTop, 0 < g n) (ha : ∀ᶠ n in atTop, a n ≤ 0) (hρ : ρ < 1)
    (hle : ∀ᶠ n in atTop, -a (n + 2) * g (n + 2) ≤ ρ * g n) :
    (∀ᶠ n in atTop, B n ≠ 0) ∧ Tendsto (fun n => A n / B n) atTop (𝓝 (d / c)) := by
  rcases hc.lt_or_gt with hc | hc
  · simpa using tendsto_div_of_mul_add_mul_eq_of_pos (A := fun n => -A n) (B := fun n => -B n)
      (d := -d) (neg_pos.2 hc) (fun n => by linear_combination -hA n)
      (fun n => by linear_combination -hB n) hpos ha hρ hle
  · exact tendsto_div_of_mul_add_mul_eq_of_pos hc hA hB hpos ha hρ hle

/-- **Convergence from an eventually positive solution of the backward recurrence.** Let
`g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)` for all `n`, with `g(0) ≠ 0`. If, for all large `n`,
`g(n) > 0`, `aₙ ≤ 0` and `-aₙ₊₂ g(n + 2) ≤ ρ g(n)` with a constant `ρ < 1`, then the denominators
of `contFrac a b` are eventually nonzero and its convergents tend to `a₁ g(1)/g(0)`. -/
theorem tendsto_convs_contFrac_of_backward
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) (hg0 : g 0 ≠ 0)
    (hpos : ∀ᶠ n in atTop, 0 < g n) (ha : ∀ᶠ n in atTop, a n ≤ 0) (hρ : ρ < 1)
    (hle : ∀ᶠ n in atTop, -a (n + 2) * g (n + 2) ≤ ρ * g n) :
    (∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0) ∧
      Tendsto (contFrac a b).convs atTop (𝓝 (a 1 * g 1 / g 0)) := by
  have hconvs : (contFrac a b).convs = fun n => (contFrac a b).nums n / (contFrac a b).dens n :=
    funext fun _ => GenContFract.conv_eq_num_div_den
  rw [hconvs]
  exact tendsto_div_of_mul_add_mul_eq hg0 (fun _ => contFrac_nums_mul_add_mul_eq fun k _ => hg k)
    (fun _ => contFrac_dens_mul_add_mul_eq fun k _ => hg k) hpos ha hρ hle

/-- Under the hypotheses of `TauCeti.tendsto_convs_contFrac_of_backward`, `(-1)ⁿ a₁ ⋯ aₙ g(n)` is a
minimal solution of the recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)`. -/
theorem isMinimalSolution_of_backward
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) (hg0 : g 0 ≠ 0)
    (hpos : ∀ᶠ n in atTop, 0 < g n) (ha : ∀ᶠ n in atTop, a n ≤ 0) (hρ : ρ < 1)
    (hle : ∀ᶠ n in atTop, -a (n + 2) * g (n + 2) ≤ ρ * g n) :
    IsMinimalSolution a b fun n => (-1) ^ n * (∏ j ∈ Finset.Icc 1 n, a j) * g n := by
  have h := tendsto_convs_contFrac_of_backward hg hg0 hpos ha hρ hle
  exact (isRecurrenceSolution_of_backward hg).isMinimalSolution_of_tendsto_convs
    (by simpa using hg0) h.1 (by simpa using h.2)

end Real

section NormedField

variable {K : Type*} [NormedField K] {a b g : ℕ → K}

/-- **Convergence from a slowly varying solution of the backward recurrence.** Let
`g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)` for all `n`, with `g(0) ≠ 0`. If `bₙ₊₁ g(n + 1)/g(n) → 1`,
the denominators of `contFrac a b` are eventually nonzero and its convergents tend to
`a₁ g(1)/g(0)`. In particular this holds if every `bₙ` is `1` and `g` has a nonzero limit. -/
theorem tendsto_convs_contFrac_of_backward_of_tendsto_div
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) (hg0 : g 0 ≠ 0)
    (hlim : Tendsto (fun n => b (n + 1) * g (n + 1) / g n) atTop (𝓝 1)) :
    (∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0) ∧
      Tendsto (contFrac a b).convs atTop (𝓝 (a 1 * g 1 / g 0)) := by
  -- By the convention `x / 0 = 0`, the limit `1` forces `g(n) ≠ 0` for large `n`.
  have hne : ∀ᶠ n in atTop, g n ≠ 0 :=
    (hlim.eventually_ne one_ne_zero).mono fun n hn h => hn (by rw [h, div_zero])
  have hr : Tendsto (fun n => a (n + 2) * g (n + 2) / g n) atTop (𝓝 0) := by
    have h := hlim.const_sub 1
    rw [sub_self] at h
    refine h.congr' (hne.mono fun n hn => ?_)
    rw [one_sub_div hn, div_left_inj₀ hn]
    linear_combination hg n
  -- The invariant is a recursion for `y(n) g(n)` with multiplier `aₙ₊₂ g(n + 2)/g(n)`.
  have key {y : ℕ → K} {d : K}
      (hy : ∀ n, y (n + 1) * g (n + 1) + a (n + 2) * y n * g (n + 2) = d) :
      Tendsto (fun n => y n * g n) atTop (𝓝 d) := by
    refine hr.tendsto_of_tendsto_add_smul (tendsto_const_nhds.congr' (hne.mono fun n hn => ?_))
    simp only [smul_eq_mul]
    rw [← hy n]
    field_simp
  have hA := key fun _ => contFrac_nums_mul_add_mul_eq fun k _ => hg k
  have hB := key fun _ => contFrac_dens_mul_add_mul_eq fun k _ => hg k
  refine ⟨(hB.eventually_ne hg0).mono fun n hn => left_ne_zero_of_mul hn,
    (hA.div hB hg0).congr' (hne.mono fun n hn => ?_)⟩
  rw [Pi.div_apply, mul_div_mul_right _ _ hn, GenContFract.conv_eq_num_div_den]

end NormedField

end TauCeti

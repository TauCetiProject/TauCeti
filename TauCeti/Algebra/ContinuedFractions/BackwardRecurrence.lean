/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.Pincherle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination

/-!
# Continued fractions from a backward recurrence

Let `a, b : ℕ → K` be 1-indexed coefficient sequences, and let `g : ℕ → K` satisfy
`g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)` for every `n`. Dividing by `g(n + 1)` gives
`g(n)/g(n + 1) = bₙ₊₁ + aₙ₊₂/(g(n + 1)/g(n + 2))`, so that formally
`a₁ g(1)/g(0) = a₁/(b₁ + a₂/(b₂ + ⋯))` is the value of `contFrac a b`. This is how the continued
fractions of Gauss for ratios of contiguous hypergeometric functions arise.

The recurrence for `g` is adjoint to the three-term recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)`
of the continuants: for every solution `y` the quantity `y(n + 1) g(n) + aₙ₊₁ y(n) g(n + 1)` does
not depend on `n`. For the numerators and denominators it has the values `a₁ g(1)` and `g(0)`.
This gives the value of the continued fraction in the two cases below. Neither needs the partial
numerators to be nonzero, so a convergence theorem and its terminating cases can be proved
together.

## Main results

* `TauCeti.IsRecurrenceSolution.mul_add_mul_eq`: the invariant.
* `TauCeti.contFrac_convs_eq_of_partNum_eq_zero`: if `aₙ₊₂ = 0` and `g(0) ≠ 0`, the convergent of
  index `n + 1` is exactly `a₁ g(1)/g(0)`.
* `TauCeti.isRecurrenceSolution_of_backward`: `(-1)ⁿ a₁ ⋯ aₙ g(n)` solves the recurrence of the
  continuants.
* `TauCeti.tendsto_convs_contFrac_of_backward`, `TauCeti.isMinimalSolution_of_backward`: over `ℝ`,
  if eventually `g(n) > 0`, `aₙ ≤ 0` and `-aₙ₊₂ g(n + 2) ≤ ρ g(n)` with `ρ < 1`, the convergents
  tend to `a₁ g(1)/g(0)`, and the solution `(-1)ⁿ a₁ ⋯ aₙ g(n)` is minimal.

## References

* W. B. Jones, W. J. Thron, *Continued Fractions: Analytic Theory and Applications*,
  Encyclopedia of Mathematics and its Applications 11, Addison-Wesley, 1980, Chapter 6.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

section CommRing

variable {K : Type*} [CommRing K] {a b g y : ℕ → K}

/-- If `y` solves `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`) and `g` solves the adjoint backward
recurrence `g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)`, then `y(n + 1) g(n) + aₙ₊₁ y(n) g(n + 1)` does
not depend on `n`. -/
theorem IsRecurrenceSolution.mul_add_mul_eq (hy : IsRecurrenceSolution a b y)
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) (n : ℕ) :
    y (n + 1) * g n + a (n + 1) * y n * g (n + 1) = y 1 * g 0 + a 1 * y 0 * g 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := hy.eq (Nat.le_add_left 1 n)
    rw [Nat.add_sub_cancel] at h
    linear_combination ih + g (n + 1) * h - y (n + 1) * hg n

/-- A solution `g` of the backward recurrence `g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)` gives the
solution `f(n) = (-1)ⁿ a₁ ⋯ aₙ g(n)` of `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`). -/
theorem isRecurrenceSolution_of_backward
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) :
    IsRecurrenceSolution a b fun n => (-1) ^ n * (∏ j ∈ Finset.Icc 1 n, a j) * g n := by
  refine isRecurrenceSolution_iff.2 fun n hn => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, Finset.prod_Icc_succ_top (Nat.le_add_left 1 _), pow_succ]
  linear_combination
    (-1) ^ (n + 1) * (∏ j ∈ Finset.Icc 1 n, a j) * a (n + 1) * hg n

end CommRing

section Field

variable {K : Type*} [Field K] {a b g : ℕ → K}

/-- If `g` solves the backward recurrence `g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)`, the denominators
`Bₙ` of `contFrac a b` satisfy `Bₙ₊₁ g(n + 1) + aₙ₊₂ Bₙ g(n + 2) = g(0)`. -/
theorem contFrac_dens_mul_add_mul_eq
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) (n : ℕ) :
    (contFrac a b).dens (n + 1) * g (n + 1) + a (n + 2) * (contFrac a b).dens n * g (n + 2) =
      g 0 := by
  simpa [contFrac_dens_eq] using
    (contFrac_contsAux_b_recurrence a b).mul_add_mul_eq hg (n + 1)

/-- If `g` solves the backward recurrence `g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)`, the numerators
`Aₙ` of `contFrac a b` satisfy `Aₙ₊₁ g(n + 1) + aₙ₊₂ Aₙ g(n + 2) = a₁ g(1)`. -/
theorem contFrac_nums_mul_add_mul_eq
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) (n : ℕ) :
    (contFrac a b).nums (n + 1) * g (n + 1) + a (n + 2) * (contFrac a b).nums n * g (n + 2) =
      a 1 * g 1 := by
  simpa [contFrac_nums_eq] using
    (contFrac_contsAux_a_recurrence a b).mul_add_mul_eq hg (n + 1)

/-- **A terminating continued fraction, denominators.** If `aₙ₊₂ = 0`, then `Bₙ₊₁ g(n + 1) = g(0)`
for every solution `g` of the backward recurrence. -/
theorem contFrac_dens_mul_eq_of_partNum_eq_zero
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) {n : ℕ}
    (hn : a (n + 2) = 0) : (contFrac a b).dens (n + 1) * g (n + 1) = g 0 := by
  simpa [hn] using contFrac_dens_mul_add_mul_eq hg n

/-- **The value of a terminating continued fraction.** If `aₙ₊₂ = 0`, the convergent of index
`n + 1` of `contFrac a b` is `a₁ g(1)/g(0)`, for every solution `g` of the backward recurrence
with `g(0) ≠ 0`. -/
theorem contFrac_convs_eq_of_partNum_eq_zero
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) (hg0 : g 0 ≠ 0) {n : ℕ}
    (hn : a (n + 2) = 0) : (contFrac a b).convs (n + 1) = a 1 * g 1 / g 0 := by
  have hB := contFrac_dens_mul_eq_of_partNum_eq_zero hg hn
  have hA : (contFrac a b).nums (n + 1) * g (n + 1) = a 1 * g 1 := by
    simpa [hn] using contFrac_nums_mul_add_mul_eq hg n
  rw [GenContFract.conv_eq_num_div_den, ← hA, ← hB,
    mul_div_mul_right _ _ (right_ne_zero_of_mul (hB ▸ hg0))]

end Field

section Real

/-- A real sequence with `|z(n + 1)| ≤ ρ |z(n)|` for all large `n`, where `ρ < 1`, tends to `0`. -/
private theorem tendsto_zero_of_eventually_abs_le {z : ℕ → ℝ} {ρ : ℝ} (hρ : ρ < 1)
    (hz : ∀ᶠ n in atTop, |z (n + 1)| ≤ ρ * |z n|) : Tendsto z atTop (𝓝 0) :=
  (summable_of_ratio_norm_eventually_le hρ hz).tendsto_atTop_zero

variable {a b g : ℕ → ℝ} {ρ : ℝ}

/-- For large `n`, multiplication by `-aₙ₊₂ g(n + 2)/g(n)`, which is one step of the homogeneous
form of the invariant `TauCeti.contFrac_dens_mul_add_mul_eq`, preserves the sign and contracts by
the factor `ρ`. -/
private theorem eventually_backward_step (hpos : ∀ᶠ n in atTop, 0 < g n)
    (ha : ∀ᶠ n in atTop, a n ≤ 0)
    (hle : ∀ᶠ n in atTop, -a (n + 2) * g (n + 2) ≤ ρ * g n) :
    ∀ᶠ n in atTop, 0 < g n ∧ ∀ t, 0 ≤ t →
      0 ≤ -a (n + 2) * t * g (n + 2) ∧ -a (n + 2) * t * g (n + 2) ≤ ρ * (t * g n) := by
  filter_upwards [hpos, (tendsto_add_atTop_nat 2).eventually hpos,
    (tendsto_add_atTop_nat 2).eventually ha, hle] with n h0 h2 h1 h
  exact ⟨h0, fun t ht => ⟨mul_nonneg (mul_nonneg (neg_nonneg.2 h1) ht) h2.le, by
    linarith [mul_le_mul_of_nonneg_left h ht]⟩⟩

/-- If `Bₙ₊₁ g(n + 1) + aₙ₊₂ Bₙ g(n + 2) = c > 0`, then `Bₙ g(n)` is eventually at least `c/2`:
its negative part tends to `0`, because each step adds `c` to a multiple of `Bₙ g(n)` by a factor
in `[0, ρ]`. -/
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
    refine tendsto_zero_of_eventually_abs_le hρ ?_
    filter_upwards [hneg] with n hn
    rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hn.1]) hn.2
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually
    (hneg.and (hN.eventually_lt_const (half_pos hc))), eventually_ge_atTop 1] with n hn h1
  rw [Nat.sub_add_cancel h1] at hn
  linarith [hn.1.1, hn.2]

/-- If `Aₙ₊₁ g(n + 1) + aₙ₊₂ Aₙ g(n + 2) = d` and `Bₙ₊₁ g(n + 1) + aₙ₊₂ Bₙ g(n + 2) = c > 0`, then
`Aₙ/Bₙ → d/c`: the error `(d Bₙ - c Aₙ) g(n)` satisfies the homogeneous relation. -/
private theorem tendsto_div_of_mul_add_mul_eq {A B : ℕ → ℝ} {c d : ℝ} (hc : 0 < c)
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
    refine tendsto_zero_of_eventually_abs_le hρ ?_
    filter_upwards [eventually_backward_step hpos ha hle] with n ⟨h0, h⟩
    have e : (d * B (n + 1) - c * A (n + 1)) * g (n + 1) =
        (d * B n - c * A n) * (-a (n + 2) * 1 * g (n + 2)) := by
      linear_combination d * hB n - c * hA n
    have h1 := h 1 zero_le_one
    rw [e, abs_mul, abs_mul _ (g n), abs_of_nonneg h1.1, abs_of_pos h0]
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

/-- **Convergence from an eventually positive solution of the backward recurrence.** Let
`g(n) = bₙ₊₁ g(n + 1) + aₙ₊₂ g(n + 2)` for all `n`, with `g(0) > 0`. If, for all large `n`,
`g(n) > 0`, `aₙ ≤ 0` and `-aₙ₊₂ g(n + 2) ≤ ρ g(n)` with a constant `ρ < 1`, then the denominators
of `contFrac a b` are eventually nonzero and its convergents tend to `a₁ g(1)/g(0)`. -/
theorem tendsto_convs_contFrac_of_backward
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) (hg0 : 0 < g 0)
    (hpos : ∀ᶠ n in atTop, 0 < g n) (ha : ∀ᶠ n in atTop, a n ≤ 0) (hρ : ρ < 1)
    (hle : ∀ᶠ n in atTop, -a (n + 2) * g (n + 2) ≤ ρ * g n) :
    (∀ᶠ n in atTop, (contFrac a b).dens n ≠ 0) ∧
      Tendsto (contFrac a b).convs atTop (𝓝 (a 1 * g 1 / g 0)) :=
  tendsto_div_of_mul_add_mul_eq hg0 (contFrac_nums_mul_add_mul_eq hg)
    (contFrac_dens_mul_add_mul_eq hg) hpos ha hρ hle

/-- Under the hypotheses of `TauCeti.tendsto_convs_contFrac_of_backward`, `(-1)ⁿ a₁ ⋯ aₙ g(n)` is a
minimal solution of the recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)`. -/
theorem isMinimalSolution_of_backward
    (hg : ∀ n, g n = b (n + 1) * g (n + 1) + a (n + 2) * g (n + 2)) (hg0 : 0 < g 0)
    (hpos : ∀ᶠ n in atTop, 0 < g n) (ha : ∀ᶠ n in atTop, a n ≤ 0) (hρ : ρ < 1)
    (hle : ∀ᶠ n in atTop, -a (n + 2) * g (n + 2) ≤ ρ * g n) :
    IsMinimalSolution a b fun n => (-1) ^ n * (∏ j ∈ Finset.Icc 1 n, a j) * g n := by
  have h := tendsto_convs_contFrac_of_backward hg hg0 hpos ha hρ hle
  exact (isRecurrenceSolution_of_backward hg).isMinimalSolution_of_tendsto_convs
    (by simpa using hg0.ne') h.1 (by simpa using h.2)

end Real

end TauCeti

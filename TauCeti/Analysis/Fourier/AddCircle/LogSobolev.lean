/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Fourier.AddCircle.Integral
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Weissler's logarithmic Sobolev inequality for trigonometric polynomials

Let `v = ∑ₙ cₙ eₙ` be a real trigonometric polynomial on the circle `AddCircle T`, with
normalized Haar measure. If `v ≥ 0`, then

`Ent (v²) ≤ 2 ∑ₙ |n| ‖cₙ‖²`,

where `Ent g = ∫ g log g - (∫ g) log (∫ g)`. The right side is twice the energy of `v` for the
generator of Poisson dilation, which multiplies the `n`-th Fourier coefficient by `|n|`. The
constant is sharp: for `v = 1 + ε cos (2π x / T)` both sides are `ε² + O(ε³)`.

## Main results

* `TauCeti.entropy_sq_le_two_mul_sum_abs_mul_norm_sq`: the inequality for a trigonometric
  polynomial written as `∑ n ∈ s, fourier n x • c n`.
* `TauCeti.entropy_sq_le_two_mul_tsum_abs_mul_norm_fourierCoeff_sq`: the same inequality for a
  continuous nonnegative function with finitely many nonzero Fourier coefficients, with the energy
  written as `∑' n, |n| ‖v̂ n‖²`.

## Implementation notes

Both sides are homogeneous of degree two. Write `λ² = ∫ v²`, `a = ∫ v`, `u = v - a`,
`S² = ∫ u² = ∑_{n ≠ 0} ‖cₙ‖²` and `Q² = ∑_{n ≠ 0} (|n| - 1) ‖cₙ‖²`, so that the energy is
`S² + Q²`. The scalar inequality `Real.sq_mul_log_sq_le`, rescaled by `λ`, bounds `Ent (v²)` by
`2 / (3 λ)` times `∫ (v - λ)² (v + 2λ) = 2 λ³ - 2 a³ + ∫ u³`. It remains to bound the third
moment of the mean-zero part: `|∫ u³| ≤ 3 S² Q`. Split `u = w + w'` into its positive- and
negative-frequency parts. The cubes `w³` and `w'³` have mean zero, and in `∫ w² w'` each
coefficient of `w'` at `-k` meets the at most `k - 1` pairs of positive frequencies summing to
`k`; Cauchy–Schwarz over those pairs gives `|∫ w² w'| ≤ (∑_{n > 0} ‖cₙ‖²) Q`, and symmetrically
for `∫ w w'²`. The final step is the polynomial identity
`4 λ (6 λ Q² - 6 S² Q + 6 λ S² - 4 λ³ + 4 a³) = 6 (2 λ Q - S²)² + 2 (λ - a)³ (λ + 3 a)` for
`S² = λ² - a²`, together with `0 ≤ a ≤ λ`, which is where `v ≥ 0` enters.

The argument does not use the symmetry `c₋ₙ = conj cₙ` of the coefficients of a real function.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the circle*,
  J. Funct. Anal. **37** (1980), 218–234 (the inequality).
* R. L. Frank and P. Ivanisvili, *The sharp log Sobolev inequality on finite cycles*,
  arXiv:2605.29035 (2026): the cubic majorant `Real.sq_mul_log_sq_le`.
* X. Xie and H. Zhang, *Sharp log-Sobolev inequalities on finite cyclic groups*,
  arXiv:2606.02847 (2026), Section 5: the reduction to a third-moment bound and the counting of
  frequency pairs, which this file follows.
-/

public section

open MeasureTheory Real Finset
open AddCircle (haarAddCircle)

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)]

/-- Parseval's identity for a real trigonometric polynomial. -/
private theorem integral_sq_eq_sum_norm_sq {u : AddCircle T → ℝ} (s : Finset ℤ) (c : ℤ → ℂ)
    (hu : ∀ x, (u x : ℂ) = ∑ n ∈ s, AddCircle.fourier n x • c n) :
    ∫ x, u x ^ 2 ∂(haarAddCircle (T := T)) = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  rw [← integral_norm_sq_sum_fourier_smul (T := T)]
  simp only [← hu, Complex.norm_real, norm_eq_abs, sq_abs]

/-- Pairs of frequencies of a single sign with sum `-k` are determined by their first entry, which
lies strictly between `0` and `-k`; so there are at most `|k| - 1` of them. -/
private theorem card_filter_add_add_eq_zero_le (A : Finset ℤ)
    (hA : ∀ i ∈ A, ∀ j ∈ A, 0 < i * j) {k : ℤ} (hk : k ≠ 0) :
    (((A ×ˢ A).filter fun p ↦ p.1 + p.2 + k = 0).card : ℝ) ≤ |(k : ℝ)| - 1 := by
  have hle : ((A ×ˢ A).filter fun p ↦ p.1 + p.2 + k = 0).card ≤
      (Ioo (min 0 (-k)) (max 0 (-k))).card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp ↦ ?_) (fun p hp q hq hpq ↦ ?_)
    · simp only [coe_filter, mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hpk⟩ := hp
      have := hA _ hp1 _ hp2
      simp only [coe_Ioo, Set.mem_Ioo, min_lt_iff, lt_max_iff]
      rcases lt_or_gt_of_ne (show p.1 ≠ 0 by rintro h; simp [h] at this) with h | h
      · have : p.2 < 0 := by nlinarith
        omega
      · have : 0 < p.2 := by nlinarith
        omega
    · obtain ⟨-, hpk⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨-, hqk⟩ := mem_filter.1 (mem_coe.1 hq)
      exact Prod.ext hpq (by omega)
  have habs : 1 ≤ |k| := Int.one_le_abs hk
  rw [Int.card_Ioo, max_sub_min_eq_abs'] at hle
  simp only [zero_sub, neg_neg] at hle
  have hcastZ : (((|k| - 1).toNat : ℕ) : ℤ) = |k| - 1 := Int.toNat_of_nonneg (by omega)
  have hcast : (((|k| - 1).toNat : ℕ) : ℝ) = |(k : ℝ)| - 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast hcastZ
  exact (Nat.cast_le.2 hle).trans hcast.le

/-- In `∫ w² w'` with `w` carried by frequencies of one sign, each frequency `k` of `w'` meets at
most `|k| - 1` pairs of frequencies of `w`, which gives this Cauchy–Schwarz bound. -/
private theorem norm_sum_sum_sum_ite_le (A C : Finset ℤ) (hA : ∀ i ∈ A, ∀ j ∈ A, 0 < i * j)
    (hC : ∀ k ∈ C, k ≠ 0) (α γ : ℤ → ℂ) :
    ‖∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ C, if i + j + k = 0 then α i * α j * γ k else 0‖ ≤
      (∑ i ∈ A, ‖α i‖ ^ 2) * √(∑ k ∈ C, (|(k : ℝ)| - 1) * ‖γ k‖ ^ 2) := by
  set g : ℤ → ℂ := fun m ↦ ∑ k ∈ C, if m + k = 0 then γ k else 0 with hg
  have hsum : (∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ C, if i + j + k = 0 then α i * α j * γ k else 0) =
      ∑ p ∈ A ×ˢ A, α p.1 * α p.2 * g (p.1 + p.2) := by
    rw [sum_product]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [hg, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  -- The coefficient `g m` is `γ (-m)` or zero, so its square norm is a sum of indicators.
  have hg2 (m : ℤ) : ‖g m‖ ^ 2 = ∑ k ∈ C, if m + k = 0 then ‖γ k‖ ^ 2 else 0 := by
    have hrw (k : ℤ) : (m + k = 0) ↔ (-m = k) := by omega
    simp only [hg, hrw, sum_ite_eq]
    split_ifs <;> simp
  have hpairs : ∑ p ∈ A ×ˢ A, ‖g (p.1 + p.2)‖ ^ 2 ≤
      ∑ k ∈ C, (|(k : ℝ)| - 1) * ‖γ k‖ ^ 2 := by
    simp_rw [hg2]
    rw [sum_comm]
    refine sum_le_sum fun k hk ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_filter_add_add_eq_zero_le A hA (hC k hk))
      (by positivity)
  have hαα : √(∑ p ∈ A ×ˢ A, (‖α p.1‖ * ‖α p.2‖) ^ 2) = ∑ i ∈ A, ‖α i‖ ^ 2 := by
    rw [sum_product]
    simp_rw [mul_pow, ← mul_sum, ← sum_mul, ← sq]
    exact sqrt_sq (sum_nonneg fun i _ ↦ by positivity)
  rw [hsum]
  calc ‖∑ p ∈ A ×ˢ A, α p.1 * α p.2 * g (p.1 + p.2)‖
      ≤ ∑ p ∈ A ×ˢ A, (‖α p.1‖ * ‖α p.2‖) * ‖g (p.1 + p.2)‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
        rw [norm_mul, norm_mul]
    _ ≤ √(∑ p ∈ A ×ˢ A, (‖α p.1‖ * ‖α p.2‖) ^ 2) *
          √(∑ p ∈ A ×ˢ A, ‖g (p.1 + p.2)‖ ^ 2) := sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ (∑ i ∈ A, ‖α i‖ ^ 2) * √(∑ k ∈ C, (|(k : ℝ)| - 1) * ‖γ k‖ ^ 2) := by
        rw [hαα]
        gcongr

/-- A frequency triple of a single sign never sums to zero. -/
private theorem sum_sum_sum_ite_eq_zero (A : Finset ℤ) (hA : ∀ i ∈ A, ∀ j ∈ A, 0 < i * j)
    (α : ℤ → ℂ) :
    (∑ i ∈ A, ∑ j ∈ A, ∑ k ∈ A, if i + j + k = 0 then α i * α j * α k else 0) = 0 := by
  refine sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ sum_eq_zero fun k hk ↦
    ite_eq_right_iff.2 fun h ↦ absurd h ?_
  have hij := hA i hi j hj
  have hik := hA i hi k hk
  rcases lt_or_gt_of_ne (show i ≠ 0 by rintro rfl; simp at hij) with h | h
  · have : j < 0 := by nlinarith
    have : k < 0 := by nlinarith
    omega
  · have : 0 < j := by nlinarith
    have : 0 < k := by nlinarith
    omega

/-- If `u = w + w'` with `w` and `w'` trigonometric polynomials over frequency sets of a single
sign each, the third moment of `u` consists of the two mixed terms `3 ∫ w² w'` and `3 ∫ w'² w`. -/
private theorem integral_pow_three_eq {u : AddCircle T → ℝ} (P N : Finset ℤ)
    (hP : ∀ i ∈ P, ∀ j ∈ P, 0 < i * j) (hN : ∀ i ∈ N, ∀ j ∈ N, 0 < i * j) (c : ℤ → ℂ)
    (hu : ∀ x, (u x : ℂ) = (∑ n ∈ P, AddCircle.fourier n x • c n) +
      ∑ n ∈ N, AddCircle.fourier n x • c n) :
    ((∫ x, u x ^ 3 ∂(haarAddCircle (T := T)) : ℝ) : ℂ) =
      3 * (∑ i ∈ P, ∑ j ∈ P, ∑ k ∈ N, if i + j + k = 0 then c i * c j * c k else 0) +
        3 * ∑ i ∈ N, ∑ j ∈ N, ∑ k ∈ P, if i + j + k = 0 then c i * c j * c k else 0 := by
  set w : AddCircle T → ℂ := fun x ↦ ∑ n ∈ P, AddCircle.fourier n x • c n
  set w' : AddCircle T → ℂ := fun x ↦ ∑ n ∈ N, AddCircle.fourier n x • c n
  have hcw : Continuous w := continuous_sum_fourier_smul _ _
  have hcw' : Continuous w' := continuous_sum_fourier_smul _ _
  have hint {f : AddCircle T → ℂ} (hf : Continuous f) : Integrable f haarAddCircle :=
    hf.integrable_of_compactSpace
  have hcube : ((∫ x, u x ^ 3 ∂haarAddCircle : ℝ) : ℂ) =
      (∫ x, w x * w x * w x ∂haarAddCircle) + 3 * ∫ x, w x * w x * w' x ∂haarAddCircle +
        3 * (∫ x, w' x * w' x * w x ∂haarAddCircle) +
          ∫ x, w' x * w' x * w' x ∂haarAddCircle := by
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint (by fun_prop)) (hint (by fun_prop)),
      ← integral_add (by exact hint (by fun_prop)) (hint (by fun_prop)),
      ← integral_add (by exact hint (by fun_prop)) (hint (by fun_prop))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.ofReal_pow, hu]
    ring
  rw [hcube, integral_sum_fourier_smul_mul_mul, integral_sum_fourier_smul_mul_mul,
    integral_sum_fourier_smul_mul_mul, integral_sum_fourier_smul_mul_mul,
    sum_sum_sum_ite_eq_zero P hP, sum_sum_sum_ite_eq_zero N hN, zero_add, add_zero]

/-- **Third-moment bound.** A real trigonometric polynomial `u` without constant term satisfies
`|∫ u³| ≤ 3 S² Q` with `S² = ∑ ‖cₙ‖²` and `Q² = ∑ (|n| - 1) ‖cₙ‖²`. -/
private theorem abs_integral_pow_three_le {u : AddCircle T → ℝ} (s : Finset ℤ) (c : ℤ → ℂ)
    (hs : ∀ n ∈ s, n ≠ 0) (hu : ∀ x, (u x : ℂ) = ∑ n ∈ s, AddCircle.fourier n x • c n) :
    |∫ x, u x ^ 3 ∂(haarAddCircle (T := T))| ≤
      3 * (∑ n ∈ s, ‖c n‖ ^ 2) * √(∑ n ∈ s, (|(n : ℝ)| - 1) * ‖c n‖ ^ 2) := by
  set P := s.filter (0 < ·)
  set N := s.filter (¬ 0 < ·)
  have hP : ∀ i ∈ P, ∀ j ∈ P, 0 < i * j := fun i hi j hj ↦
    mul_pos (mem_filter.1 hi).2 (mem_filter.1 hj).2
  have hNneg : ∀ i ∈ N, i < 0 := fun i hi ↦ by
    have := hs i (mem_filter.1 hi).1
    have := (mem_filter.1 hi).2
    omega
  have hN : ∀ i ∈ N, ∀ j ∈ N, 0 < i * j := fun i hi j hj ↦
    mul_pos_of_neg_of_neg (hNneg i hi) (hNneg j hj)
  have hPne : ∀ k ∈ P, k ≠ 0 := fun k hk ↦ (mem_filter.1 hk).2.ne'
  have hNne : ∀ k ∈ N, k ≠ 0 := fun k hk ↦ (hNneg k hk).ne
  have hsplit (x : AddCircle T) : (u x : ℂ) = (∑ n ∈ P, AddCircle.fourier n x • c n) +
      ∑ n ∈ N, AddCircle.fourier n x • c n := by
    rw [hu, ← sum_filter_add_sum_filter_not s (0 < ·)]
  have hcube := integral_pow_three_eq P N hP hN c hsplit
  have h1 := norm_sum_sum_sum_ite_le P N hP hNne c c
  have h2 := norm_sum_sum_sum_ite_le N P hN hPne c c
  set AP := ∑ n ∈ P, ‖c n‖ ^ 2
  set AN := ∑ n ∈ N, ‖c n‖ ^ 2
  set QP := ∑ n ∈ P, (|(n : ℝ)| - 1) * ‖c n‖ ^ 2
  set QN := ∑ n ∈ N, (|(n : ℝ)| - 1) * ‖c n‖ ^ 2
  have hw (n : ℤ) (hn : n ∈ s) : 0 ≤ (|(n : ℝ)| - 1) * ‖c n‖ ^ 2 := by
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (hs n hn)
    exact mul_nonneg (by linarith) (by positivity)
  have hQP : 0 ≤ QP := sum_nonneg fun n hn ↦ hw n (mem_filter.1 hn).1
  have hQN : 0 ≤ QN := sum_nonneg fun n hn ↦ hw n (mem_filter.1 hn).1
  have hA : ∑ n ∈ s, ‖c n‖ ^ 2 = AP + AN := (sum_filter_add_sum_filter_not s _ _).symm
  have hQ : ∑ n ∈ s, (|(n : ℝ)| - 1) * ‖c n‖ ^ 2 = QP + QN :=
    (sum_filter_add_sum_filter_not s _ _).symm
  have hsQP : √QP ≤ √(QP + QN) := sqrt_le_sqrt (by linarith)
  have hsQN : √QN ≤ √(QP + QN) := sqrt_le_sqrt (by linarith)
  have hAP : 0 ≤ AP := sum_nonneg fun _ _ ↦ by positivity
  have hAN : 0 ≤ AN := sum_nonneg fun _ _ ↦ by positivity
  rw [← norm_eq_abs, ← Complex.norm_real, hcube, hA, hQ]
  calc _ ≤ 3 * ‖∑ i ∈ P, ∑ j ∈ P, ∑ k ∈ N, if i + j + k = 0 then c i * c j * c k else 0‖ +
        3 * ‖∑ i ∈ N, ∑ j ∈ N, ∑ k ∈ P, if i + j + k = 0 then c i * c j * c k else 0‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        norm_num
    _ ≤ 3 * (AP * √QN) + 3 * (AN * √QP) := by gcongr
    _ ≤ 3 * (AP + AN) * √(QP + QN) := by
        have h1 := mul_le_mul_of_nonneg_left hsQN hAP
        have h2 := mul_le_mul_of_nonneg_left hsQP hAN
        nlinarith

/-- The final polynomial inequality of the argument: with `S = λ² - a²`, `0 ≤ a ≤ λ` and
`m ≤ 3 S Q`, the cubic bound `2 / (3 λ) (2 λ³ - 2 a³ + m)` is at most `2 (S + Q²)`. -/
private theorem two_div_mul_le {l a S Q m : ℝ} (hl : 0 < l) (ha : 0 ≤ a) (hal : a ≤ l)
    (hS : S = l ^ 2 - a ^ 2) (hm : m ≤ 3 * S * Q) :
    2 / (3 * l) * (2 * l ^ 3 - 2 * a ^ 3 + m) ≤ 2 * (S + Q ^ 2) := by
  have key : 4 * l * (6 * l * Q ^ 2 - 6 * S * Q + 6 * l * S - 4 * l ^ 3 + 4 * a ^ 3) =
      6 * (2 * l * Q - S) ^ 2 + 2 * ((l - a) ^ 3 * (l + 3 * a)) := by
    subst hS
    ring
  have hX : 0 ≤ 6 * l * Q ^ 2 - 6 * S * Q + 6 * l * S - 4 * l ^ 3 + 4 * a ^ 3 := by
    have h : 0 ≤ 4 * l * (6 * l * Q ^ 2 - 6 * S * Q + 6 * l * S - 4 * l ^ 3 + 4 * a ^ 3) := by
      rw [key]
      have : 0 ≤ l - a := by linarith
      positivity
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- The rescaled pointwise inequality: for `t ≥ 0` and `λ > 0`,
`t² log t² - t² log λ² ≤ 2 / (3 λ) (t - λ)² (t + 2λ) + t² - λ²`. -/
private theorem sq_mul_log_sq_sub_le {t l : ℝ} (ht : 0 ≤ t) (hl : 0 < l) :
    t ^ 2 * log (t ^ 2) - t ^ 2 * log (l ^ 2) ≤
      2 / (3 * l) * ((t - l) ^ 2 * (t + 2 * l)) + (t ^ 2 - l ^ 2) := by
  rcases ht.eq_or_lt with rfl | ht
  · have : 0 ≤ 2 / (3 * l) * ((0 - l) ^ 2 * (0 + 2 * l)) - l ^ 2 := by
      field_simp
      nlinarith [sq_nonneg l]
    simpa [sub_eq_add_neg] using this
  have h := sq_mul_log_sq_le (div_nonneg ht.le hl.le)
  have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg l)
  have hlhs : l ^ 2 * ((t / l) ^ 2 * log ((t / l) ^ 2)) =
      t ^ 2 * log (t ^ 2) - t ^ 2 * log (l ^ 2) := by
    rw [div_pow, log_div (by positivity) (by positivity)]
    field_simp
  have hrhs : l ^ 2 * (2 / 3 * (t / l - 1) ^ 2 * (t / l + 2) + ((t / l) ^ 2 - 1)) =
      2 / (3 * l) * ((t - l) ^ 2 * (t + 2 * l)) + (t ^ 2 - l ^ 2) := by
    field_simp
  linarith

/-- The second and third moments of `v` in terms of its mean `a` and the moments of `v - a`. -/
private theorem integral_sq_eq_and_integral_pow_three_eq {v : AddCircle T → ℝ}
    (hvc : Continuous v) :
    ∫ x, v x ^ 2 ∂(haarAddCircle (T := T)) = (∫ x, v x ∂haarAddCircle) ^ 2 +
        ∫ x, (v x - ∫ y, v y ∂haarAddCircle) ^ 2 ∂haarAddCircle ∧
      ∫ x, v x ^ 3 ∂(haarAddCircle (T := T)) = (∫ x, v x ∂haarAddCircle) ^ 3 +
        3 * (∫ x, v x ∂haarAddCircle) *
          (∫ x, (v x - ∫ y, v y ∂haarAddCircle) ^ 2 ∂haarAddCircle) +
        ∫ x, (v x - ∫ y, v y ∂haarAddCircle) ^ 3 ∂haarAddCircle := by
  set a := ∫ x, v x ∂(haarAddCircle (T := T))
  have hI {f : AddCircle T → ℝ} (hf : Continuous f) : Integrable f haarAddCircle :=
    hf.integrable_of_compactSpace
  have hu0 : ∫ x, (v x - a) ∂haarAddCircle = 0 := by
    rw [integral_sub (hI hvc) (integrable_const a), integral_const, probReal_univ, one_smul,
      sub_self]
  have h2 : (fun x ↦ v x ^ 2) = fun x ↦ (a ^ 2 + 2 * a * (v x - a)) + (v x - a) ^ 2 := by
    funext x
    ring
  have h3 : (fun x ↦ v x ^ 3) = fun x ↦
      ((a ^ 3 + 3 * a ^ 2 * (v x - a)) + 3 * a * (v x - a) ^ 2) + (v x - a) ^ 3 := by
    funext x
    ring
  constructor
  · rw [h2, integral_add (hI (by fun_prop)) (hI (by fun_prop)),
      integral_add (integrable_const _) (hI (by fun_prop)), integral_const, integral_const_mul,
      hu0]
    simp
  · rw [h3, integral_add (hI (by fun_prop)) (hI (by fun_prop)),
      integral_add (hI (by fun_prop)) (hI (by fun_prop)),
      integral_add (integrable_const _) (hI (by fun_prop)), integral_const, integral_const_mul,
      integral_const_mul, hu0]
    simp

/-- **Reduction to a third-moment bound.** Let `v ≥ 0` be continuous on the circle with mean
`a`, and put `S = ∫ (v - a)²`. If `|∫ (v - a)³| ≤ 3 S Q`, then
`Ent (v²) ≤ 2 (S + Q²)`. -/
private theorem entropy_sq_le_of_abs_integral_pow_three_le {v : AddCircle T → ℝ}
    (hvc : Continuous v) (hv0 : ∀ x, 0 ≤ v x) {Q : ℝ}
    (hm : |∫ x, (v x - ∫ y, v y ∂haarAddCircle) ^ 3 ∂(haarAddCircle (T := T))| ≤
      3 * (∫ x, (v x - ∫ y, v y ∂haarAddCircle) ^ 2 ∂haarAddCircle) * Q) :
    haarAddCircle.entropy (fun x ↦ v x ^ 2) ≤
      2 * ((∫ x, (v x - ∫ y, v y ∂(haarAddCircle (T := T))) ^ 2 ∂haarAddCircle) + Q ^ 2) := by
  set μ : Measure (AddCircle T) := haarAddCircle
  have hI {f : AddCircle T → ℝ} (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_compactSpace
  obtain ⟨hN, hM3⟩ := integral_sq_eq_and_integral_pow_three_eq hvc
  set a := ∫ x, v x ∂μ with ha_def
  set S := ∫ x, (v x - a) ^ 2 ∂μ
  set m := ∫ x, (v x - a) ^ 3 ∂μ
  have ha0 : 0 ≤ a := integral_nonneg hv0
  have hS : 0 ≤ S := integral_nonneg fun x ↦ sq_nonneg _
  have hQS : 0 ≤ S + Q ^ 2 := by positivity
  rw [Measure.entropy_def, hN]
  rcases (add_nonneg (sq_nonneg a) hS).eq_or_lt with h0 | hpos
  · -- If `∫ v² = 0`, then `v² = 0` almost everywhere and the entropy vanishes.
    have hae : (fun x ↦ v x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (v x)) (hI (by fun_prop))).1
        (hN.trans h0.symm)
    have h1 : μ.entropy (fun x ↦ v x ^ 2) = 0 :=
      (Measure.entropy_congr_ae μ hae).trans (Measure.entropy_zero μ)
    rw [Measure.entropy_def, hN, ← h0, zero_mul, sub_zero] at h1
    rw [← h0, zero_mul, sub_zero, h1]
    exact mul_nonneg zero_le_two hQS
  set l := √(a ^ 2 + S)
  have hl : 0 < l := sqrt_pos.2 hpos
  have hl2 : l ^ 2 = a ^ 2 + S := sq_sqrt hpos.le
  have hal : a ≤ l := by nlinarith
  -- Integrate the rescaled pointwise inequality.
  have hcl : Continuous fun x ↦ v x ^ 2 * log (v x ^ 2) :=
    Real.continuous_mul_log.comp (hvc.pow 2)
  have hint := integral_mono
    (f := fun x ↦ v x ^ 2 * log (v x ^ 2) - v x ^ 2 * log (l ^ 2))
    (g := fun x ↦ 2 / (3 * l) * ((v x - l) ^ 2 * (v x + 2 * l)) + (v x ^ 2 - l ^ 2))
    (hI (hcl.sub ((hvc.pow 2).mul continuous_const))) (hI (by fun_prop))
    fun x ↦ sq_mul_log_sq_sub_le (hv0 x) hl
  have hpoly : (fun x ↦ 2 / (3 * l) * ((v x - l) ^ 2 * (v x + 2 * l)) + (v x ^ 2 - l ^ 2)) =
      fun x ↦ (2 / (3 * l) * (v x ^ 3 - 3 * l ^ 2 * v x + 2 * l ^ 3) + v x ^ 2) - l ^ 2 := by
    funext x
    ring
  rw [integral_sub (hI hcl) (hI (by fun_prop)), integral_mul_const, hN, ← hl2, hpoly,
    integral_sub (hI (by fun_prop)) (integrable_const _),
    integral_add (hI (by fun_prop)) (hI (by fun_prop)), integral_const_mul,
    integral_add (hI (by fun_prop)) (integrable_const _),
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), integral_const_mul, hM3, hN,
    integral_const, integral_const] at hint
  simp only [probReal_univ, one_smul, ← ha_def] at hint
  rw [← hl2]
  refine hint.trans (le_of_eq_of_le (by rw [hl2]; ring) (two_div_mul_le hl ha0 hal
    (S := S) (Q := Q) (m := m) (by linarith) ((le_abs_self m).trans hm)))

/-- **Weissler's logarithmic Sobolev inequality** for trigonometric polynomials. If the
nonnegative function `v` on the circle is the trigonometric polynomial `∑ n ∈ s, cₙ eₙ`, then
`Ent (v²) ≤ 2 ∑ n ∈ s, |n| ‖cₙ‖²` for normalized Haar measure. -/
theorem entropy_sq_le_two_mul_sum_abs_mul_norm_sq {v : AddCircle T → ℝ} (s : Finset ℤ)
    (c : ℤ → ℂ) (hv : ∀ x, (v x : ℂ) = ∑ n ∈ s, AddCircle.fourier n x • c n)
    (hv0 : ∀ x, 0 ≤ v x) :
    haarAddCircle.entropy (fun x ↦ v x ^ 2) ≤ 2 * ∑ n ∈ s, |(n : ℝ)| * ‖c n‖ ^ 2 := by
  have hvc : Continuous v := by
    have : v = fun x ↦ (∑ n ∈ s, AddCircle.fourier n x • c n).re := funext fun x ↦ by
      rw [← hv, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp (continuous_sum_fourier_smul s c)
  set a := ∫ x, v x ∂(haarAddCircle (T := T)) with ha_def
  set s' := s.filter (· ≠ 0)
  -- The mean `a` is the zeroth coefficient, and `v - a` is the trigonometric polynomial over the
  -- nonzero frequencies.
  have ha : (a : ℂ) = ∑ n ∈ s.filter (¬ · ≠ 0), c n := by
    rw [ha_def, ← integral_complex_ofReal]
    simp_rw [hv]
    rw [integral_finsetSum s (f := fun n x ↦ AddCircle.fourier n x • c n) fun n _ ↦
      ((AddCircle.fourier n).continuous.smul continuous_const).integrable_of_compactSpace,
      sum_filter]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [integral_smul_const, integral_fourier]
    split_ifs <;> simp_all
  have hu (x : AddCircle T) : ((v x - a : ℝ) : ℂ) = ∑ n ∈ s', AddCircle.fourier n x • c n := by
    rw [Complex.ofReal_sub, hv, ha, ← sum_filter_add_sum_filter_not s (· ≠ 0), add_sub_assoc,
      sub_eq_zero.2, add_zero]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [not_ne_iff.1 (mem_filter.1 hn).2, AddCircle.fourier_zero, one_smul]
  have hs' : ∀ n ∈ s', n ≠ 0 := fun n hn ↦ (mem_filter.1 hn).2
  have hQ2 : 0 ≤ ∑ n ∈ s', (|(n : ℝ)| - 1) * ‖c n‖ ^ 2 := sum_nonneg fun n hn ↦ by
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (hs' n hn)
    exact mul_nonneg (by linarith) (by positivity)
  have hS2 := integral_sq_eq_sum_norm_sq s' c hu
  have hm := abs_integral_pow_three_le s' c hs' hu
  rw [← hS2] at hm
  have h := entropy_sq_le_of_abs_integral_pow_three_le hvc hv0 hm
  rw [hS2, sq_sqrt hQ2] at h
  refine h.trans_eq ?_
  -- The energy splits as `S² + Q²` over the nonzero frequencies.
  rw [← sum_filter_add_sum_filter_not s (· ≠ 0),
    sum_eq_zero (s := s.filter fun n ↦ ¬ n ≠ 0)
      (fun n hn ↦ by simp [not_ne_iff.1 (mem_filter.1 hn).2]), add_zero, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun n _ ↦ by ring)

/-- **Weissler's logarithmic Sobolev inequality** for a continuous nonnegative function `v` on the
circle with finitely many nonzero Fourier coefficients:
`Ent (v²) ≤ 2 ∑' n, |n| ‖v̂ n‖²` for normalized Haar measure. -/
theorem entropy_sq_le_two_mul_tsum_abs_mul_norm_fourierCoeff_sq {v : AddCircle T → ℝ}
    (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) (s : Finset ℤ)
    (hs : ∀ n ∉ s, AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n = 0) :
    haarAddCircle.entropy (fun x ↦ v x ^ 2) ≤
      2 * ∑' n : ℤ, |(n : ℝ)| * ‖AddCircle.fourierCoeff (fun x ↦ (v x : ℂ)) n‖ ^ 2 := by
  let F : C(AddCircle T, ℂ) := ⟨fun x ↦ (v x : ℂ), Complex.continuous_ofReal.comp hv⟩
  have hsum : Summable (AddCircle.fourierCoeff F) := summable_of_ne_finset_zero (s := s) hs
  have hrepr (x : AddCircle T) :
      (v x : ℂ) = ∑ n ∈ s, AddCircle.fourier n x • AddCircle.fourierCoeff F n := by
    have h := (AddCircle.hasSum_fourier_series_apply_of_summable hsum x).unique
      (hasSum_sum_of_ne_finset_zero (s := s) fun n hn ↦ by simp [F, hs n hn])
    simp only [F, ContinuousMap.coe_mk] at h
    rw [h]
    exact sum_congr rfl fun n _ ↦ by rw [smul_eq_mul, smul_eq_mul, mul_comm]; rfl
  rw [tsum_eq_sum (s := s) fun n hn ↦ by simp [hs n hn]]
  exact entropy_sq_le_two_mul_sum_abs_mul_norm_sq s _ hrepr hv0

end TauCeti

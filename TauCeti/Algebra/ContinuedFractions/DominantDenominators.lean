/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Algebra.ContinuedFractions.Pincherle
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Algebra.ContinuedFractions.Nested
import TauCeti.Algebra.ContinuedFractions.Pringsheim

/-!
# Minimal solutions of recurrences with dominant middle coefficients

Consider the recurrence `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` (`n ≥ 1`) over a normed field, with
`aₙ ≠ 0` and `‖bₙ‖ - ‖aₙ‖ → ∞`. The second condition holds when `aₙ` is bounded and
`‖bₙ‖ → ∞`. Every solution `f ≠ 0` is eventually nonzero. If its norm fails to decrease at
arbitrarily large indices, it grows faster than every geometric sequence. So a solution `f ≠ 0` that
grows at most geometrically is eventually strictly decreasing in norm, and it is a minimal solution.
In a complete field, Pringsheim's theorem for a tail of `contFrac a b` provides a bounded solution,
so a minimal solution exists.

By Pincherle's theorem each tail `aₖ₊₁/(bₖ₊₁ + aₖ₊₂/(bₖ₊₂ + ⋯))` for which `f(k) ≠ 0` converges to
`-f(k + 1)/f(k)`. This is proved here for the nested evaluation `GenContFract.convs'` as well: for
each such `k` the finite fractions with sufficiently many levels have no vanishing nested
denominator, even if some of the later values `f(j)` are zero.

## Main results

* `TauCeti.IsRecurrenceSolution.eventually_ne_zero_of_eventually_norm_add_one_le`: every solution
  `f ≠ 0` is eventually nonzero.
* `TauCeti.IsRecurrenceSolution.eventually_norm_succ_lt`: a solution `f ≠ 0` of at most geometric
  growth is eventually strictly decreasing in norm.
* `TauCeti.IsRecurrenceSolution.isMinimalSolution_of_isBigO_pow`: it is minimal.
* `TauCeti.exists_isMinimalSolution_of_tendsto_norm_sub_atTop`: there is a bounded minimal solution.
* `TauCeti.isMinimalSolution_iff_isBigO_one`: the minimal solutions are the bounded solutions
  `f ≠ 0`.
* `Filter.Eventually.exists_forall_contFrac_nestedDen_ne_zero`: from some index on, no finite
  fraction built from a tail has a vanishing nested denominator.
* `TauCeti.eventually_forall_contFrac_nestedDen_ne_zero`: for every tail this holds for the finite
  fractions with sufficiently many levels.
* `TauCeti.IsRecurrenceSolution.tendsto_convs'_tail`: the nested evaluations of the tails converge
  to `-f(k + 1)/f(k)`, for a solution `f` of at most geometric growth and `f(k) ≠ 0`.

## References

* W. Gautschi, *Computational aspects of three-term recurrence relations*, SIAM Rev. 9 (1967),
  24–82, §§1–2.
-/

public section

open Asymptotics Filter Finset
open scoped Topology

namespace TauCeti

variable {K : Type*} [NormedField K] {a b f : ℕ → K}

/-- If `aₙ ≠ 0` for `n ≥ 1` and eventually `‖aₙ‖ + 1 ≤ ‖bₙ‖`, every solution `f ≠ 0` of
`y(n + 1) = bₙ y(n) + aₙ y(n - 1)` is eventually nonzero. -/
theorem IsRecurrenceSolution.eventually_ne_zero_of_eventually_norm_add_one_le
    (hf : IsRecurrenceSolution a b f) (ha : ∀ n, 1 ≤ n → a n ≠ 0)
    (hab : ∀ᶠ n in atTop, ‖a n‖ + 1 ≤ ‖b n‖) (hf₀ : f ≠ 0) :
    ∀ᶠ n in atTop, f n ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hab
  by_cases h : ∃ n ≥ N, ‖f n‖ ≤ ‖f (n + 1)‖
  · -- From a step on at which `f` does not decrease in norm, the norm does not decrease.
    obtain ⟨n, hn, h⟩ := h
    have h₁ : f (n + 1) ≠ 0 := fun h₁ ↦ by
      rw [h₁, norm_zero, norm_le_zero_iff] at h
      exact hf₀ (hf.eq_zero_of_eq_zero_of_succ (fun i hi _ ↦ ha i hi) h h₁)
    filter_upwards [eventually_ge_atTop (n + 1)] with m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hgrow := (hf.pow_mul_norm_le le_rfl m (fun k hk _ ↦ hN k (hn.trans hk.le)) h).1
    rw [one_pow, one_mul] at hgrow
    exact norm_pos_iff.1 ((norm_pos_iff.2 h₁).trans_le hgrow)
  · push Not at h
    filter_upwards [eventually_ge_atTop N] with n hn
    exact norm_pos_iff.1 ((norm_nonneg _).trans_lt (h n hn))

/-- If `‖bₙ‖ - ‖aₙ‖ → ∞`, a solution of at most geometric growth decreases in norm at every
step from some index on, except where the next value vanishes. -/
private lemma exists_forall_eq_zero_of_norm_le (hf : IsRecurrenceSolution a b f)
    (hab : Tendsto (fun n ↦ ‖b n‖ - ‖a n‖) atTop atTop) {r : ℝ} (hr : f =O[atTop] (r ^ ·)) :
    ∃ N, ∀ n ≥ N, ‖f n‖ ≤ ‖f (n + 1)‖ → f (n + 1) = 0 := by
  have hR : 0 < |r| + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hab.eventually_ge_atTop (|r| + 1)).mono fun _ h ↦ le_sub_iff_add_le'.1 h)
  refine ⟨N, fun n hn h ↦ ?_⟩
  -- `f (n + 1 + m)` is at least `(|r| + 1) ^ m ‖f (n + 1)‖` and at most a multiple of `|r| ^ m`.
  have hgrow (m : ℕ) := (hf.pow_mul_norm_le (le_add_of_nonneg_left (abs_nonneg r)) m
    (fun k hk _ ↦ hN k (hn.trans hk.le)) h).1
  have ht : Tendsto (fun m ↦ n + 1 + m) atTop atTop :=
    (tendsto_add_atTop_nat (n + 1)).congr fun m ↦ add_comm _ _
  obtain ⟨C, hC⟩ := hr.bound
  have hlim : Tendsto (fun m ↦ C * |r| ^ (n + 1) * (|r| / (|r| + 1)) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hR).2 (lt_add_one _))).const_mul (C * |r| ^ (n + 1))
  refine norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)
  filter_upwards [ht.eventually hC] with m hm
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, mul_assoc, ← pow_add]
  simpa only [norm_pow, Real.norm_eq_abs] using (hgrow m).trans hm

/-- If `aₙ ≠ 0` for `n ≥ 1` and `‖bₙ‖ - ‖aₙ‖ → ∞`, a solution `f ≠ 0` of
`y(n + 1) = bₙ y(n) + aₙ y(n - 1)` that grows at most geometrically is eventually strictly
decreasing in norm. -/
theorem IsRecurrenceSolution.eventually_norm_succ_lt (hf : IsRecurrenceSolution a b f)
    (ha : ∀ n, 1 ≤ n → a n ≠ 0) (hab : Tendsto (fun n ↦ ‖b n‖ - ‖a n‖) atTop atTop)
    (hf₀ : f ≠ 0) {r : ℝ} (hr : f =O[atTop] (r ^ ·)) :
    ∀ᶠ n in atTop, ‖f (n + 1)‖ < ‖f n‖ := by
  obtain ⟨N, hN⟩ := exists_forall_eq_zero_of_norm_le hf hab hr
  have hne := hf.eventually_ne_zero_of_eventually_norm_add_one_le ha
    ((hab.eventually_ge_atTop 1).mono fun _ h ↦ le_sub_iff_add_le'.1 h) hf₀
  filter_upwards [eventually_ge_atTop N, (tendsto_add_atTop_nat 1).eventually hne] with n hn h₁
  exact lt_of_not_ge fun h ↦ h₁ (hN n hn h)

/-- **Minimality by growth.** If `aₙ ≠ 0` for `n ≥ 1` and `‖bₙ‖ - ‖aₙ‖ → ∞`, every solution
`f ≠ 0` of `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` that grows at most geometrically is minimal. -/
theorem IsRecurrenceSolution.isMinimalSolution_of_isBigO_pow (hf : IsRecurrenceSolution a b f)
    (ha : ∀ n, 1 ≤ n → a n ≠ 0) (hab : Tendsto (fun n ↦ ‖b n‖ - ‖a n‖) atTop atTop)
    (hf₀ : f ≠ 0) {r : ℝ} (hr : f =O[atTop] (r ^ ·)) : IsMinimalSolution a b f := by
  have hne := hf.eventually_ne_zero_of_eventually_norm_add_one_le ha
    ((hab.eventually_ge_atTop 1).mono fun _ h ↦ le_sub_iff_add_le'.1 h) hf₀
  have hlt := hf.eventually_norm_succ_lt ha hab hf₀ hr
  refine hf.isMinimalSolution_of_tendsto_div (fun n hn ↦ ha n hn) hne ?_
  have hb : Tendsto (fun n ↦ ‖b n‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ sub_le_self _ (norm_nonneg (a n))) hab
  refine squeeze_zero_norm' (a := fun n ↦ (‖b (n + 1)‖ - 1)⁻¹) ?_
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (-1) (hb.comp (tendsto_add_atTop_nat 1))))
  have hab' := (tendsto_add_atTop_nat 1).eventually (hb.eventually_ge_atTop 2)
  filter_upwards [hab', (tendsto_add_atTop_nat 1).eventually (hne.and hlt)] with n h₁ h₂
  have hrec := hf.eq (Nat.le_add_left 1 n)
  rw [Nat.add_sub_cancel] at hrec
  have hpos : 0 < ‖f (n + 1)‖ := norm_pos_iff.2 h₂.1
  have h₄ : (‖b (n + 1)‖ - 1) * ‖f (n + 1)‖ ≤ ‖a (n + 1) * f n‖ := by
    have h := norm_sub_norm_le (b (n + 1) * f (n + 1)) (f (n + 1 + 1))
    have he : b (n + 1) * f (n + 1) - f (n + 1 + 1) = -(a (n + 1) * f n) := by rw [hrec]; ring
    rw [he, norm_neg, norm_mul] at h
    linarith [h₂.2]
  have h₅ : 0 < ‖b (n + 1)‖ - 1 := by linarith
  rw [norm_div, inv_eq_one_div, div_le_div_iff₀ (by nlinarith) h₅, one_mul]
  refine le_trans ?_ h₄
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h₂.2.le h₅.le

/-- **Existence of a minimal solution.** In a complete normed field, let `aₙ ≠ 0` for `n ≥ 1` and
`‖bₙ‖ - ‖aₙ‖ → ∞`. Then `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` has a minimal solution, and a bounded
one. -/
theorem exists_isMinimalSolution_of_tendsto_norm_sub_atTop [CompleteSpace K]
    (ha : ∀ n, 1 ≤ n → a n ≠ 0) (hab : Tendsto (fun n ↦ ‖b n‖ - ‖a n‖) atTop atTop) :
    ∃ f, IsMinimalSolution a b f ∧ f =O[atTop] fun _ ↦ (1 : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hab.eventually_ge_atTop 1).mono fun _ h ↦ le_sub_iff_add_le'.1 h)
  -- For the tail `g` after `N` levels, `f = A - v B` is bounded by `1`, where `v` is its value.
  set g := contFrac (fun i ↦ a (i + N)) fun i ↦ b (i + N)
  have hP (n : ℕ) (_ : 1 ≤ n) : ‖a (n + N)‖ + 1 ≤ ‖b (n + N)‖ := hN _ (Nat.le_add_left N n)
  obtain ⟨v, -, hv⟩ := exists_tendsto_convs_contFrac_of_norm_add_one_le hP
  obtain ⟨f, hf, hfu⟩ := (((contFrac_contsAux_a_recurrence _ _).sub
    ((contFrac_contsAux_b_recurrence _ _).smul v))).exists_forall_add_eq (fun i hi _ ↦ ha i hi)
  have hbound (n : ℕ) : ‖f (n + 1 + N)‖ ≤ 1 := by
    have h₀ : 0 < ‖g.dens n‖ :=
      zero_lt_one.trans_le (one_le_norm_dens_contFrac n (fun i hi _ ↦ hP i hi))
    have h := hv n
    rw [hfu, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← contFrac_nums_eq, ← contFrac_dens_eq,
      norm_sub_rev]
    rw [GenContFract.conv_eq_num_div_den, sub_div' (norm_pos_iff.1 h₀), norm_div] at h
    exact (div_le_div_iff_of_pos_right h₀).1 h
  have hO : f =O[atTop] fun _ ↦ (1 : ℝ) := by
    refine .of_bound 1 (eventually_atTop.2 ⟨N + 1, fun n hn ↦ ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [norm_one, mul_one, ← add_assoc, Nat.add_right_comm]
    exact hbound m
  have hf₀ : f ≠ 0 := by
    rintro rfl
    simpa using hfu 0
  exact ⟨f, hf.isMinimalSolution_of_isBigO_pow ha hab hf₀ (r := 1) (by simpa using hO), hO⟩

/-- Let `aₙ ≠ 0` for `n ≥ 1` and `‖bₙ‖ - ‖aₙ‖ → ∞`. The minimal
solutions of `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` are the bounded solutions `f ≠ 0`. -/
theorem isMinimalSolution_iff_isBigO_one (ha : ∀ n, 1 ≤ n → a n ≠ 0)
    (hab : Tendsto (fun n ↦ ‖b n‖ - ‖a n‖) atTop atTop) :
    IsMinimalSolution a b f ↔
      IsRecurrenceSolution a b f ∧ f ≠ 0 ∧ f =O[atTop] fun _ ↦ (1 : ℝ) := by
  refine ⟨fun hf ↦ ⟨hf.isRecurrenceSolution, hf.ne_zero, ?_⟩, fun ⟨hf, hf₀, h⟩ ↦
    hf.isMinimalSolution_of_isBigO_pow ha hab hf₀ (r := 1) (by simpa using h)⟩
  have hdom : ∀ᶠ n in atTop, ‖a n‖ + 1 ≤ ‖b n‖ :=
    (hab.eventually_ge_atTop 1).mono fun _ h ↦ le_sub_iff_add_le'.1 h
  have hne := hf.isRecurrenceSolution.eventually_ne_zero_of_eventually_norm_add_one_le
    ha hdom hf.ne_zero
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hdom.and hne)
  have hstep (k : ℕ) (hk : N ≤ k) : ‖f (k + 1)‖ ≤ ‖f k‖ := by
    have hk₀ := (hN k hk).2
    have ht := (tendsto_convs_of_isMinimalSolution
      (hf.comp_add k (fun i hi _ ↦ ha i hi)) (by simpa using hk₀)).2
    have h := le_of_tendsto ht.norm (.of_forall fun n ↦
      (norm_convs_contFrac_lt_one n (fun i _ _ ↦ (hN (i + k) (by omega)).1)).le)
    simpa [add_comm 1 k, norm_div, div_le_iff₀ (norm_pos_iff.2 hk₀)] using h
  refine .of_bound ‖f N‖ (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
  rw [norm_one, mul_one]
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (hstep n hn).trans ih

/-- If eventually `‖aₙ‖ + 1 ≤ ‖bₙ‖`, there is a `k₀` such that no finite continued fraction built
from a tail of `contFrac a b` after `k ≥ k₀` levels has a vanishing nested denominator. -/
theorem _root_.Filter.Eventually.exists_forall_contFrac_nestedDen_ne_zero
    (hab : ∀ᶠ n in atTop, ‖a n‖ + 1 ≤ ‖b n‖) :
    ∃ k₀, ∀ k ≥ k₀, ∀ n, ∀ j < n, b (j + 1 + k) + (contFrac (fun i ↦ a (i + (j + 1) + k))
      fun i ↦ b (i + (j + 1) + k)).convs' (n - (j + 1)) ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hab
  refine ⟨N, fun k hk n ↦ (contFrac_nestedDen_ne_zero_iff (a := fun i ↦ a (i + k))
    (b := fun i ↦ b (i + k))).2 fun j _ ↦ norm_pos_iff.1 (zero_lt_one.trans_le
      (one_le_norm_dens_contFrac _ (fun i _ _ ↦ hN _ (by omega))))⟩

/-- If `aₙ ≠ 0` for `n > k` and eventually `‖aₙ‖ + 1 ≤ ‖bₙ‖`, the finite continued fractions with
sufficiently many levels built from the tail of `contFrac a b` after `k` levels have no vanishing
nested denominator. -/
theorem eventually_forall_contFrac_nestedDen_ne_zero (k : ℕ) (ha : ∀ n > k, a n ≠ 0)
    (hab : ∀ᶠ n in atTop, ‖a n‖ + 1 ≤ ‖b n‖) :
    ∀ᶠ n in atTop, ∀ j < n, b (j + 1 + k) + (contFrac (fun i ↦ a (i + (j + 1) + k))
      fun i ↦ b (i + (j + 1) + k)).convs' (n - (j + 1)) ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hab
  -- The first `N` tails are treated one by one, the others satisfy Pringsheim's condition.
  have hfin : ∀ᶠ n in atTop, ∀ j ∈ range N,
      (contFrac (fun i ↦ a (i + j + k)) fun i ↦ b (i + j + k)).dens (n - j) ≠ 0 := by
    refine (eventually_all_finset _).2 fun j _ ↦ ?_
    have hab' := ((tendsto_add_atTop_nat k).comp (tendsto_add_atTop_nat j)).eventually hab
    have h := (contFrac_contsAux_b_recurrence (fun i ↦ a (i + j + k))
      fun i ↦ b (i + j + k)).eventually_ne_zero_of_eventually_norm_add_one_le
        (fun n hn ↦ ha _ (by omega)) hab' fun h ↦ by simpa using congrFun h 1
    simp only [contFrac_dens_eq]
    exact ((tendsto_add_atTop_nat 1).comp (tendsto_sub_atTop_nat j)).eventually h
  filter_upwards [hfin] with n hn
  refine (contFrac_nestedDen_ne_zero_iff (a := fun i ↦ a (i + k)) (b := fun i ↦ b (i + k))).2
    fun j _ ↦ ?_
  rcases lt_or_ge j N with hj | hj
  · exact hn j (mem_range.2 hj)
  · exact norm_pos_iff.1 (zero_lt_one.trans_le
      (one_le_norm_dens_contFrac _ (fun i _ _ ↦ hN _ (by omega))))

/-- **Convergence of the tails.** Let `aₙ ≠ 0` for `n > k` and `‖bₙ‖ - ‖aₙ‖ → ∞`, and let `f` be
a solution of `y(n + 1) = bₙ y(n) + aₙ y(n - 1)` that grows at most geometrically. If `f(k) ≠ 0`,
the nested quotients `aₖ₊₁/(bₖ₊₁ + aₖ₊₂/(bₖ₊₂ + ⋯ + aₖ₊ₙ/bₖ₊ₙ))` converge to `-f(k + 1)/f(k)` as
`n → ∞`. -/
theorem IsRecurrenceSolution.tendsto_convs'_tail (hf : IsRecurrenceSolution a b f)
    {k : ℕ} (ha : ∀ n > k, a n ≠ 0) (hab : Tendsto (fun n ↦ ‖b n‖ - ‖a n‖) atTop atTop)
    {r : ℝ} (hr : f =O[atTop] (r ^ ·)) (hk : f k ≠ 0) :
    Tendsto (contFrac (fun i ↦ a (i + k)) fun i ↦ b (i + k)).convs' atTop
      (𝓝 (-(f (k + 1) / f k))) := by
  have hr' : (fun i ↦ f (i + k)) =O[atTop] (r ^ ·) := by
    refine (hr.comp_tendsto (tendsto_add_atTop_nat k)).trans ?_
    simpa only [Function.comp_def, pow_add, mul_comm (r ^ k)] using
      (isBigO_refl (r ^ ·) atTop).const_mul_left (r ^ k)
  have hmin := (hf.comp_add k).isMinimalSolution_of_isBigO_pow
    (fun n hn ↦ ha _ (by omega)) (hab.comp (tendsto_add_atTop_nat k))
    (fun h ↦ hk (by simpa using congrFun h 0)) hr'
  have h := (tendsto_convs_of_isMinimalSolution hmin (by simpa using hk)).2
  simp only [zero_add, add_comm 1 k] at h
  refine h.congr' ?_
  filter_upwards [eventually_forall_contFrac_nestedDen_ne_zero k ha
    ((hab.eventually_ge_atTop 1).mono fun _ h ↦ le_sub_iff_add_le'.1 h)] with n hn
  exact (contFrac_convs'_eq_convs hn).symm

end TauCeti

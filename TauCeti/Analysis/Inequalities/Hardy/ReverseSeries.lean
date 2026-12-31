/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Inequalities.Hardy.Reverse
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.SpecialFunctions.Pow.TangentLine
import TauCeti.MeasureTheory.Measure.IntegerSlabs
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The reversed Hardy inequality for series

For `0 < p < 1` and a sequence `a` in `ℝ≥0∞` with tails `Tₙ = ∑_{k ≥ n} a k`,

`(p / (1 - p)) ^ p ∑ₙ aₙ ^ p ≤ (1 - p)⁻¹ T₀ ^ p + ∑ₙ (Tₙ / (n + 1)) ^ p`,

with strict inequality when `a ≠ 0` and `∑ₙ aₙ ^ p < ∞`, and the constant `(p / (1 - p)) ^ p` is
best possible. The indices start at `0`, so `n + 1` is the index from `1` of the source. The first
term on the right side adds `(1 - p)⁻¹` to the weight `1` of the term `n = 0` of the series: the
right side is the series with that term multiplied by `1 + 1 / (1 - p)`, which is the form in the
source. The correction cannot be omitted: without it, the one-term sequence `1, 0, 0, …` violates
the inequality exactly when `p > 1 / 2`.

## Main results

* `TauCeti.tsum_hardy_reverse_le`: the inequality for `0 ≤ p ≤ 1` and every sequence in
  `ℝ≥0∞`.
* `TauCeti.tsum_hardy_reverse_lt`: the strict inequality for `0 ≤ p ≤ 1` and nonzero `a` with
  `∑ₙ aₙ ^ p < ∞`.
* `TauCeti.tsum_hardy_reverse_sharp`: every constant `c > (p / (1 - p)) ^ p` fails for some sequence
  with `∑ₙ aₙ ^ p < ∞`.
* `TauCeti.tsum_hardy_reverse_single_lt_iff`: the one-term sequence without the correction.

## Proof route

Apply the inequality for integrals (`TauCeti.hardy_reverse_le`, `TauCeti.hardy_reverse_lt`) to the
step function `f` equal to `0` on `(0, 1]` and to `aₙ` on `(n + 1, n + 2]`. For `x` in
`(n + 1, n + 2]` the quotient `(∫ₓ^∞ f) / x` is at most `Tₙ / (n + 1)`, and `(0, 1]` contributes
`T₀ ^ p ∫₀¹ x ^ (-p) dx = (1 - p)⁻¹ T₀ ^ p`.

For the best constant, put `r = 1 / p - 1` and take `aₙ = (n + 1) ^ (-r) - (n + 2) ^ (-r)` for
`n < N` and `aₙ = 0` for `n ≥ N`. Then `Tₙ ≤ (n + 1) ^ (-r)`, so `(Tₙ / (n + 1)) ^ p ≤ 1 / (n + 1)`,
while `aₙ ^ p ≥ r ^ p / (n + 2)` for `n < N`. Both sides therefore grow like the harmonic series,
and their ratio is at most `r ^ (-p) = (p / (1 - p)) ^ p` in the limit `N → ∞`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 338, p. 252, and the footnote on p. 253.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- For `p < 0` the bound of `setLIntegral_tail_stepOfSeq_le` is degenerate: either some tail of `b`
is finite and the series is infinite, or all tails are infinite and the integral is `0`. -/
private theorem setLIntegral_tail_stepOfSeq_le_of_neg {p : ℝ} (hp : p < 0) (b : ℕ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, ((∫⁻ t in Ioi x, stepOfSeq b t) / ENNReal.ofReal x) ^ p ≤
      ∑' n : ℕ, ((∑' k, b (n + k + 1)) / ((n : ℝ≥0∞) + 1)) ^ p := by
  by_cases h : ∃ n, ∑' k, b (n + k + 1) ≠ ⊤
  · obtain ⟨n, hn⟩ := h
    refine le_top.trans ?_
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (∑' k, b (n + k + 1)) ^ p :=
          (ENNReal.tsum_const_eq_top_of_ne_zero
            (by simp [ENNReal.rpow_eq_zero_iff, hn, hp.le])).symm
      _ ≤ ∑' m : ℕ, ((∑' k, b (m + n + k + 1)) / (((m + n : ℕ) : ℝ≥0∞) + 1)) ^ p := by
          refine tsum_le_tsum fun m ↦ ENNReal.rpow_le_rpow_of_nonpos ?_ hp.le
          refine (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le le_add_self)).trans ?_
          simpa only [add_comm m n, add_assoc] using
            tsum_comp_le_tsum_of_injective (add_right_injective m) fun k ↦ b (n + (k + 1))
      _ ≤ _ := tsum_comp_le_tsum_of_injective (add_left_injective n)
          fun m : ℕ ↦ ((∑' k, b (m + k + 1)) / ((m : ℝ≥0∞) + 1)) ^ p
  · push Not at h
    refine (setLIntegral_eq_zero measurableSet_Ioi fun x hx ↦ ?_).le.trans zero_le
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 hx)
    have htop : ∫⁻ t in Ioi x, stepOfSeq b t = ⊤ := by
      refine top_unique ((h m).ge.trans ?_)
      simp only [add_right_comm m _ 1]
      refine (setLIntegral_Ioi_natCast_stepOfSeq b (fun y ↦ y) (m + 1)).ge.trans ?_
      rw [← hm]
      exact lintegral_mono_set (Ioi_subset_Ioi (Nat.le_ceil x))
    rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, ENNReal.top_rpow_of_neg hp,
      Pi.zero_apply]

/-- For a sequence `b` with `b 0 = 0`, the right side of the reversed Hardy inequality for the step
function of `b` is at most the right side for the series of the shifted sequence `b (n + 1)`. -/
private theorem setLIntegral_tail_stepOfSeq_le {p : ℝ} (hp1 : p < 1) {b : ℕ → ℝ≥0∞}
    (hb : b 0 = 0) :
    ∫⁻ x in Ioi 0, ((∫⁻ t in Ioi x, stepOfSeq b t) / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal (1 - p)⁻¹ * (∑' n, b (n + 1)) ^ p +
        ∑' n : ℕ, ((∑' k, b (n + k + 1)) / ((n : ℝ≥0∞) + 1)) ^ p := by
  rcases lt_or_ge p 0 with hp0 | hp0
  · exact (setLIntegral_tail_stepOfSeq_le_of_neg hp0 b).trans le_add_self
  have htail (m : ℕ) {x : ℝ} (hx : (m : ℝ) ≤ x) :
      ∫⁻ t in Ioi x, stepOfSeq b t ≤ ∑' k, b (m + k) :=
    (lintegral_mono_set (Ioi_subset_Ioi hx)).trans_eq
      (setLIntegral_Ioi_natCast_stepOfSeq b id m)
  rw [setLIntegral_Ioi_eq_tsum_Ioc, tsum_eq_zero_add' CompleteLattice.summable]
  refine add_le_add ?_ (tsum_le_tsum fun n ↦ ?_)
  · -- On `(0, 1]` the integral of `f` is at most `T₀`.
    have h0 : ∑' k, b (0 + k) = ∑' n, b (n + 1) := by
      simp_rw [zero_add]
      rw [tsum_eq_zero_add' CompleteLattice.summable, hb, zero_add]
    calc ∫⁻ x in Ioc ((0 : ℕ) : ℝ) ((0 : ℕ) + 1),
          ((∫⁻ t in Ioi x, stepOfSeq b t) / ENNReal.ofReal x) ^ p
        ≤ ∫⁻ x in Ioc (0 : ℝ) 1, (∑' n, b (n + 1)) ^ p * ENNReal.ofReal (x ^ (-p)) := by
          rw [Nat.cast_zero, zero_add]
          refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
          rw [← ENNReal.div_ofReal_rpow_of_pos hx.1, ← h0]
          gcongr
          exact htail 0 (by simpa using hx.1.le)
      _ = ENNReal.ofReal (1 - p)⁻¹ * (∑' n, b (n + 1)) ^ p := by
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_ofReal_rpow_Ioc (by linarith) zero_le_one, Real.one_rpow, one_div, mul_comm,
            neg_add_eq_sub]
  · -- On `(n + 1, n + 2]` the quotient is at most `Tₙ / (n + 1)`.
    refine (setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_).trans_eq
      (setLIntegral_Ioc_add_one_const _ _)
    have hn : (n : ℝ≥0∞) + 1 = ENNReal.ofReal ((n + 1 : ℕ) : ℝ) := by
      rw [ENNReal.ofReal_natCast, Nat.cast_add_one]
    rw [hn]
    gcongr
    · simpa only [add_right_comm] using htail (n + 1) hx.1.le
    · exact hx.1.le

/-- The step function equal to `0` on `(0, 1]` and to `a n` on `(n + 1, n + 2]` satisfies
`∫₀^∞ f ^ p = ∑ₙ aₙ ^ p`. -/
private theorem setLIntegral_stepOfSeq_casesOn_rpow {p : ℝ} (hp0 : 0 ≤ p) (a : ℕ → ℝ≥0∞) :
    ∫⁻ x in Ioi 0, stepOfSeq (fun n ↦ n.casesOn 0 a) x ^ p = ∑' n, a n ^ p := by
  rw [setLIntegral_Ioi_stepOfSeq _ (· ^ p), tsum_eq_zero_add' CompleteLattice.summable]
  rcases hp0.eq_or_lt with rfl | hp0
  · simp
  · simp [hp0]

/-- **The reversed Hardy inequality for series** (Hardy–Littlewood–Pólya, Theorem 338): for
`0 < p < 1` and every sequence `a` in `ℝ≥0∞` with tails `Tₙ = ∑_{k ≥ n} a k`,
`(p / (1 - p)) ^ p ∑ₙ aₙ ^ p ≤ (1 - p)⁻¹ T₀ ^ p + ∑ₙ (Tₙ / (n + 1)) ^ p`. For `p = 0` both sides are
infinite, and for `p = 1` the left side is `0`, because `1 / 0 = 0`. -/
theorem tsum_hardy_reverse_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ℕ → ℝ≥0∞) :
    ENNReal.ofReal ((p / (1 - p)) ^ p) * ∑' n, a n ^ p ≤
      ENNReal.ofReal (1 - p)⁻¹ * (∑' n, a n) ^ p +
        ∑' n : ℕ, ((∑' k, a (n + k)) / ((n : ℝ≥0∞) + 1)) ^ p := by
  rcases hp0.eq_or_lt with rfl | hp0
  · simp
  rcases hp1.eq_or_lt with rfl | hp1
  · simp
  rw [← setLIntegral_stepOfSeq_casesOn_rpow hp0.le a]
  exact (hardy_reverse_le hp0 hp1 (measurable_stepOfSeq _).aemeasurable).trans
    (setLIntegral_tail_stepOfSeq_le hp1 rfl)

/-- **The reversed Hardy inequality for series is strict** (Hardy–Littlewood–Pólya, Theorem 338):
for `0 < p < 1` and a nonzero sequence `a` in `ℝ≥0∞` with `∑ₙ aₙ ^ p < ∞` and tails
`Tₙ = ∑_{k ≥ n} a k`,
`(p / (1 - p)) ^ p ∑ₙ aₙ ^ p < (1 - p)⁻¹ T₀ ^ p + ∑ₙ (Tₙ / (n + 1)) ^ p`. For `p = 0` no sequence
satisfies `∑ₙ aₙ ^ p < ∞`, and for `p = 1` the left side is `0`, because `1 / 0 = 0`. -/
theorem tsum_hardy_reverse_lt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a : ℕ → ℝ≥0∞} (ha0 : a ≠ 0)
    (ha : ∑' n, a n ^ p ≠ ⊤) :
    ENNReal.ofReal ((p / (1 - p)) ^ p) * ∑' n, a n ^ p <
      ENNReal.ofReal (1 - p)⁻¹ * (∑' n, a n) ^ p +
        ∑' n : ℕ, ((∑' k, a (n + k)) / ((n : ℝ≥0∞) + 1)) ^ p := by
  rcases hp0.eq_or_lt with rfl | hp0
  · simp at ha
  have ha0' : ∑' n, a n ^ p ≠ 0 := fun h ↦ ha0 <| funext fun n ↦
    (ENNReal.rpow_eq_zero_iff_of_pos hp0).1 (tsum_eq_zero_iff.1 h n)
  rcases hp1.eq_or_lt with rfl | hp1
  · -- The left side is `0`, and the term `n = 0` of the series is `∑ₙ aₙ`.
    simp only [ENNReal.rpow_one] at ha0' ⊢
    refine lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using ha0')
      ((_root_.le_tsum _ 0).trans le_add_self)
  rw [← setLIntegral_stepOfSeq_casesOn_rpow hp0.le a] at ha ha0' ⊢
  exact (hardy_reverse_lt hp0 hp1 (measurable_stepOfSeq _).aemeasurable ha0' ha).trans_le
    (setLIntegral_tail_stepOfSeq_le hp1 rfl)

/-- The tails of the truncated telescoping sequence `u n - u (n + 1)`, `n < N`, are at most `u n`,
and they vanish for `n ≥ N`. -/
private theorem tsum_tail_ite_sub_le {u : ℕ → ℝ≥0∞} (hu : Antitone u) (N n : ℕ) :
    ∑' k, (if n + k < N then u (n + k) - u (n + k + 1) else 0) ≤ if n < N then u n else 0 := by
  split_ifs with hn
  · have h := ENNReal.add_tsum_sub_eq_of_antitone (b := fun k ↦ u (n + k))
      (fun _ _ h ↦ hu (by gcongr)) (tendsto_atTop_iInf fun _ _ h ↦ hu (by gcongr))
    rw [add_zero] at h
    refine le_trans (tsum_le_tsum fun k ↦ ?_) (le_add_self.trans_eq h)
    split_ifs
    · exact le_rfl
    · exact zero_le
  · refine (tsum_eq_zero_iff.2 fun k ↦ ite_eq_right ?_).le
    omega

/-- For every `A` and `D > 1`, some `N` satisfies
`A + ∑_{n < N} 1 / (n + 1) < D ∑_{n < N} 1 / (n + 2)`: both sums are partial sums of the harmonic
series up to a bounded term. -/
private theorem exists_add_sum_range_lt_mul {A D : ℝ} (hD : 1 < D) :
    ∃ N : ℕ, A + ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ <
      D * ∑ n ∈ Finset.range N, ((n : ℝ) + 2)⁻¹ := by
  have hlim := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (hlim.eventually_gt_atTop ((A + D) / (D - 1))).exists
  simp only [one_div] at hN
  refine ⟨N, ?_⟩
  -- `∑_{n < N} 1 / (n + 2) ≥ ∑_{n < N} 1 / (n + 1) - 1`
  have hshift : ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ ≤
      ∑ n ∈ Finset.range N, ((n : ℝ) + 2)⁻¹ + 1 := by
    have h1 := Finset.sum_range_succ (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) N
    have h2 := Finset.sum_range_succ' (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) N
    have h3 : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, Nat.cast_zero, zero_add,
      inv_one] at h1 h2
    linarith
  rw [div_lt_iff₀ (by linarith)] at hN
  nlinarith

/-- For `r ≥ 0` and `(r + 1) p = 1`, the difference `(n + 1) ^ (-r) - (n + 2) ^ (-r)` has `p`-th
power at least `r ^ p / (n + 2)`. -/
private theorem ofReal_rpow_mul_inv_le {p r : ℝ} (hr : 0 ≤ r) (hrp : (r + 1) * p = 1) (n : ℕ) :
    ENNReal.ofReal (r ^ p * ((n : ℝ) + 2)⁻¹) ≤
      (ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) -
        ENNReal.ofReal ((((n + 1 : ℕ) : ℝ) + 1) ^ (-r))) ^ p := by
  have hp0 : 0 < p := pos_of_mul_pos_right (hrp ▸ one_pos) (by linarith)
  have h := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow_of_nonpos (p := -r) (u := (n : ℝ) + 1)
    (v := (n : ℝ) + 2) (by linarith) (by positivity) (by positivity)
  have hpow : r ^ p * ((n : ℝ) + 2)⁻¹ = (r * ((n : ℝ) + 2) ^ (-r - 1)) ^ p := by
    rw [Real.mul_rpow hr (by positivity), ← Real.rpow_mul (by positivity),
      show (-r - 1) * p = -1 by linarith, Real.rpow_neg_one]
  rw [hpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
    ← ENNReal.ofReal_sub _ (by positivity)]
  gcongr
  push_cast
  rw [add_assoc, one_add_one_eq_two]
  linarith

/-- For `(r + 1) p = 1`, the `p`-th power of `(n + 1) ^ (-r) / (n + 1)` is `1 / (n + 1)`. -/
private theorem ofReal_rpow_neg_div_rpow {p r : ℝ} (hrp : (r + 1) * p = 1) (n : ℕ) :
    (ENNReal.ofReal (((n : ℝ) + 1) ^ (-r)) / ((n : ℝ≥0∞) + 1)) ^ p =
      ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (n : ℝ≥0∞) + 1 = ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [ENNReal.ofReal_add n.cast_nonneg zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hn1, ← ENNReal.ofReal_div_of_pos hn, ← Real.rpow_sub_one hn.ne',
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hn.le,
    show (-r - 1) * p = -1 by linarith, Real.rpow_neg_one]

/-- **The constant of the reversed Hardy inequality for series cannot be raised**: for `0 < p < 1`
and every `c > (p / (1 - p)) ^ p` there is a sequence `a` with `∑ₙ aₙ ^ p < ∞` and
`(1 - p)⁻¹ T₀ ^ p + ∑ₙ (Tₙ / (n + 1)) ^ p < c ∑ₙ aₙ ^ p`, where `Tₙ = ∑_{k ≥ n} a k`. Together with
`TauCeti.tsum_hardy_reverse_le`, `(p / (1 - p)) ^ p` is the best constant. -/
theorem tsum_hardy_reverse_sharp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c : ℝ≥0∞}
    (hc : ENNReal.ofReal ((p / (1 - p)) ^ p) < c) :
    ∃ a : ℕ → ℝ≥0∞, ∑' n, a n ^ p ≠ ⊤ ∧
      ENNReal.ofReal (1 - p)⁻¹ * (∑' n, a n) ^ p +
        ∑' n : ℕ, ((∑' k, a (n + k)) / ((n : ℝ≥0∞) + 1)) ^ p < c * ∑' n, a n ^ p := by
  obtain ⟨C, hpC, hCc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  set r := p⁻¹ - 1 with hr_def
  have hr : 0 < r := sub_pos.2 ((one_lt_inv₀ hp0).2 hp1)
  have hrp : (r + 1) * p = 1 := by rw [hr_def, sub_add_cancel, inv_mul_cancel₀ hp0.ne']
  have : 0 < 1 - p := sub_pos.2 hp1
  have hD : 1 < C * r ^ p := by
    have h : (p / (1 - p)) ^ p < C := (ENNReal.ofReal_lt_coe_iff (by positivity)).1 hpC
    have hpr : p / (1 - p) = r⁻¹ := by rw [hr_def]; field_simp
    rwa [hpr, Real.inv_rpow hr.le, inv_lt_iff_one_lt_mul₀ (by positivity)] at h
  obtain ⟨N, hN⟩ := exists_add_sum_range_lt_mul (A := (1 - p)⁻¹) hD
  set u : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ (-r))
  have hu : Antitone u := fun m n hmn ↦ ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith))
  have htail := tsum_tail_ite_sub_le hu N
  set a : ℕ → ℝ≥0∞ := fun n ↦ if n < N then u n - u (n + 1) else 0
  have hsum : ∑' n, a n ^ p = ∑ n ∈ Finset.range N, (u n - u (n + 1)) ^ p := by
    rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by simp_all [a]]
    exact Finset.sum_congr rfl fun n hn ↦ by simp [a, Finset.mem_range.1 hn]
  have hfirst : (∑' n, a n) ^ p ≤ 1 := by
    refine ENNReal.rpow_le_one ?_ hp0.le
    have h := (htail 0).trans (ite_le_sup _ _ _)
    simp only [zero_add] at h
    exact h.trans (by simp [u])
  have hupper : ∑' n : ℕ, ((∑' k, a (n + k)) / ((n : ℝ≥0∞) + 1)) ^ p ≤
      ∑ n ∈ Finset.range N, ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
    rw [tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
      rw [nonpos_iff_eq_zero.1 ((htail n).trans_eq (ite_eq_right (by simpa using hn))),
        ENNReal.zero_div, ENNReal.zero_rpow_of_pos hp0]]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [← ofReal_rpow_neg_div_rpow hrp n]
    gcongr
    exact (htail n).trans_eq (ite_eq_left (Finset.mem_range.1 hn))
  refine ⟨a, hsum ▸ ENNReal.sum_ne_top.2 fun n _ ↦ ENNReal.rpow_ne_top_of_nonneg hp0.le
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top tsub_le_self), ?_⟩
  calc _ ≤ ENNReal.ofReal (1 - p)⁻¹ * 1 + ∑ n ∈ Finset.range N, ENNReal.ofReal ((n : ℝ) + 1)⁻¹ := by
        gcongr
    _ = ENNReal.ofReal ((1 - p)⁻¹ + ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹) := by
        rw [mul_one, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
    _ < ENNReal.ofReal (C * r ^ p * ∑ n ∈ Finset.range N, ((n : ℝ) + 2)⁻¹) :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).2 hN
    _ = C * ∑ n ∈ Finset.range N, ENNReal.ofReal (r ^ p * ((n : ℝ) + 2)⁻¹) := by
        rw [mul_assoc, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, Finset.mul_sum,
          ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by positivity]
    _ ≤ c * ∑' n, a n ^ p := by
        rw [hsum]
        gcongr with n
        exact ofReal_rpow_mul_inv_le hr.le hrp n

/-- **The correction term cannot be omitted** (Hardy–Littlewood–Pólya, footnote on p. 253): for the
one-term sequence `1, 0, 0, …` and `p < 1`, the sum `∑ₙ (Tₙ / (n + 1)) ^ p` without the term
`(1 - p)⁻¹ T₀ ^ p` is smaller than `(p / (1 - p)) ^ p ∑ₙ aₙ ^ p` exactly when `p > 1 / 2`.
For `p ≤ 0` that sum is infinite. -/
theorem tsum_hardy_reverse_single_lt_iff {p : ℝ} (hp1 : p < 1) :
    ∑' n : ℕ, ((∑' k, (Pi.single 0 1 : ℕ → ℝ≥0∞) (n + k)) / ((n : ℝ≥0∞) + 1)) ^ p <
        ENNReal.ofReal ((p / (1 - p)) ^ p) * ∑' n, (Pi.single 0 1 : ℕ → ℝ≥0∞) n ^ p ↔
      1 / 2 < p := by
  set f : ℕ → ℝ≥0∞ := fun n ↦
    ((∑' k, (Pi.single 0 1 : ℕ → ℝ≥0∞) (n + k)) / ((n : ℝ≥0∞) + 1)) ^ p
  have hf (n : ℕ) (hn : n ≠ 0) : f n = 0 ^ p := by simp [f, hn]
  rcases le_or_gt p 0 with hp | hp0
  · -- The terms with `n ≥ 1` are `0 ^ p ≥ 1`.
    refine iff_of_false (fun h ↦ h.ne_top (top_unique ?_)) (by linarith)
    calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, 1 := by simp
      _ ≤ ∑' n, f (n + 1) := by
          refine tsum_le_tsum fun n ↦ ?_
          rw [hf _ n.succ_ne_zero]
          rcases hp.eq_or_lt with rfl | hp
          · simp
          · simp [ENNReal.zero_rpow_of_neg hp]
      _ ≤ ∑' n, f n := tsum_comp_le_tsum_of_injective (add_left_injective 1) f
  have h1 : ∑' n, (Pi.single 0 1 : ℕ → ℝ≥0∞) n ^ p = 1 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn, hp0]]
    simp
  have h2 : ∑' n, f n = 1 := by
    rw [tsum_eq_single 0 fun n hn ↦ by rw [hf n hn, ENNReal.zero_rpow_of_pos hp0]]
    simp [f]
  have hq : 0 < 1 - p := sub_pos.2 hp1
  rw [h1, h2, mul_one, ENNReal.one_lt_ofReal, Real.one_lt_rpow_iff_of_pos (by positivity),
    one_lt_div hq]
  constructor
  · rintro (h | h) <;> linarith
  · exact fun h ↦ .inl ⟨by linarith, hp0⟩

end TauCeti

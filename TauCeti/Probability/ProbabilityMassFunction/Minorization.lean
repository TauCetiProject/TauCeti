/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.Data.ENNReal.Sub

/-!
# Contraction of `PMF.bind` under a minorization

Let `K : α → PMF β` be a family of probability mass functions with a common minorization
`ε * ρ b ≤ K a b` for all `a` and `b`, where `ρ` is a probability mass function on `β`. Then
`ν ↦ ν.bind K` contracts the `ℓ¹` distance `∑' a, |ν a - ν' a|` between probability mass functions
by the factor `1 - ε`: writing `K a = ε ρ + (1 - ε) K' a`, the common part `ε ρ` cancels in
`ν.bind K - ν'.bind K`. For `ε = 0` this says that `ν ↦ ν.bind K` does not increase the distance.
The minorization forces `ε ≤ 1` (`PMF.le_one_of_forall_mul_le`), and the factor `1 - ε` is
attained.

This is the contraction estimate behind Doeblin's condition for Markov chains with a countable
state space, and behind the exponential forgetting of the initial law by the filter of a hidden
Markov model under a mixing condition. `TauCeti.sum_abs_sum_mul_le` is the corresponding estimate
for finite sums of real rows.

## Main statements

* `PMF.tsum_bind_sub_add_sub_le`: the contraction in `ℝ≥0∞`, with the distance written as the sum
  of the two truncated differences.
* `PMF.tsum_abs_bind_sub_le`: the contraction for the `ℓ¹` distance of the masses in `ℝ`.
* `PMF.tsum_abs_bind_sub_le_tsum_abs_sub`: `ν ↦ ν.bind K` does not increase the `ℓ¹` distance.

## References

* R. van Handel, *Hidden Markov models*, lecture notes, Princeton University (2008), Lemma 5.2.
-/

public section

open scoped ENNReal

namespace PMF

variable {α β : Type*}

/-- If `ε` times a probability mass function `q` lies below a probability mass function `p` at
every point, then `ε ≤ 1`. -/
theorem le_one_of_forall_mul_le {p q : PMF α} {ε : ℝ≥0∞} (h : ∀ a, ε * q a ≤ p a) : ε ≤ 1 :=
  calc ε = ∑' a, ε * q a := by rw [ENNReal.tsum_mul_left, q.tsum_coe, mul_one]
    _ ≤ ∑' a, p a := tsum_le_tsum h
    _ = 1 := p.tsum_coe

/-- **Contraction under a minorization**, in `ℝ≥0∞`. If `ε * ρ b ≤ K a b` for all `a` and `b`,
then the distance between `ν.bind K` and `ν'.bind K`, written as the sum over `b` of the two
truncated differences of their masses, is at most `1 - ε` times the distance between `ν` and
`ν'`. -/
theorem tsum_bind_sub_add_sub_le (ν ν' : PMF α) {K : α → PMF β} {ρ : PMF β} {ε : ℝ≥0∞}
    (hK : ∀ a b, ε * ρ b ≤ K a b) :
    ∑' b, (ν.bind K b - ν'.bind K b + (ν'.bind K b - ν.bind K b)) ≤
      (1 - ε) * ∑' a, (ν a - ν' a + (ν' a - ν a)) := by
  obtain ⟨a₀, -⟩ := ν.support_nonempty
  have hε : ε ≠ ∞ := ((le_one_of_forall_mul_le (hK a₀)).trans_lt ENNReal.one_lt_top).ne
  -- The part `k a` of `K a` above `ε ρ` has total mass `1 - ε`.
  set k : α → β → ℝ≥0∞ := fun a b ↦ K a b - ε * ρ b
  have hk_add (a : α) (b : β) : k a b + ε * ρ b = K a b := tsub_add_cancel_of_le (hK a b)
  have hk_tsum (a : α) : ∑' b, k a b = 1 - ε := by
    refine ENNReal.eq_sub_of_add_eq hε ?_
    rw [← mul_one ε, ← ρ.tsum_coe, ← ENNReal.tsum_mul_left, ← tsum_add]
    simp only [hk_add, tsum_coe]
  -- For any weights `f`, the part `ε ρ` of `K` contributes `ε ρ b` times the total weight.
  have hsplit (f : α → ℝ≥0∞) (b : β) :
      ∑' a, f a * K a b = ∑' a, f a * k a b + ε * ρ b * ∑' a, f a := by
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    simp only [← hk_add, mul_add, mul_comm (ε * ρ b)]
  -- The excesses `d` of `ν` over `ν'` and `e` of `ν'` over `ν` balance: `ν + e = ν' + d`, so
  -- `d` and `e` have the same finite total weight.
  set d : α → ℝ≥0∞ := fun a ↦ ν a - ν' a with hd
  set e : α → ℝ≥0∞ := fun a ↦ ν' a - ν a with he
  have hbal (a : α) : ν a + e a = ν' a + d a := by
    simp only [hd, he, add_tsub_eq_max, max_comm]
  have hde : ∑' a, d a = ∑' a, e a := by
    have h : ∑' a, (ν a + e a) = ∑' a, (ν' a + d a) := tsum_congr hbal
    rw [tsum_add, tsum_add, ν.tsum_coe, ν'.tsum_coe] at h
    exact ((ENNReal.add_right_inj ENNReal.one_ne_top).1 h).symm
  have hd_top : ∑' a, d a ≠ ∞ :=
    ne_top_of_le_ne_top ν.tsum_coe_ne_top (tsum_le_tsum fun _ ↦ tsub_le_self)
  -- Hence the masses of `ν.bind K` and `ν'.bind K` at `b` differ by the difference of the
  -- weights of `d` and `e` against `k · b`.
  have hpt (b : β) :
      ν.bind K b + ∑' a, e a * k a b = ν'.bind K b + ∑' a, d a * k a b := by
    have h : ∑' a, (ν a + e a) * K a b = ∑' a, (ν' a + d a) * K a b :=
      tsum_congr fun a ↦ by rw [hbal a]
    simp only [add_mul, tsum_add, hsplit e, hsplit d, ← add_assoc, hde] at h
    exact (ENNReal.add_left_inj (ENNReal.mul_ne_top (ENNReal.mul_ne_top hε (ρ.apply_ne_top b))
      (hde ▸ hd_top))).1 h
  calc ∑' b, (ν.bind K b - ν'.bind K b + (ν'.bind K b - ν.bind K b))
      ≤ ∑' b, ∑' a, (d a + e a) * k a b := by
        refine tsum_le_tsum fun b ↦ ?_
        simp only [add_mul, tsum_add]
        gcongr
        · exact tsub_le_iff_left.2 ((le_self_add).trans (hpt b).le)
        · exact tsub_le_iff_left.2 ((le_self_add).trans (hpt b).ge)
    _ = (1 - ε) * ∑' a, (d a + e a) := by
        rw [tsum_comm, ← ENNReal.tsum_mul_left]
        simp only [ENNReal.tsum_mul_left, hk_tsum, mul_comm]

/-- The distance between two probability mass functions, written as the sum of the two truncated
differences of their masses, is finite. -/
theorem tsum_sub_add_sub_ne_top (μ μ' : PMF α) : ∑' a, (μ a - μ' a + (μ' a - μ a)) ≠ ∞ := by
  rw [tsum_add]
  exact ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top μ.tsum_coe_ne_top (tsum_le_tsum fun _ ↦ tsub_le_self),
      ne_top_of_le_ne_top μ'.tsum_coe_ne_top (tsum_le_tsum fun _ ↦ tsub_le_self)⟩

/-- The distance between two probability mass functions, written in `ℝ≥0∞` as the sum of the two
truncated differences of their masses, is the `ℓ¹` distance `∑' a, |μ a - μ' a|` of the masses read
in `ℝ`. -/
theorem toReal_tsum_sub_add_sub (μ μ' : PMF α) :
    (∑' a, (μ a - μ' a + (μ' a - μ a))).toReal = ∑' a, |(μ a).toReal - (μ' a).toReal| := by
  rw [ENNReal.tsum_toReal_eq fun a ↦ ENNReal.add_ne_top.2
    ⟨ENNReal.sub_ne_top (μ.apply_ne_top a), ENNReal.sub_ne_top (μ'.apply_ne_top a)⟩]
  exact tsum_congr fun a ↦
    ENNReal.toReal_sub_add_sub_eq_abs (μ.apply_ne_top a) (μ'.apply_ne_top a)

/-- **Contraction under a minorization** (van Handel, Lemma 5.2). If `ε * ρ b ≤ K a b` for all
`a` and `b`, where `ρ` is a probability mass function, then
`∑' b, |(ν.bind K) b - (ν'.bind K) b| ≤ (1 - ε) * ∑' a, |ν a - ν' a|`, the masses and `ε` being
read in `ℝ`. The minorization forces `ε ≤ 1`. -/
theorem tsum_abs_bind_sub_le (ν ν' : PMF α) {K : α → PMF β} {ρ : PMF β} {ε : ℝ≥0∞}
    (hK : ∀ a b, ε * ρ b ≤ K a b) :
    ∑' b, |(ν.bind K b).toReal - (ν'.bind K b).toReal| ≤
      (1 - ε.toReal) * ∑' a, |(ν a).toReal - (ν' a).toReal| := by
  obtain ⟨a₀, -⟩ := ν.support_nonempty
  rw [← toReal_tsum_sub_add_sub, ← toReal_tsum_sub_add_sub, ← ENNReal.toReal_one,
    ← ENNReal.toReal_sub_of_le (le_one_of_forall_mul_le (hK a₀)) ENNReal.one_ne_top,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top) (tsum_sub_add_sub_ne_top ν ν'))
    (tsum_bind_sub_add_sub_le ν ν' hK)

/-- The map `ν ↦ ν.bind K` does not increase the `ℓ¹` distance between probability mass
functions: `∑' b, |(ν.bind K) b - (ν'.bind K) b| ≤ ∑' a, |ν a - ν' a|`, the masses being read in
`ℝ`. -/
theorem tsum_abs_bind_sub_le_tsum_abs_sub (ν ν' : PMF α) (K : α → PMF β) :
    ∑' b, |(ν.bind K b).toReal - (ν'.bind K b).toReal| ≤
      ∑' a, |(ν a).toReal - (ν' a).toReal| := by
  simpa using tsum_abs_bind_sub_le ν ν' (ρ := ν.bind K) (ε := 0) fun _ _ ↦ by simp

end PMF

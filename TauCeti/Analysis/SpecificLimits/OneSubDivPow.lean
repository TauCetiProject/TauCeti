/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The sequence `(1 - t/n)ⁿ`

Over any linearly ordered field, the sequence `(1 - t/n)ⁿ` increases in `n ≥ t`
(`TauCeti.monotoneOn_one_sub_div_pow`). For real `t` it tends to `e⁻ᵗ`, so
`1 - (1 - t/n)ⁿ` tends to `1 - e⁻ᵗ`
(`TauCeti.tendsto_one_sub_one_sub_div_pow`). Mathlib's `Real.one_sub_div_pow_le_exp_neg` bounds
`(1 - t/n)ⁿ` by `e⁻ᵗ` for `t ≤ n`. The monotonicity step `(1 - t/n)ⁿ ≤ (1 - t/(n + 1))ⁿ⁺¹` follows
from Bernoulli's inequality in the form `pow_add_mul_le_add_pow`.

If only `m u` tends to `0`, then `1 - (1 - u)ᵐ` is asymptotic to `m u`, whether or not `m`
tends to infinity (`TauCeti.isEquivalent_one_sub_one_sub_pow`). If `n → ∞` and `n u → 0`, then
`1 - (1 - u)ⁿ⁻ᵏ` is asymptotic to `n u` for every fixed `k`
(`TauCeti.isEquivalent_one_sub_one_sub_pow_sub`).
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

/-- For `t ≤ n`, `(1 - t/n)ⁿ ≤ (1 - t/(n + 1))ⁿ⁺¹`. -/
theorem one_sub_div_pow_le_succ {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {t : K} (ht : t ≤ n) :
    (1 - t / n) ^ n ≤ (1 - t / (n + 1 : ℕ)) ^ (n + 1) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simpa using ht
  set x := 1 - t / n
  set y := 1 - t / (n + 1 : ℕ)
  have hx : 0 ≤ x := sub_nonneg.mpr ((div_le_one (by positivity)).mpr ht)
  have hy : 0 ≤ y := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (ht.trans (Nat.cast_le.mpr n.le_succ)))
  have h : x + ↑(n + 1) * (y - x) = 1 := by
    simp only [x, y, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hB := pow_add_mul_le_add_pow (b := y - x) hx (by linarith) (n + 1)
  calc
    x ^ n = x ^ n * (x + ↑(n + 1) * (y - x)) := by rw [h, mul_one]
    _ = x ^ (n + 1) + ↑(n + 1) * x ^ n * (y - x) := by ring
    _ ≤ y ^ (n + 1) := by simpa only [Nat.add_sub_cancel, add_sub_cancel] using hB

/-- The sequence `(1 - t/n)ⁿ` increases in `n ≥ t`. -/
theorem monotoneOn_one_sub_div_pow {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (t : K) :
    MonotoneOn (fun n : ℕ ↦ (1 - t / n) ^ n) {n | t ≤ n} := by
  intro i hi j _ hij
  refine monotoneOn_nat_Ici_of_le_succ (f := fun n : ℕ ↦ (1 - t / n) ^ n) (k := i)
    (fun n hn ↦ ?_) (Nat.le_refl i) hij hij
  exact one_sub_div_pow_le_succ (le_trans (hi : t ≤ i) (Nat.cast_le.mpr hn))

/-- The sequence `1 - (1 - t/n)ⁿ` tends to `1 - e⁻ᵗ`. For `t = 1` its terms are the probabilities
of drawing a fixed one of `n` indices at least once in `n` uniform draws. -/
theorem tendsto_one_sub_one_sub_div_pow (t : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 - (1 - t / n) ^ n) atTop (𝓝 (1 - Real.exp (-t))) := by
  refine tendsto_const_nhds.sub ?_
  exact (Real.tendsto_one_add_div_pow_exp (-t)).congr fun _ ↦ by rw [neg_div, ← sub_eq_add_neg]

/-- If `m u → 0`, then `1 - (1 - u)ᵐ` is asymptotic to `m u`. For `0 ≤ u ≤ 1` this says that the
probability of at least one success in `m` independent trials is asymptotic to the mean number of
successes, when the latter tends to `0`. -/
theorem isEquivalent_one_sub_one_sub_pow {ι : Type*} {l : Filter ι} {m : ι → ℕ} {u : ι → ℝ}
    (h : Tendsto (fun i ↦ m i * u i) l (𝓝 0)) :
    (fun i ↦ 1 - (1 - u i) ^ m i) ~[l] fun i ↦ m i * u i := by
  have hsq : (fun i ↦ (m i * u i) ^ 2) =o[l] fun i ↦ m i * u i := by
    simpa [Function.comp_def] using (isLittleO_pow_id one_lt_two).comp_tendsto h
  refine (IsBigO.of_bound 1 ?_).trans_isLittleO hsq
  filter_upwards [h.abs.eventually_le_const (by simp : |(0 : ℝ)| < 1)] with i hmu
  rcases (m i).eq_zero_or_pos with hm | hm
  · simp [hm]
  have hu : |u i| ≤ 1 := by
    rw [abs_mul, Nat.abs_cast] at hmu
    exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hm)).trans hmu
  obtain ⟨-, hu₁⟩ := abs_le.1 hu
  have hlow := one_add_mul_le_pow (a := -u i) (by linarith) (m i)
  rw [← sub_eq_add_neg] at hlow
  have hup : (1 - u i) ^ m i ≤ Real.exp (-(m i * u i)) := by
    rw [← mul_neg, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (sub_nonneg.2 hu₁) (Real.one_sub_le_exp_neg _) _
  have hexp := abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(m i * u i)) (by rwa [abs_neg]))
  rw [one_mul, Pi.sub_apply, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), abs_le]
  constructor <;> linarith [hexp.2, sq_nonneg (m i * u i)]

/-- Lowering the exponent by a constant does not change the asymptotics of
`TauCeti.isEquivalent_one_sub_one_sub_pow` when it tends to infinity: if `n → ∞` and `n u → 0`,
then `1 - (1 - u)ⁿ⁻ᵏ` is asymptotic to `n u`. -/
theorem isEquivalent_one_sub_one_sub_pow_sub {ι : Type*} {l : Filter ι} {n : ι → ℕ} {u : ι → ℝ}
    (hn : Tendsto n l atTop) (h : Tendsto (fun i ↦ n i * u i) l (𝓝 0)) (k : ℕ) :
    (fun i ↦ 1 - (1 - u i) ^ (n i - k)) ~[l] fun i ↦ n i * u i := by
  have hn' : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hsub : (fun i ↦ ((n i - k : ℕ) : ℝ)) ~[l] fun i ↦ (n i : ℝ) := by
    have hk : (fun _ ↦ -(k : ℝ)) =o[l] fun i ↦ (n i : ℝ) :=
      isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp hn'))
    refine hk.congr' ?_ .rfl
    filter_upwards [hn.eventually_ge_atTop k] with i hi
    rw [Pi.sub_apply, Nat.cast_sub hi]
    ring
  have hmul : (fun i ↦ ((n i - k : ℕ) : ℝ) * u i) ~[l] fun i ↦ n i * u i :=
    hsub.mul (.refl (u := u))
  exact (isEquivalent_one_sub_one_sub_pow (hmul.symm.tendsto_nhds h)).trans hmul

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.TiltedLaw.Basic
import TauCeti.Analysis.Analytic.ENNRealSeries

/-!
# The mean of the tilted laws of a weight sequence

For weights `w : ℕ → ℝ≥0∞`, write `Φ(t) = ∑ w_k t^k` and let `Ψ(t)` be the mean
`∑ k w_k t^k / Φ(t) ∈ [0, ∞]` of the tilted law `TauCeti.Probability.tiltedLaw w t`. This file
studies `Ψ` as a function of `t`, following Janson, Lemma 3.1. Where `Φ` is finite, `Ψ` is
monotone, strictly when `w` charges two integers, and it is continuous when `w_0 ≠ 0`. This
includes the radius of convergence `ρ` of `Φ` when `Φ(ρ) < ∞`, although `Ψ(ρ)` may be infinite.

For finite weights, `ρ` is Mathlib's radius of convergence of the scalar series
`FormalMultilinearSeries.ofScalars ℝ w`. Janson's parameter `ν(w)` is the limit of `Ψ(t)` as
`t ↑ ρ` when `ρ > 0`, and it is `0` when `ρ = 0`. Where `Φ(t) = ∞` the tilted law is the zero
measure and `Ψ(t) = 0`. Hence in both cases `ν(w)` is the supremum `⨆ t, Ψ(t)` over all
`t ∈ [0, ∞]`, which is how it is written here. When `w_0 ≠ 0` and `w_k ≠ 0` for some `k ≥ 2`, it
decides whether some tilted law has mean one; see
`TauCeti.Probability.GaltonWatson.TiltedLaw.Critical`.

## Main results

* `TauCeti.Probability.strictMonoOn_offspringMean_tiltedLaw`,
  `TauCeti.Probability.monotoneOn_offspringMean_tiltedLaw`: monotonicity of `Ψ`.
* `TauCeti.Probability.eq_of_offspringMean_tiltedLaw_eq`: a nonzero mean determines the parameter
  when `w` charges two integers.
* `TauCeti.Probability.continuousOn_offspringMean_tiltedLaw`: continuity of `Ψ`.
* `TauCeti.Probability.exists_offspringMean_tiltedLaw_eq`: when `w_0 ≠ 0`, every value below
  `⨆ t, Ψ(t)` is the mean of a tilted law.
* `TauCeti.Probability.iSup_offspringMean_tiltedLaw_eq_top`: `⨆ t, Ψ(t) = ∞` when `Φ` is finite
  before a finite point `T > 0` and infinite at `T`.
* `TauCeti.Probability.iSup_offspringMean_tiltedLaw_eq_iSup`: when `Φ` is finite on `[0, ∞)`,
  `⨆ t, Ψ(t)` is the supremum of the `k` with `w_k ≠ 0`.
* `TauCeti.Probability.offspringMean_tiltedLaw_eq_iSup_of_isGreatest`: `Ψ(T) = ⨆ t, Ψ(t)` when `T`
  is the largest parameter at which `Φ` is finite.
* `TauCeti.Probability.iSup_offspringMean_tiltedLaw_eq_zero_iff`: for finite weights,
  `⨆ t, Ψ(t) = 0` exactly when `ρ = 0` or `w` charges no positive integer.
* `TauCeti.Probability.iSup_offspringMean_tiltedLaw_eq_iSup_lt_radius`: for finite weights,
  `⨆ t, Ψ(t)` is the supremum of `Ψ(t)` over `t < ρ`.
* `TauCeti.Probability.tendsto_offspringMean_tiltedLaw_nhdsLT_radius`,
  `TauCeti.Probability.offspringMean_tiltedLaw_radius`: for finite weights, `⨆ t, Ψ(t)` is the
  limit of `Ψ` at `ρ` from the left when `ρ > 0`, and equals `Ψ(ρ)` when `Φ(ρ) < ∞`.
* `TauCeti.Probability.offspringMean_tiltedLaw_ofReal`: `Ψ(t) = t Φ'(t) / Φ(t)` for `t < ρ`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), (3.5)–(3.12) and Lemma 3.1, pp. 7–8.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {w : ℕ → ℝ≥0∞} {s t T : ℝ≥0∞}

/-! ### Degenerate parameters -/

/-- The tilted law at `0` has mean zero: it is the point mass at `0`, or the zero measure when
`w_0` is `0` or `∞`. -/
@[simp]
theorem offspringMean_tiltedLaw_zero (w : ℕ → ℝ≥0∞) : (tiltedLaw w 0).offspringMean = 0 := by
  have h (k : ℕ) : (k : ℝ≥0∞) * w k * 0 ^ k = 0 := by cases k <;> simp
  simp [offspringMean_tiltedLaw, h]

/-- Where `Φ(t) = ∞`, the tilted law is the zero measure and its mean is zero. -/
theorem offspringMean_tiltedLaw_of_tsum_eq_top (h : ∑' k, w k * t ^ k = ∞) :
    (tiltedLaw w t).offspringMean = 0 := by
  rw [offspringMean_tiltedLaw, h, ENNReal.div_top]

/-- A tilted law of nonzero mean has a parameter `t ≠ 0` with `0 < Φ(t) < ∞`; in particular it is
a probability measure. -/
theorem ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero
    (h : (tiltedLaw w t).offspringMean ≠ 0) :
    t ≠ 0 ∧ ∑' k, w k * t ^ k ≠ 0 ∧ ∑' k, w k * t ^ k ≠ ∞ := by
  refine ⟨?_, fun h0 ↦ h ?_, fun htop ↦ h (offspringMean_tiltedLaw_of_tsum_eq_top htop)⟩
  · rintro rfl
    exact h (offspringMean_tiltedLaw_zero w)
  · have hk : ∀ k, w k * t ^ k = 0 := by simpa using h0
    simp [offspringMean_tiltedLaw, mul_assoc, hk]

/-- The mean of the tilted law at `t` is zero when `w` charges no positive integer. -/
theorem offspringMean_tiltedLaw_eq_zero (h : ∀ k ≠ 0, w k = 0) (t : ℝ≥0∞) :
    (tiltedLaw w t).offspringMean = 0 := by
  have hk (k : ℕ) : (k : ℝ≥0∞) * w k * t ^ k = 0 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [h k hk]
  simp [offspringMean_tiltedLaw, hk]

/-- The mean of the tilted law at `t` is nonzero when `t ≠ 0`, `Φ(t) < ∞` and `w` charges a
positive integer. -/
theorem offspringMean_tiltedLaw_ne_zero {k : ℕ} (hk : k ≠ 0) (hwk : w k ≠ 0) (ht : t ≠ 0)
    (h : ∑' j, w j * t ^ j ≠ ∞) : (tiltedLaw w t).offspringMean ≠ 0 := by
  rw [offspringMean_tiltedLaw, ENNReal.div_ne_zero]
  refine ⟨fun h0 ↦ ?_, h⟩
  have := tsum_eq_zero_iff.1 h0 k
  simp [hk, hwk, ht] at this

/-! ### Monotonicity -/

/-- The symmetrized comparison of the terms of `(∑ k w_k s^k) Φ(t)` and `(∑ k w_k t^k) Φ(s)`. -/
private theorem natCast_mul_pow_mul_pow_add_le (hst : s ≤ t) (j k : ℕ) :
    (k : ℝ≥0∞) * (s ^ k * t ^ j) + j * (s ^ j * t ^ k) ≤
      k * (t ^ k * s ^ j) + j * (t ^ j * s ^ k) := by
  wlog hjk : j ≤ k generalizing j k
  · simpa only [add_comm] using this k j (le_of_not_ge hjk)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  calc ((j + d : ℕ) : ℝ≥0∞) * (s ^ (j + d) * t ^ j) + j * (s ^ j * t ^ (j + d))
      = (s * t) ^ j * (j * s ^ d + j * t ^ d + d * s ^ d) := by push_cast; ring
    _ ≤ (s * t) ^ j * (j * s ^ d + j * t ^ d + d * t ^ d) := by gcongr
    _ = _ := by push_cast; ring

/-- The symmetrized comparison is strict for distinct indices. -/
private theorem natCast_mul_pow_mul_pow_add_lt (hs : s ≠ 0) (ht : t ≠ ∞) (hst : s < t)
    {j k : ℕ} (hjk : j ≠ k) :
    (k : ℝ≥0∞) * (s ^ k * t ^ j) + j * (s ^ j * t ^ k) <
      k * (t ^ k * s ^ j) + j * (t ^ j * s ^ k) := by
  wlog h : j < k generalizing j k
  · simpa only [add_comm] using this hjk.symm (lt_of_le_of_ne (not_lt.1 h) hjk.symm)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.le
  have hd : d ≠ 0 := by lia
  have hs' : s ≠ ∞ := hst.ne_top
  have ht' : t ≠ 0 := hst.ne_bot
  calc ((j + d : ℕ) : ℝ≥0∞) * (s ^ (j + d) * t ^ j) + j * (s ^ j * t ^ (j + d))
      = (s * t) ^ j * (j * s ^ d + j * t ^ d + d * s ^ d) := by push_cast; ring
    _ < (s * t) ^ j * (j * s ^ d + j * t ^ d + d * t ^ d) := by
      refine ENNReal.mul_lt_mul_right (by positivity) (by finiteness) ?_
      refine ENNReal.add_lt_add_left (by finiteness) ?_
      exact ENNReal.mul_lt_mul_right (by exact_mod_cast hd) (by finiteness)
        (ENNReal.pow_lt_pow_left hd hst)
    _ = _ := by push_cast; ring

/-- The double series whose terms are compared above is twice a product of two series. -/
private theorem tsum_prod_eq_add_self (w : ℕ → ℝ≥0∞) (s t : ℝ≥0∞) :
    ∑' p : ℕ × ℕ, w p.1 * w p.2 * (p.2 * (s ^ p.2 * t ^ p.1) + p.1 * (s ^ p.1 * t ^ p.2)) =
      (∑' k, k * w k * s ^ k) * (∑' k, w k * t ^ k) +
        (∑' k, k * w k * s ^ k) * (∑' k, w k * t ^ k) := by
  simp only [mul_add, tsum_add]
  congr 1
  · rw [tsum_prod', tsum_comm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j ↦ by ring
  · rw [tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j ↦ by ring

/-- Where `Φ` is finite, the mean of the tilted law of `w` at `t` is monotone in `t`. -/
theorem monotoneOn_offspringMean_tiltedLaw (w : ℕ → ℝ≥0∞) :
    MonotoneOn (fun t ↦ (tiltedLaw w t).offspringMean) {t | ∑' k, w k * t ^ k ≠ ∞} := by
  intro s _ t ht hst
  by_cases h0 : (tiltedLaw w s).offspringMean = 0
  · simp [h0]
  obtain ⟨-, hΦs, -⟩ := ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero h0
  have hΦt : ∑' k, w k * t ^ k ≠ 0 :=
    (hΦs.bot_lt.trans_le (ENNReal.monotone_tsum_mul_pow w hst)).ne'
  simp only [offspringMean_tiltedLaw]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl hΦt) (Or.inl ht)]
  by_contra! hlt
  refine (ENNReal.add_lt_add hlt hlt).not_ge ?_
  rw [← tsum_prod_eq_add_self, ← tsum_prod_eq_add_self]
  exact tsum_le_tsum fun p ↦ mul_le_mul' le_rfl (natCast_mul_pow_mul_pow_add_le hst _ _)

/-- The mean of the tilted law at `s` is finite when `Φ` is finite at some `T > s`. -/
theorem offspringMean_tiltedLaw_lt_top (hs : s < T) (h : ∑' k, w k * T ^ k ≠ ∞) :
    (tiltedLaw w s).offspringMean < ∞ := by
  by_cases h0 : (tiltedLaw w s).offspringMean = 0
  · simp [h0]
  rw [offspringMean_tiltedLaw]
  exact ENNReal.div_lt_top (ENNReal.tsum_natCast_mul_mul_pow_ne_top hs h)
    (ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero h0).2.1

/-- Where `Φ` is finite, the mean of the tilted law of `w` at `t` is strictly increasing in `t`,
provided that `w` charges at least two integers. -/
theorem strictMonoOn_offspringMean_tiltedLaw {i j : ℕ} (hij : i ≠ j) (hi : w i ≠ 0)
    (hj : w j ≠ 0) :
    StrictMonoOn (fun t ↦ (tiltedLaw w t).offspringMean) {t | ∑' k, w k * t ^ k ≠ ∞} := by
  -- one of the two charged integers is positive, so `Φ(∞) = ∞`
  obtain ⟨k, hk, hwk⟩ : ∃ k, k ≠ 0 ∧ w k ≠ 0 := by
    rcases eq_or_ne i 0 with rfl | h
    exacts [⟨j, hij.symm, hj⟩, ⟨i, h, hi⟩]
  intro s hs t ht hst
  rcases eq_or_ne s 0 with rfl | hs0
  · simpa [pos_iff_ne_zero] using offspringMean_tiltedLaw_ne_zero hk hwk hst.ne' ht
  have htop : t ≠ ∞ := by
    rintro rfl
    exact ne_top_of_tsum_ne_top ht k (by simp [hk, hwk])
  have hterm (n : ℕ) : w n ≠ ∞ := fun hn ↦
    ne_top_of_tsum_ne_top hs n (by simp [hn, hs0])
  have hN := ENNReal.tsum_natCast_mul_mul_pow_ne_top hst ht
  simp only [offspringMean_tiltedLaw]
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.tsum_mul_pow_ne_zero hwk hs0)) (Or.inl hs),
    ← ENNReal.mul_div_right_comm,
    ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.tsum_mul_pow_ne_zero hwk hst.ne_bot)) (Or.inl ht)]
  by_contra! hle
  refine (add_le_add hle hle).not_gt ?_
  have hfin := ENNReal.mul_ne_top hN ht
  rw [← tsum_prod_eq_add_self, ← tsum_prod_eq_add_self]
  refine ENNReal.tsum_lt_tsum (i := (i, j)) ?_ (fun p ↦
    mul_le_mul' le_rfl (natCast_mul_pow_mul_pow_add_le hst.le _ _)) ?_
  · rw [tsum_prod_eq_add_self]
    exact ENNReal.add_ne_top.2 ⟨hfin, hfin⟩
  · exact ENNReal.mul_lt_mul_right (mul_ne_zero hi hj) (ENNReal.mul_ne_top (hterm i) (hterm j))
      (natCast_mul_pow_mul_pow_add_lt hs0 htop hst hij)

/-- If `w` charges two distinct integers, then tilted laws of `w` with the same nonzero mean have
the same parameter. -/
theorem eq_of_offspringMean_tiltedLaw_eq {i j : ℕ} (hij : i ≠ j) (hi : w i ≠ 0) (hj : w j ≠ 0)
    {s t : ℝ≥0∞} (h : (tiltedLaw w s).offspringMean = (tiltedLaw w t).offspringMean)
    (hs : (tiltedLaw w s).offspringMean ≠ 0) : s = t :=
  (strictMonoOn_offspringMean_tiltedLaw hij hi hj).injOn
    (ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero hs).2.2
    (ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero (h ▸ hs)).2.2 h

/-! ### Continuity -/

/-- The mean of the tilted law is left-continuous at every point where `Φ` is finite, also when
the mean at that point is infinite. -/
theorem tendsto_offspringMean_tiltedLaw_nhdsLT (h : ∑' k, w k * T ^ k ≠ ∞) :
    Tendsto (fun t ↦ (tiltedLaw w t).offspringMean) (𝓝[<] T)
      (𝓝 (tiltedLaw w T).offspringMean) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  by_cases hw : ∀ k, w k = 0
  · simpa [offspringMean_tiltedLaw_eq_zero fun k _ ↦ hw k] using tendsto_const_nhds
  obtain ⟨k, hk⟩ := not_forall.1 hw
  simp only [offspringMean_tiltedLaw]
  exact ENNReal.Tendsto.div (ENNReal.tendsto_tsum_mul_pow_nhdsLT _ T)
    (Or.inr (ENNReal.tsum_mul_pow_ne_zero hk hT)) (ENNReal.tendsto_tsum_mul_pow_nhdsLT w T)
    (Or.inl h)

/-- When `w_0 ≠ 0`, the mean of the tilted law of `w` at `t` is a continuous function of `t`, with
values in `[0, ∞]`, on the set where `Φ` is finite. -/
theorem continuousOn_offspringMean_tiltedLaw (h0 : w 0 ≠ 0) :
    ContinuousOn (fun t ↦ (tiltedLaw w t).offspringMean) {t | ∑' k, w k * t ^ k ≠ ∞} := by
  intro t ht
  by_cases hlt : ∃ T, t < T ∧ ∑' k, w k * T ^ k ≠ ∞
  · -- away from the last point of convergence, both series are continuous near `t`
    obtain ⟨T, htT, hT⟩ := hlt
    obtain ⟨u, htu, huT⟩ := exists_between htT
    have hΦ : ∑' k, w k * t ^ k ≠ 0 := fun h ↦ by
      simpa [h0] using tsum_eq_zero_iff.1 h 0
    have hu : Iic u ∈ 𝓝 t := Iic_mem_nhds htu
    simp only [offspringMean_tiltedLaw]
    refine ContinuousAt.continuousWithinAt ?_
    exact ENNReal.Tendsto.div
      ((ENNReal.continuousOn_tsum_mul_pow
        (ENNReal.tsum_natCast_mul_mul_pow_ne_top huT hT)).continuousAt hu)
      (Or.inr hΦ)
      ((ENNReal.continuousOn_tsum_mul_pow
        (ne_top_of_le_ne_top hT (ENNReal.monotone_tsum_mul_pow w huT.le))).continuousAt hu)
      (Or.inl ht)
  · -- at the last point of convergence, the domain lies to the left
    push Not at hlt
    have hsub : {t | ∑' k, w k * t ^ k ≠ ∞} ⊆ Iic t := fun u hu ↦ not_lt.1 fun h ↦ hu (hlt u h)
    refine ContinuousWithinAt.mono ?_ hsub
    rw [← continuousWithinAt_Iio_iff_Iic]
    exact tendsto_offspringMean_tiltedLaw_nhdsLT ht

/-- When `w_0 ≠ 0`, every value below the supremum of the means of the tilted laws of `w` is the
mean of a tilted law. -/
theorem exists_offspringMean_tiltedLaw_eq (h0 : w 0 ≠ 0) {x : ℝ≥0∞}
    (hx : x < ⨆ t, (tiltedLaw w t).offspringMean) :
    ∃ t, (tiltedLaw w t).offspringMean = x := by
  obtain ⟨T, hT⟩ := lt_iSup_iff.1 hx
  have hΦ := (ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero hT.ne_bot).2.2
  have hsub : Icc 0 T ⊆ {t | ∑' k, w k * t ^ k ≠ ∞} := fun t ht ↦
    ne_top_of_le_ne_top hΦ (ENNReal.monotone_tsum_mul_pow w ht.2)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le : 0 ≤ T)
    ((continuousOn_offspringMean_tiltedLaw h0).mono hsub) ⟨by simp, hT.le⟩
  exact ⟨t, ht⟩

/-! ### The supremum of the means -/

/-- If the mean of the tilted law at `t` is at most `x`, then the terms of index less than `n` make
up at least the proportion `(n - x) / n` of `Φ(t)`. -/
private theorem natCast_sub_mul_tsum_le {x : ℝ≥0∞} (hΦ : ∑' k, w k * t ^ k ≠ ∞)
    (h : (tiltedLaw w t).offspringMean ≤ x) (n : ℕ) :
    (n - x) * ∑' k, w k * t ^ k ≤ n * ∑ k ∈ Finset.range n, w k * t ^ k := by
  have hN : ∑' k, k * w k * t ^ k ≤ x * ∑' k, w k * t ^ k := by
    by_cases h0 : ∑' k, w k * t ^ k = 0
    · have hk : ∀ k, w k * t ^ k = 0 := by simpa using h0
      simp [mul_assoc, hk]
    · rwa [offspringMean_tiltedLaw, ENNReal.div_le_iff h0 hΦ] at h
  rw [ENNReal.sub_mul fun _ _ ↦ hΦ, tsub_le_iff_left]
  refine le_trans ?_ (add_le_add_left hN _)
  rw [← ENNReal.tsum_mul_left, Finset.mul_sum, sum_eq_tsum_indicator, ← tsum_add]
  refine tsum_le_tsum fun k ↦ ?_
  simp only [Set.indicator_apply, Finset.coe_range, mem_Iio]
  split_ifs with hk
  · exact le_add_self
  · rw [add_zero, mul_assoc]
    gcongr
    exact not_lt.1 hk

/-- If `T` is the largest parameter at which `Φ` is finite, then the mean of the tilted law at `T`
is the supremum of the means of all tilted laws of `w`. -/
theorem offspringMean_tiltedLaw_eq_iSup_of_isGreatest
    (h : IsGreatest {t | ∑' k, w k * t ^ k ≠ ∞} T) :
    (tiltedLaw w T).offspringMean = ⨆ t, (tiltedLaw w t).offspringMean := by
  refine le_antisymm (le_iSup (fun t ↦ (tiltedLaw w t).offspringMean) T) (iSup_le fun t ↦ ?_)
  by_cases ht : ∑' k, w k * t ^ k = ∞
  · simp [offspringMean_tiltedLaw_of_tsum_eq_top ht]
  · exact monotoneOn_offspringMean_tiltedLaw w ht h.1 (h.2 ht)

/-- If `Φ` is finite on `[0, T)` and infinite at a point `0 < T < ∞`, then the means of the tilted
laws of `w` are unbounded (Janson, Lemma 3.1 (iv)). -/
theorem iSup_offspringMean_tiltedLaw_eq_top (hT0 : T ≠ 0) (hT : T ≠ ∞)
    (h : ∀ t < T, ∑' k, w k * t ^ k ≠ ∞) (hΦ : ∑' k, w k * T ^ k = ∞) :
    ⨆ t, (tiltedLaw w t).offspringMean = ∞ := by
  by_contra hS
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hS
  have hn0 : (n : ℝ≥0∞) - ⨆ t, (tiltedLaw w t).offspringMean ≠ 0 := (tsub_pos_of_lt hn).ne'
  -- the partial sum of index `n` at `T` is finite, and bounds `Φ` on `[0, T)`
  have hC : ∑ k ∈ Finset.range n, w k * T ^ k ≠ ∞ := by
    obtain ⟨u, hu0, huT⟩ := exists_between hT0.bot_lt
    refine ENNReal.sum_ne_top.2 fun k _ ↦ ENNReal.mul_ne_top (fun hk ↦ ?_) (by finiteness)
    exact ne_top_of_tsum_ne_top (h u huT) k
      (by rw [hk, ENNReal.top_mul (pow_ne_zero k hu0.ne')])
  have hbound : ∀ᶠ t in 𝓝[<] T, ∑' k, w k * t ^ k ≤
      n * (∑ k ∈ Finset.range n, w k * T ^ k) /
        (n - ⨆ t, (tiltedLaw w t).offspringMean) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (by finiteness)), mul_comm]
    refine (natCast_sub_mul_tsum_le (h t ht)
      (le_iSup (fun t ↦ (tiltedLaw w t).offspringMean) t) n).trans ?_
    gcongr
    exact ht.le
  have : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0.bot_lt⟩
  have hle := le_of_tendsto (ENNReal.tendsto_tsum_mul_pow_nhdsLT w T) hbound
  rw [hΦ, top_le_iff] at hle
  exact ENNReal.div_ne_top (by finiteness) hn0 hle

/-- If `Φ` is finite on `[0, ∞)`, then every integer that `w` charges is at most the supremum of the
means of the tilted laws of `w`. -/
private theorem natCast_le_iSup_offspringMean_tiltedLaw (h : ∀ t ≠ ∞, ∑' k, w k * t ^ k ≠ ∞)
    {k : ℕ} (hwk : w k ≠ 0) : (k : ℝ≥0∞) ≤ ⨆ t, (tiltedLaw w t).offspringMean := by
  by_contra! hS
  have hS0 : (k : ℝ≥0∞) - ⨆ t, (tiltedLaw w t).offspringMean ≠ 0 := (tsub_pos_of_lt hS).ne'
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero (by rintro rfl; simp at hS)
  have hw (j : ℕ) : w j ≠ ∞ := by
    simpa using ne_top_of_tsum_ne_top (h 1 ENNReal.one_ne_top) j
  -- if all means stay below `m + 1`, then `w_{m + 1} t^{m + 1}` is at most a multiple of `t^m`
  set c := ((m + 1 : ℕ) - ⨆ t, (tiltedLaw w t).offspringMean) * w (m + 1) with hc
  set A := (m + 1 : ℕ) * ∑ j ∈ Finset.range (m + 1), w j with hA
  have hc0 : c ≠ 0 := mul_ne_zero hS0 hwk
  have hAtop : A ≠ ∞ := ENNReal.mul_ne_top (by finiteness) (ENNReal.sum_ne_top.2 fun j _ ↦ hw j)
  have hle (t : ℝ≥0∞) (h1 : 1 ≤ t) (ht : t ≠ ∞) : c * t ≤ A := by
    have ht0 : t ^ m ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le h1).ne'
    rw [← ENNReal.mul_le_mul_iff_left ht0 (by finiteness)]
    calc c * t * t ^ m
        = ((m + 1 : ℕ) - ⨆ t, (tiltedLaw w t).offspringMean) * (w (m + 1) * t ^ (m + 1)) := by
          rw [hc]; ring
      _ ≤ ((m + 1 : ℕ) - ⨆ t, (tiltedLaw w t).offspringMean) * ∑' j, w j * t ^ j := by
          gcongr
          exact le_tsum (fun j ↦ w j * t ^ j) (m + 1)
      _ ≤ (m + 1 : ℕ) * ∑ j ∈ Finset.range (m + 1), w j * t ^ j :=
          natCast_sub_mul_tsum_le (h t ht) (le_iSup (fun t ↦ (tiltedLaw w t).offspringMean) t) _
      _ ≤ (m + 1 : ℕ) * ∑ j ∈ Finset.range (m + 1), w j * t ^ m := by
          gcongr with j hj
          exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      _ = A * t ^ m := by rw [hA, ← Finset.sum_mul, mul_assoc]
  -- which fails for large `t`
  have hAc : A / c ≠ ∞ := ENNReal.div_ne_top hAtop hc0
  have := hle (1 + A / c) le_self_add (by finiteness)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inr hAtop)] at this
  exact this.not_gt (by simpa [add_comm] using ENNReal.lt_add_right hAc one_ne_zero)

/-- If `Φ` is finite on `[0, ∞)`, then the supremum of the means of the tilted laws of `w` is the
supremum of the integers that `w` charges (Janson, Lemma 3.1 (v)). -/
theorem iSup_offspringMean_tiltedLaw_eq_iSup (h : ∀ t ≠ ∞, ∑' k, w k * t ^ k ≠ ∞) :
    ⨆ t, (tiltedLaw w t).offspringMean = ⨆ k, ⨆ _ : w k ≠ 0, (k : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup₂_le fun k hwk ↦ natCast_le_iSup_offspringMean_tiltedLaw h hwk)
  refine iSup_le fun t ↦ ?_
  rw [offspringMean_tiltedLaw]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  by_cases hk : w k = 0
  · simp [hk]
  · rw [mul_assoc]
    gcongr
    exact le_iSup₂ (f := fun (k : ℕ) (_ : w k ≠ 0) ↦ (k : ℝ≥0∞)) k hk

/-! ### Values at the radius of convergence -/

/-- For finite weights, all tilted laws have mean zero exactly when the radius of convergence of
`∑ w_k t^k` is zero or `w` charges no positive integer. -/
theorem iSup_offspringMean_tiltedLaw_eq_zero_iff {w : ℕ → ℝ≥0} :
    ⨆ t, (tiltedLaw (fun k ↦ w k) t).offspringMean = 0 ↔
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (w k : ℝ)).radius = 0 ∨
        ∀ k ≠ 0, w k = 0 := by
  constructor
  · intro h
    by_contra! hcon
    obtain ⟨hρ, k, hk, hwk⟩ := hcon
    obtain ⟨t, ht0, ht⟩ := exists_between hρ.bot_lt
    exact offspringMean_tiltedLaw_ne_zero hk (ENNReal.coe_ne_zero.2 hwk) ht0.ne'
      (ENNReal.tsum_coe_mul_pow_ne_top_of_lt_radius ht) (ENNReal.iSup_eq_zero.1 h t)
  · rintro (h | h) <;> refine ENNReal.iSup_eq_zero.2 fun t ↦ ?_
    · by_contra hne
      obtain ⟨ht, -, htop⟩ := ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero hne
      exact ht (nonpos_iff_eq_zero.1
        (h ▸ ENNReal.le_radius_of_tsum_coe_mul_pow_ne_top htop))
    · exact offspringMean_tiltedLaw_eq_zero (fun k hk ↦ by simp [h k hk]) t

/-- For finite weights, the supremum of the means of all tilted laws is the supremum over the
parameters strictly below the radius of convergence of `∑ w_k t^k`. Both are zero when the radius
is zero. -/
theorem iSup_offspringMean_tiltedLaw_eq_iSup_lt_radius (w : ℕ → ℝ≥0) :
    ⨆ t, (tiltedLaw (fun k ↦ w k) t).offspringMean =
      ⨆ t < (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (w k : ℝ)).radius,
        (tiltedLaw (fun k ↦ w k) t).offspringMean := by
  set ρ := (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (w k : ℝ)).radius with hρ
  rcases eq_or_ne ρ 0 with h0 | h0
  · simp [iSup_offspringMean_tiltedLaw_eq_zero_iff.2 (Or.inl h0), h0]
  have : (𝓝[<] ρ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0.bot_lt⟩
  have hle : ∀ t < ρ, (tiltedLaw (fun k ↦ w k) t).offspringMean ≤
      ⨆ s < ρ, (tiltedLaw (fun k ↦ w k) s).offspringMean := fun t ht ↦
    le_iSup₂ (f := fun s (_ : s < ρ) ↦ (tiltedLaw (fun k ↦ w k) s).offspringMean) t ht
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup₂_le fun t _ ↦
    le_iSup (fun t ↦ (tiltedLaw (fun k ↦ w k) t).offspringMean) t)
  by_cases htop : ∑' k, (w k : ℝ≥0∞) * t ^ k = ∞
  · simp [offspringMean_tiltedLaw_of_tsum_eq_top htop]
  rcases (ENNReal.le_radius_of_tsum_coe_mul_pow_ne_top htop).lt_or_eq with ht | ht
  · exact hle t ht
  · rw [← hρ] at ht
    subst ht
    exact le_of_tendsto (tendsto_offspringMean_tiltedLaw_nhdsLT htop)
      (eventually_mem_nhdsWithin.mono hle)

/-- For finite weights, the mean of the tilted law at `t` converges, as `t` increases to the radius
of convergence `ρ` of `∑ w_k t^k`, to the supremum of the means of all tilted laws. When `ρ > 0`,
this limit is Janson's `ν(w)`, (3.10)–(3.12). When `ρ = 0` there is no `t < ρ` and the statement is
void; the supremum is then zero by `iSup_offspringMean_tiltedLaw_eq_zero_iff`. -/
theorem tendsto_offspringMean_tiltedLaw_nhdsLT_radius (w : ℕ → ℝ≥0) :
    Tendsto (fun t ↦ (tiltedLaw (fun k ↦ w k) t).offspringMean)
      (𝓝[<] (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (w k : ℝ)).radius)
      (𝓝 (⨆ t, (tiltedLaw (fun k ↦ w k) t).offspringMean)) := by
  rw [iSup_offspringMean_tiltedLaw_eq_iSup_lt_radius]
  simpa only [sSup_image, mem_Iio] using ((monotoneOn_offspringMean_tiltedLaw _).mono
    fun t ht ↦ ENNReal.tsum_coe_mul_pow_ne_top_of_lt_radius ht).tendsto_nhdsLT
      (OrderTop.bddAbove _)

/-- For finite weights whose series `∑ w_k t^k` converges at its radius of convergence, the mean of
the tilted law there is the largest of the means of the tilted laws. -/
theorem offspringMean_tiltedLaw_radius {w : ℕ → ℝ≥0}
    (h : ∑' k, (w k : ℝ≥0∞) *
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (w k : ℝ)).radius ^ k ≠ ∞) :
    (tiltedLaw (fun k ↦ w k)
        (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (w k : ℝ)).radius).offspringMean =
      ⨆ t, (tiltedLaw (fun k ↦ w k) t).offspringMean :=
  offspringMean_tiltedLaw_eq_iSup_of_isGreatest
    ⟨h, fun _ ht ↦ ENNReal.le_radius_of_tsum_coe_mul_pow_ne_top ht⟩

/-- Inside the disc of convergence of the real power series `Φ(x) = ∑ w_k x^k`, the mean of the
tilted law at `t` is `t Φ'(t) / Φ(t)`. -/
theorem offspringMean_tiltedLaw_ofReal (w : ℕ → ℝ≥0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ENNReal.ofReal t < (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (w k : ℝ)).radius) :
    (tiltedLaw (fun k ↦ w k) (ENNReal.ofReal t)).offspringMean =
      ENNReal.ofReal (t * deriv (fun x : ℝ ↦ ∑' k, (w k : ℝ) * x ^ k) t /
        ∑' k, (w k : ℝ) * t ^ k) := by
  have hf := hasFPowerSeriesOnBall_tsum_mul_pow (fun k ↦ (w k : ℝ)) (bot_le.trans_lt ht) le_rfl
  have hte : ‖t‖ₑ < (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (w k : ℝ)).radius := by
    rwa [Real.eNorm_of_nonneg ht0]
  have hN := hf.hasSum_mul_deriv_ofScalars hte
  have hΦ := (hf.hasSum_ofScalars hte).summable
  have hN' : ∑' k : ℕ, (k : ℝ≥0∞) * w k * ENNReal.ofReal t ^ k =
      ENNReal.ofReal (t * deriv (fun x : ℝ ↦ ∑' k, (w k : ℝ) * x ^ k) t) := by
    rw [← hN.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hN.summable]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow ht0, ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]
  have hΦ' : ∑' k : ℕ, (w k : ℝ≥0∞) * ENNReal.ofReal t ^ k =
      ENNReal.ofReal (∑' k, (w k : ℝ) * t ^ k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hΦ]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ht0, ENNReal.ofReal_coe_nnreal]
  rcases (tsum_nonneg fun k ↦ by positivity : 0 ≤ ∑' k, (w k : ℝ) * t ^ k).eq_or_lt with h0 | h0
  · rw [← h0, div_zero, ENNReal.ofReal_zero]
    by_contra hne
    exact (ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero hne).2.1 (by rw [hΦ', ← h0]; simp)
  · rw [offspringMean_tiltedLaw, hN', hΦ', ENNReal.ofReal_div_of_pos h0]

end TauCeti.Probability

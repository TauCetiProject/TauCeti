/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Processes with Hölder paths that avoid a point

Let `Y` be a process on a time interval `[a, b]` whose paths are almost surely Hölder continuous
with exponent `γ`, and suppose that at each time the probability that `Y t` lies within `ε` of a
point `x` is at most `C ε ^ p`, with the same `C` for all times. If `γ p > 1`, then almost surely
the path never hits `x`. Indeed `m` times spaced by `1 / m` suffice to detect a visit to `x` up to
the error `K m ^ (-γ)`, and the sum of the `O(m)` probabilities `C (K m ^ (-γ)) ^ p` tends to `0`.

For paths of Brownian regularity, `γ` may be any exponent below `1 / 2`, so the condition is that
`p > 2` for some exponent `p` of the small-ball probabilities: the point has codimension above `2`.

## Main results

* `Filter.Eventually.ae_forall_edist_pos_of_measure_edist_le`: almost surely the path stays at a
  positive distance from `x` at every time of the interval.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [PseudoEMetricSpace E]
  {Y : ℝ≥0 → Ω → E} {x : E} {a b γ C : ℝ≥0} {p : ℝ}

/-- For paths that are Hölder continuous with constant `K` and exponent `γ`, the probability of
hitting `x` during `[a, b]` is at most the sum over a grid of mesh `1 / m` of the probabilities of
being within `K m ^ (-γ)` of `x`. -/
private theorem measure_holderOnWith_and_exists_edist_eq_zero_le
    (hC : ∀ t ∈ Icc a b, ∀ ε : ℝ≥0, P {ω | edist (Y t ω) x ≤ ε} ≤ C * (ε : ℝ≥0∞) ^ p)
    (K : ℝ≥0) {m : ℕ} (hm : 0 < m) :
    P {ω | HolderOnWith K γ (Y · ω) (Icc a b) ∧ ∃ t ∈ Icc a b, edist (Y t ω) x = 0} ≤
      ((⌊(b - a) * m⌋₊ + 1 : ℕ) : ℝ≥0∞) * (C * ((K * (m : ℝ≥0)⁻¹ ^ (γ : ℝ) : ℝ≥0) : ℝ≥0∞) ^ p) := by
  have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
  calc _ ≤ P (⋃ j ∈ Finset.range (⌊(b - a) * m⌋₊ + 1), {ω | a + j / m ∈ Icc a b ∧
        edist (Y (a + j / m) ω) x ≤ (K * (m : ℝ≥0)⁻¹ ^ (γ : ℝ) : ℝ≥0)}) := by
        refine measure_mono fun ω ⟨hK, t, ht, h0⟩ ↦ ?_
        -- the last grid point before the hitting time `t`
        obtain ⟨j, hj⟩ : ∃ j, j = ⌊(t - a) * m⌋₊ := ⟨_, rfl⟩
        have hat : a + (t - a) = t := add_tsub_cancel_of_le ht.1
        have hle : a + (j : ℝ≥0) / m ≤ t :=
          (add_le_add_right ((div_le_iff₀ hm').2 (hj ▸ Nat.floor_le zero_le)) a).trans_eq hat
        have hlt : t ≤ a + (j : ℝ≥0) / m + (m : ℝ≥0)⁻¹ := by
          rw [← one_div, add_assoc, ← add_div, ← hat]
          gcongr
          exact (le_div_iff₀ hm').2 (by simpa [hat, hj] using (Nat.lt_floor_add_one _).le)
        have hd : edist (a + (j : ℝ≥0) / m) t ≤ ((m : ℝ≥0)⁻¹ : ℝ≥0) := by
          rw [eDist_nnDist, ENNReal.coe_le_coe, NNReal.nnDist_eq, max_le_iff]
          exact ⟨(tsub_eq_zero_of_le hle).trans_le zero_le, tsub_le_iff_left.2 hlt⟩
        have hmem : a + (j : ℝ≥0) / m ∈ Icc a b := ⟨le_self_add, hle.trans ht.2⟩
        have hjm : j ∈ Finset.range (⌊(b - a) * m⌋₊ + 1) :=
          Finset.mem_range.2 (Nat.lt_succ_of_le (hj ▸ Nat.floor_le_floor (by gcongr; exact ht.2)))
        refine mem_biUnion hjm ⟨hmem, ?_⟩
        refine (edist_triangle _ (Y t ω) _).trans ?_
        rw [h0, add_zero, ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ γ.coe_nonneg]
        exact hK.edist_le_of_le hmem ht hd
    _ ≤ ∑ _j ∈ Finset.range (⌊(b - a) * m⌋₊ + 1),
        (C * ((K * (m : ℝ≥0)⁻¹ ^ (γ : ℝ) : ℝ≥0) : ℝ≥0∞) ^ p) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        by_cases hj : a + (j : ℝ≥0) / m ∈ Icc a b
        · simpa [hj] using hC _ hj (K * (m : ℝ≥0)⁻¹ ^ (γ : ℝ))
        · simp [hj]
    _ = _ := by simp

/-- **Avoiding a point.** Let the paths of `Y` be almost surely Hölder continuous on `[a, b]` with
exponent `γ` and a random constant, and suppose `P (edist (Y t) x ≤ ε) ≤ C ε ^ p` for all `t` in
`[a, b]` and all finite `ε`. If `γ p > 1`, then almost surely `Y t` is at a positive distance from
`x` for every `t` in `[a, b]`. No measurability of `Y` is needed. -/
theorem _root_.Filter.Eventually.ae_forall_edist_pos_of_measure_edist_le
    (hY : ∀ᵐ ω ∂P, ∃ K : ℝ≥0, HolderOnWith K γ (Y · ω) (Icc a b))
    (hC : ∀ t ∈ Icc a b, ∀ ε : ℝ≥0, P {ω | edist (Y t ω) x ≤ ε} ≤ C * (ε : ℝ≥0∞) ^ p)
    (hp : 1 < γ * p) : ∀ᵐ ω ∂P, ∀ t ∈ Icc a b, 0 < edist (Y t ω) x := by
  have hp0 : 0 ≤ p := (pos_of_mul_pos_right (one_pos.trans hp) γ.coe_nonneg).le
  have hnull (K : ℕ) :
      P {ω | HolderOnWith K γ (Y · ω) (Icc a b) ∧ ∃ t ∈ Icc a b, edist (Y t ω) x = 0} = 0 := by
    have hlim : Tendsto (fun m : ℕ ↦ (((b - a + 1) * (C * (K : ℝ≥0) ^ p) *
        (m : ℝ≥0) ^ (-(γ * p - 1)) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
      have hpow : Tendsto (fun m : ℕ ↦ (m : ℝ≥0) ^ (-(γ * p - 1))) atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (sub_pos.2 hp)).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using hpow.const_mul ((b - a + 1) * (C * (K : ℝ≥0) ^ p))
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [eventually_gt_atTop 0] with m hm
    refine (measure_holderOnWith_and_exists_edist_eq_zero_le hC K hm).trans ?_
    have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
    rw [← ENNReal.coe_rpow_of_nonneg _ hp0, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    have h1 : ((⌊(b - a) * m⌋₊ + 1 : ℕ) : ℝ≥0) ≤ (b - a + 1) * m := by
      rw [add_mul, one_mul, Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.floor_le zero_le) (by exact_mod_cast hm)
    have hrate : (m : ℝ≥0) * ((m : ℝ≥0)⁻¹ ^ (γ : ℝ)) ^ p = (m : ℝ≥0) ^ (-(γ * p - 1)) := by
      rw [← NNReal.rpow_mul, NNReal.inv_rpow, neg_sub, NNReal.rpow_sub hm'.ne',
        NNReal.rpow_one, div_eq_mul_inv]
    calc _ ≤ (b - a + 1) * m * (C * (K * (m : ℝ≥0)⁻¹ ^ (γ : ℝ)) ^ p) := by gcongr
      _ = _ := by rw [NNReal.mul_rpow, ← hrate]; ring
  filter_upwards [hY, ae_all_iff.2 fun K : ℕ ↦ measure_eq_zero_iff_ae_notMem.1 (hnull K)]
    with ω ⟨K, hK⟩ h t ht
  obtain ⟨k, hk⟩ := exists_nat_ge K
  exact pos_iff_ne_zero.2 fun h0 ↦ h k ⟨hK.mono_const hk, t, ht, h0⟩

end TauCeti.Probability

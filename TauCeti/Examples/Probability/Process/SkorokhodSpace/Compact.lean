/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Compact
import TauCeti.Probability.Process.SkorokhodSpace.Convergence

/-!
# Checks: relatively compact sets of càdlàg paths

These examples check the criterion `TauCeti.Cadlag.isCompact_closure_iff` on explicit real step
paths:

* the paths `1_{[1 + 1 / (n + 1), ∞)}` form a relatively compact set;
* the spikes `1_{[1, 1 + 1 / (n + 1))}` and the paths `1_{[1 / (n + 1), ∞)}` do not, since their
  moduli do not tend to `0` uniformly;
* the paths `n 1_{[1, ∞)}` do not either, although their moduli vanish for `δ < 1`: their values at
  time `1` are unbounded, so compact containment cannot be omitted;
* unit upward jumps at `1` and at `s ∈ (1, 7/4]` give modulus `1` for gaps `3/4` and horizon `3/2`,
  and modulus `0` when the two jumps coincide.
-/

open Filter Set TauCeti.Cadlag
open scoped ENNReal NNReal Topology

public section

namespace TauCeti.Examples.SkorokhodCompact

/-- If `f` oscillates by at most `c` on `[0, 1)` and on `[1, ∞)`, then a partition with a cut at `1`
bounds its modulus by `c` at every gap `δ < 1` and horizon `T > 0`. -/
theorem cadlagModulus_le_of_forall_edist_le {E : Type*} [PseudoEMetricSpace E] {f : ℝ≥0 → E}
    {δ T : ℝ≥0} {c : ℝ≥0∞} (hδ : δ < 1) (hT : 0 < T)
    (h₀ : ∀ s < 1, ∀ t < 1, edist (f s) (f t) ≤ c)
    (h₁ : ∀ s ≥ 1, ∀ t ≥ 1, edist (f s) (f t) ≤ c) : cadlagModulus f δ T ≤ c := by
  -- The partition `0 < 1 < T + 2` is admissible for the larger horizon `T + 1`.
  refine (monotoneOn_cadlagModulus f δ hT (mem_Ioi.2 (by positivity)) le_self_add).trans <|
    (cadlagModulus_le (n := 2) (T := T + 1)
      (p := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else T + 2)
      (by simp) (fun i hi ↦ ?_) (by simpa using hT) (by simp)).trans
      (iSup₂_le fun i hi ↦ Metric.ediam_image_le_iff.2 fun s hs t ht ↦ ?_)
  · interval_cases i
    · simpa using hδ
    · calc (1 : ℝ≥0) + δ < 1 + 1 := by gcongr
        _ = 2 := one_add_one_eq_two
        _ ≤ T + 2 := le_add_self
  · interval_cases i
    · exact h₀ s (by simpa using hs.2) t (by simpa using ht.2)
    · exact h₁ s (by simpa using hs.1) t (by simpa using ht.1)

/-- **A spike is seen at gaps at least its length.** For `0 < h ≤ δ`, the modulus of the spike
`1_{[1, 1 + h)}` for the horizon `2` is at least `1`: the interval of a partition that contains `1`
either starts before `1` or reaches `1 + h`. -/
theorem one_le_cadlagModulus_spike {h δ : ℝ≥0} (h0 : 0 < h) (hδ : h ≤ δ) :
    1 ≤ cadlagModulus (finStepPath ![1, 1 + h] ![(0 : ℝ), 1, 0]) δ 2 := by
  rw [coe_finStepPath_two le_self_add]
  refine le_cadlagModulus_of_le_edist (a := 1) (b := 1 + h) one_lt_two le_self_add (by gcongr)
    (fun s hs ↦ ⟨s, ⟨le_rfl, hs⟩, ?_⟩) ?_
  · simp [hs, h0, edist_dist]
  · simp [h0, edist_dist]

/-- If the modulus of `x n` for the horizon `T > 0` is at least `1` at every gap
`δ ≥ 1 / (n + 1)`, then the paths `x n` do not form a relatively compact set. -/
private theorem not_isCompact_closure_range_of_forall_le_cadlagModulus {E : Type*}
    [PseudoEMetricSpace E] {x : ℕ → Cadlag E} {T : ℝ≥0} (hT : 0 < T)
    (hx : ∀ (δ : ℝ≥0) (n : ℕ), 1 / ((n : ℝ≥0) + 1) ≤ δ → 1 ≤ cadlagModulus (x n) δ T) :
    ¬IsCompact (closure (range x)) := fun h ↦ by
  obtain ⟨δ, hδ, hδ0⟩ := ((((isCompact_closure_iff.1 h).2 T hT).eventually_lt_const
    one_pos).and (self_mem_nhdsWithin : Ioi (0 : ℝ≥0) ∈ 𝓝[>] 0)).exists
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (mem_Ioi.1 hδ0)
  exact hδ.not_ge (le_iSup₂_of_le _ (mem_range_self n) (hx δ n (by exact_mod_cast hn.le)))

-- The paths `1_{[1 + 1 / (n + 1), ∞)}` form a relatively compact set.
example : IsCompact (closure (range fun n : ℕ ↦
    finStepPath ![1 + 1 / ((n : ℝ≥0) + 1)] ![(0 : ℝ), 1])) := by
  have hr : Tendsto (fun n : ℕ ↦ ![1 + 1 / ((n : ℝ≥0) + 1)]) atTop (𝓝 ![1]) := by
    refine tendsto_pi_nhds.2 fun j ↦ ?_
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h := (continuousAt_finStepPath (r := ![1]) (by simp) (Function.injective_of_subsingleton _)
    ![(0 : ℝ), 1]).tendsto.comp (hr.prodMk_nhds tendsto_const_nhds)
  exact h.isCompact_insert_range.closure_of_subset (subset_insert _ _)

-- The spikes `1_{[1, 1 + 1 / (n + 1))}` do not form one: `w'(·, δ, 2) ≥ 1` on the spikes with
-- `1 / (n + 1) ≤ δ`.
example : ¬IsCompact (closure (range fun n : ℕ ↦
    finStepPath ![1, 1 + 1 / ((n : ℝ≥0) + 1)] ![(0 : ℝ), 1, 0])) := by
  exact not_isCompact_closure_range_of_forall_le_cadlagModulus two_pos fun δ n hn ↦
    one_le_cadlagModulus_spike (by positivity) hn

-- A single jump close to time `0` is excluded too: the first gap of a partition also exceeds `δ`.
example : ¬IsCompact (closure (range fun n : ℕ ↦
    finStepPath ![1 / ((n : ℝ≥0) + 1)] ![(0 : ℝ), 1])) := by
  refine not_isCompact_closure_range_of_forall_le_cadlagModulus one_pos fun δ n hn ↦ ?_
  rw [coe_finStepPath_one]
  refine le_cadlagModulus_of_le_edist (a := 0) (b := 1 / ((n : ℝ≥0) + 1)) one_pos zero_le
    (hn.trans le_add_self) (by simp) ?_
  simp [edist_dist, show (0 : ℝ≥0) < (n : ℝ≥0) + 1 by positivity]

-- Compact containment is needed: the paths `n 1_{[1, ∞)}` start at `0` and have modulus `0` for
-- `δ < 1`, but they are not relatively compact.
example {δ : ℝ≥0} (hδ : δ < 1) (n : ℕ) :
    cadlagModulus (finStepPath ![1] ![(0 : ℝ), n]) δ 2 = 0 := by
  rw [coe_finStepPath_one]
  exact nonpos_iff_eq_zero.1 (cadlagModulus_le_of_forall_edist_le hδ two_pos
    (fun s hs t ht ↦ by simp [hs, ht]) fun s hs t ht ↦ by simp [not_lt.2 hs, not_lt.2 ht])

example : ¬IsCompact (closure (range fun n : ℕ ↦ finStepPath ![1] ![(0 : ℝ), n])) := fun h ↦ by
  obtain ⟨C, hC⟩ := ((isCompact_closure_iff.1 h).1 1).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hmem := hC _ (subset_closure (mem_biUnion (mem_range_self n)
    (mem_image_of_mem _ (mem_Iic.2 (le_refl (1 : ℝ≥0))))))
  simp only [coe_finStepPath_one, lt_irrefl, ite_false, Real.norm_natCast] at hmem
  exact hmem.not_gt hn

-- Unit upward jumps at `1` and at a time `s` with `1 < s ≤ 7/4` cannot be separated by gaps larger
-- than `3/4`; when the two jumps coincide, a partition with a cut at `1` has oscillation `0`.
example {s : ℝ≥0} (hs : 1 < s) (hs' : s ≤ 7 / 4) :
    cadlagModulus (finStepPath ![1, s] ![(0 : ℝ), 1, 2]) (3 / 4) (3 / 2) = 1 := by
  rw [coe_finStepPath_two hs.le]
  refine le_antisymm (cadlagModulus_le_of_forall_edist_le (by norm_num) (by norm_num)
    (fun t ht t' ht' ↦ by simp [ht, ht']) fun t ht t' ht' ↦ ?_)
    (le_cadlagModulus_of_le_edist (a := 1) (b := s) (by norm_num) hs.le
      (hs'.trans_eq (by norm_num)) (fun t ht ↦ ⟨t, ⟨le_rfl, ht⟩, ?_⟩) ?_)
  · simp only [not_lt.2 ht, not_lt.2 ht', ite_false]
    split_ifs <;> norm_num [edist_dist, Real.dist_eq]
  · norm_num [ht, hs, edist_dist, Real.dist_eq]
  · norm_num [hs, not_lt.2 hs.le, edist_dist, Real.dist_eq]

example : cadlagModulus (finStepPath ![1, 1] ![(0 : ℝ), 1, 2]) (3 / 4) (3 / 2) = 0 := by
  rw [coe_finStepPath_two le_rfl]
  exact nonpos_iff_eq_zero.1 (cadlagModulus_le_of_forall_edist_le (by norm_num) (by norm_num)
    (fun s hs t ht ↦ by simp [hs, ht])
    fun s hs t ht ↦ by simp [not_lt.2 hs, not_lt.2 ht])

end TauCeti.Examples.SkorokhodCompact

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.CountingPath
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Data.Set.Card
import TauCeti.Topology.Order.Cadlag.Counting

/-!
# Checks: counting paths

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.CountingPath` on
explicit sets of times:

* the counting path of `{1}` is `1_{[1, ∞)}`, with left limit `0` and a jump of size `1` at `1`, and
  no other jump;
* the counting path of `{0}` is constantly `1`: a point at time `0` raises the initial value and is
  not a jump time;
* the counting path of the positive integers is `t ↦ ⌊t⌋`;
* negative control: the times `1 - 1 / k`, for `k ≥ 2`, accumulate at `1`, so they do not form a
  locally finite set. Their counting function is `f = ∑_{k ≥ 2} 1_{[1 - 1 / k, 1)}`, which jumps by
  one at each `1 - 1 / k` and has no left limit at `1`. It is not càdlàg, and `Cadlag.ofFun f` is
  the constant path `0`.
-/

open Filter Function Set Topology TauCeti.Cadlag
open scoped NNReal

public section

namespace TauCeti.Examples.SkorokhodCountingPath

section Singleton

/-- The counting path of `{1}` is `1_{[1, ∞)}`. -/
example (t : ℝ≥0) : countingPath {1} (fun _ ↦ toFinite _) t = if 1 ≤ t then 1 else 0 := by
  split_ifs with h <;> simp [h]

/-- The counting path of `{1}` has left limit `0` at `1`. -/
example : leftLim (countingPath {1} (fun _ ↦ toFinite _)) 1 = 0 := by
  simp

/-- The counting path of `{1}` has a jump of size `1` at `1`, and no other jump. -/
example (t : ℝ≥0) :
    (countingPath {1} (fun _ ↦ toFinite _)).jumpSize t = if t = 1 then 1 else 0 := by
  rw [jumpSize_countingPath]
  refine if_congr ?_ rfl rfl
  simp +contextual

/-- The counting path of `{0}` is constantly `1`. In particular it does not jump at `0`. -/
example : countingPath {0} (fun _ ↦ toFinite _) = const 1 := by
  ext t
  simp

end Singleton

section PositiveIntegers

/-- The positive integers up to `t` are the integers from `1` to `⌊t⌋`. -/
theorem image_natCast_Ici_one_inter_Iic (t : ℝ≥0) :
    ((↑) '' Ici 1 : Set ℝ≥0) ∩ Iic t = Nat.cast '' Icc 1 ⌊t⌋₊ := by
  rw [← image_inter_preimage, Nat.preimage_Iic zero_le, Ici_inter_Iic]

/-- The positive integers are locally finite. -/
theorem finite_image_natCast_Ici_one_inter_Iic (t : ℝ≥0) :
    (((↑) '' Ici 1 : Set ℝ≥0) ∩ Iic t).Finite :=
  image_natCast_Ici_one_inter_Iic t ▸ (finite_Icc _ _).image _

/-- The counting path of the positive integers is `t ↦ ⌊t⌋`. -/
example (t : ℝ≥0) : countingPath _ finite_image_natCast_Ici_one_inter_Iic t = ⌊t⌋₊ := by
  rw [countingPath_apply, image_natCast_Ici_one_inter_Iic,
    ncard_image_of_injective _ Nat.cast_injective, ncard_Icc_nat, Nat.add_sub_cancel]

end PositiveIntegers

section NegativeControl

/-- The times `1 - 1 / k` for `k ≥ 2`, indexed by `n = k - 2`. -/
noncomputable def time (n : ℕ) : ℝ≥0 := 1 - ((n + 2 : ℕ) : ℝ≥0)⁻¹

/-- The counting function of the times `1 - 1 / k` for `k ≥ 2`. -/
noncomputable def countTime (t : ℝ≥0) : ℕ := (range time ∩ Iic t).ncard

/-- The time of index `n` is `1 - 1 / (n + 2)`. -/
theorem time_def (n : ℕ) : time n = 1 - ((n + 2 : ℕ) : ℝ≥0)⁻¹ := (rfl)

/-- The counting function of the times `1 - 1 / k` at `t` is the number of them in `[0, t]`. -/
theorem countTime_apply (t : ℝ≥0) : countTime t = (range time ∩ Iic t).ncard := (rfl)

/-- The times `1 - 1 / k` are smaller than `1`. -/
theorem time_lt_one (n : ℕ) : time n < 1 := tsub_lt_self one_pos (by positivity)

/-- The times `1 - 1 / k` are positive for `k ≥ 2`. -/
theorem time_pos (n : ℕ) : 0 < time n :=
  tsub_pos_of_lt (inv_lt_one_of_one_lt₀ (by norm_cast; lia))

/-- The times `1 - 1 / k` are distinct. -/
theorem time_injective : Injective time := fun m n h ↦ by
  have hle (n : ℕ) : ((n + 2 : ℕ) : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_cast; lia)
  simpa using (tsub_right_inj (hle m) (hle n)).1 h

/-- The times `1 - 1 / k` converge to `1`. -/
theorem tendsto_time : Tendsto time atTop (𝓝 1) := by
  simpa [funext time_def] using (tendsto_const_nhds (x := (1 : ℝ≥0))).sub
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 2))

/-- The times `1 - 1 / k` have finitely many points up to each `t < 1`. -/
theorem finite_range_time_inter_Iic {t : ℝ≥0} (ht : t < 1) : (range time ∩ Iic t).Finite := by
  have h := tendsto_time.eventually (lt_mem_nhds ht)
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at h
  rw [inter_comm, ← image_preimage_eq_inter_range]
  exact (h.subset fun _ hn ↦ not_lt.2 hn).image _

/-- The times `1 - 1 / k` have infinitely many points before `1`. -/
theorem infinite_range_time_inter_Iio : (range time ∩ Iio 1).Infinite := by
  rw [inter_eq_left.2 (range_subset_iff.2 time_lt_one)]
  exact infinite_range_of_injective time_injective

/-- The counting function of the times `1 - 1 / k` is `∑_{k ≥ 2} 1_{[1 - 1 / k, 1)}`. -/
example (t : ℝ≥0) : countTime t = ∑ᶠ n, (Ico (time n) 1).indicator 1 t := by
  rcases lt_or_ge t 1 with ht | ht
  · rw [countTime_apply, inter_comm, ← image_preimage_eq_inter_range,
      ncard_image_of_injective _ time_injective, ← finsum_one, finsum_mem_def]
    exact finsum_congr fun n ↦ by simp [indicator, ht]
  · have h : (range time ∩ Iic t).Infinite :=
      infinite_range_time_inter_Iio.mono
        (inter_subset_inter_right _ (Iio_subset_Iic_self.trans (Iic_subset_Iic.2 ht)))
    simp [countTime_apply, h.ncard, ht.not_gt]

/-- The counting function of the times `1 - 1 / k` jumps by one at each of them. -/
example (n : ℕ) : leftLim countTime (time n) + 1 = countTime (time n) := by
  have : (𝓝[<] (time n)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, time_pos n⟩
  have hfin := (finite_range_time_inter_Iic (time_lt_one n)).subset
    (inter_subset_inter_right _ Iio_subset_Iic_self)
  rw [countTime_apply, funext countTime_apply, hfin.leftLim_ncard_inter_Iic,
    hfin.ncard_inter_Iic_of_mem (mem_range_self n)]

/-- The counting function of the times `1 - 1 / k` tends to infinity at `1` from the left. -/
example : Tendsto countTime (𝓝[<] 1) atTop := by
  rw [funext countTime_apply]
  exact infinite_range_time_inter_Iio.tendsto_ncard_inter_Iic_nhdsLT
    fun _ ↦ finite_range_time_inter_Iic

/-- The counting function of the times `1 - 1 / k` is not càdlàg. -/
theorem not_isCadlag_countTime : ¬IsCadlag countTime := by
  rw [funext countTime_apply]
  exact infinite_range_time_inter_Iio.not_isCadlag_ncard_inter_Iic
    fun _ ↦ finite_range_time_inter_Iic

/-- `Cadlag.ofFun` sends the counting function of the times `1 - 1 / k` to the constant path `0`. -/
example : ofFun countTime = const 0 := by
  rw [ofFun_of_not_isCadlag not_isCadlag_countTime]
  simp [countTime_apply, isBot_zero.isMin.Iic_eq, (time_pos _).ne']

end NegativeControl

end TauCeti.Examples.SkorokhodCountingPath

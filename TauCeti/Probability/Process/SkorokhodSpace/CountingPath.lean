/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Nat
public import TauCeti.Probability.Process.SimpleCountingPath
public import TauCeti.Probability.Process.SkorokhodSpace.Basic
import TauCeti.Data.Set.Card
import TauCeti.Topology.Order.Cadlag.Counting

/-!
# The counting path of a locally finite set of times

Let `A` be a locally finite set of times, that is, a subset of `ℝ≥0` with finitely many points in
each interval `[0, t]`. Its counting path `TauCeti.Cadlag.countingPath A hA` is the càdlàg path
`t ↦ #(A ∩ [0, t])`, with values in `ℕ`.

The path has a jump of size one at each positive point of `A` and is continuous at every other time.
A point of `A` at time `0` raises the initial value to `1`, but is not a jump time, since no path
jumps at `0`.

## Main declarations

* `TauCeti.Cadlag.countingPath`: the counting path of a locally finite set.
* `TauCeti.Cadlag.leftLim_countingPath`, `TauCeti.Cadlag.jumpSize_countingPath`: its left limits and
  its jump sizes.
* `TauCeti.Cadlag.continuousAt_countingPath_iff`: its continuity times.
* `TauCeti.Cadlag.isSimpleCountingPath_countingPath_iff`: it is a simple counting path in the sense
  of `TauCeti.Probability.IsSimpleCountingPath` exactly when `0 ∉ A`.
-/

public section

open Filter Function Set Topology
open scoped NNReal

namespace TauCeti.Cadlag

variable {A : Set ℝ≥0} (hA : ∀ t, (A ∩ Iic t).Finite) (t : ℝ≥0)

/-- The counting path `t ↦ #(A ∩ [0, t])` of a set of times `A` which is locally finite, that is,
has finitely many points in each interval `[0, t]`. -/
noncomputable def countingPath (A : Set ℝ≥0) (hA : ∀ t, (A ∩ Iic t).Finite) : Cadlag ℕ :=
  ⟨fun t ↦ (A ∩ Iic t).ncard, isCadlag_ncard_inter_Iic hA⟩

/-- The function underlying the counting path is `t ↦ #(A ∩ [0, t])`. -/
theorem coe_countingPath : ⇑(countingPath A hA) = fun t ↦ (A ∩ Iic t).ncard := (rfl)

/-- The value of the counting path at time `t` is the number of points of `A` in `[0, t]`. -/
@[simp] theorem countingPath_apply : countingPath A hA t = (A ∩ Iic t).ncard := (rfl)

/-- The counting path of the empty set is constantly `0`. -/
@[simp] theorem countingPath_empty (h : ∀ t, ((∅ : Set ℝ≥0) ∩ Iic t).Finite) :
    countingPath ∅ h = const 0 := by
  ext t
  simp

/-- The counting path starts at `1` if `0` belongs to `A`, and at `0` otherwise. -/
theorem countingPath_apply_zero [Decidable (0 ∈ A)] :
    countingPath A hA 0 = if 0 ∈ A then 1 else 0 := by
  split_ifs with h0 <;> simp [isBot_zero.isMin.Iic_eq, h0]

/-- The counting path is nondecreasing. -/
theorem monotone_countingPath : Monotone (countingPath A hA) :=
  coe_countingPath hA ▸ monotone_ncard_inter_Iic hA

variable {t}

/-- The left limit of the counting path at a positive time `t` is the number of points of `A` in
`[0, t)`. -/
@[simp] theorem leftLim_countingPath (ht : 0 < t) :
    leftLim (countingPath A hA) t = (A ∩ Iio t).ncard := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  rw [coe_countingPath]
  exact ((hA t).subset (inter_subset_inter_right A Iio_subset_Iic_self)).leftLim_ncard_inter_Iic

variable (t)

/-- The counting path of `A` has a jump of size `1` at each positive point of `A`, and no other
jump. -/
@[simp] theorem jumpSize_countingPath [Decidable (t ∈ A)] :
    (countingPath A hA).jumpSize t = if t ∈ A ∧ 0 < t then 1 else 0 := by
  rcases eq_zero_or_pos t with rfl | ht
  · simp
  split_ifs with h
  · have hlt : (A ∩ Iio t).Finite := (hA t).subset (inter_subset_inter_right A Iio_subset_Iic_self)
    rw [jumpSize_eq_dist, leftLim_countingPath hA ht, countingPath_apply,
      hlt.ncard_inter_Iic_of_mem h.1]
    simp [Nat.dist_eq]
  · rw [jumpSize_eq_zero_iff, coe_countingPath]
    exact continuousAt_ncard_inter_Iic hA fun ht' ↦ h ⟨ht', ht⟩

/-- The counting path of `A` is continuous at `t` exactly when `t` is not a positive point of
`A`. -/
@[simp] theorem continuousAt_countingPath_iff :
    ContinuousAt (countingPath A hA) t ↔ (t ∈ A → t = 0) := by
  classical
  rw [← jumpSize_eq_zero_iff, jumpSize_countingPath]
  simp

/-- The counting path of `A` is a simple counting path exactly when `0` does not belong to `A`. -/
@[simp] theorem isSimpleCountingPath_countingPath_iff :
    Probability.IsSimpleCountingPath (countingPath A hA) ↔ 0 ∉ A := by
  classical
  refine ⟨fun h h0 ↦ ?_, fun h0 ↦ ?_⟩
  · simpa [countingPath_apply_zero, h0, -countingPath_apply] using h.apply_zero
  · rw [coe_countingPath]
    exact Probability.isSimpleCountingPath_ncard_inter_Iic hA h0

end TauCeti.Cadlag

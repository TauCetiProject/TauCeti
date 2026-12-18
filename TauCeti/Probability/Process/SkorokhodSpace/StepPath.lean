/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Basic

public import Mathlib.Basic.NNReal.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Càdlàg step paths with finitely many jumps

`TauCeti.Cadlag.finStepPath r a` is the càdlàg path `ℝ≥0 → E` with values `a 0, …, a v` and jump
times `r 0, …, r (v - 1)`: at time `t` it takes the value `a k`, where `k` is the number of jump
times at most `t`. The jump times need not be ordered or distinct, so the path is càdlàg for all
`r` and `a`. We compute its value between consecutive jump times
(`TauCeti.Cadlag.finStepPath_eq_castSucc`), after all of them
(`TauCeti.Cadlag.finStepPath_eq_last`), and on intervals containing no jump time
(`TauCeti.Cadlag.finStepPath_eq_of_forall_notMem_uIcc`).

`TauCeti.Cadlag.gridStepPath m x` samples `x` on the grid of mesh `1 / (m + 1)`, truncated
after `(m + 1)²` intervals, using `TauCeti.Cadlag.gridTimes m` as its jump times. The composite
formula `TauCeti.Cadlag.gridStepPath_eq_comp` separates the step-path construction from the finite
family of evaluations. Its characteristic value formulas are
`TauCeti.Cadlag.gridStepPath_apply_of_lt` below the horizon and
`TauCeti.Cadlag.gridStepPath_apply` at every time.

## References

* `TauCeti.Cadlag.gridStepPath` is Ethier–Kurtz's step path `η_m` on the grid `i / m`, with
  `m + 1` in place of `m`; see S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization
  and Convergence*, Wiley, 1986, Chapter 3, (7.4) and the paragraph before (7.6), p. 128.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace TauCeti

namespace Cadlag

variable {E : Type*}

section StepPath

variable {v : ℕ} {r : Fin v → ℝ≥0} {a : Fin (v + 1) → E}

/-- The step function with values `a 0, …, a v` and jump times `r 0, …, r (v - 1)`: at time `t`
it takes the value `a k`, where `k` is the number of jump times at most `t`. -/
private noncomputable def stepFun (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E) (t : ℝ≥0) : E :=
  a ⟨(Finset.univ.filter fun j ↦ r j ≤ t).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin v))⟩

/-- The step function takes the same value at two times that have the same jump times before
them. -/
private theorem stepFun_congr {t t' : ℝ≥0} (h : ∀ j, r j ≤ t ↔ r j ≤ t') :
    stepFun r a t = stepFun r a t' := by
  unfold stepFun
  congr 2
  exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ h j)

/-- The step function is càdlàg: near each time, on either side, the jump times before the
current time do not change. -/
private theorem isCadlag_stepFun [TopologicalSpace E] (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E) :
    IsCadlag (stepFun r a) where
  isRightContinuous t := by
    have hright : ∀ j, ∀ᶠ s in 𝓝[>] t, (r j ≤ t ↔ r j ≤ s) := fun j ↦ by
      rcases le_or_gt (r j) t with h | h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact iff_of_true h (h.trans (le_of_lt hs))
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs
        exact iff_of_false (not_le.2 h) (not_le.2 hs)
    refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
    filter_upwards [eventually_all.2 hright] with s hs
    exact (stepFun_congr hs).symm
  tendsto_nhdsLT t := by
    rcases (𝓝[<] t).eq_or_neBot with h | h
    · exact ⟨a 0, h ▸ tendsto_bot⟩
    have hleft : ∀ j, ∀ᶠ s in 𝓝[<] t, (r j ≤ s ↔ r j < t) := fun j ↦ by
      rcases lt_or_ge (r j) t with h | h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs
        exact iff_of_true hs.le h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact iff_of_false (not_le.2 (mem_Iio.1 hs |>.trans_le h)) (not_lt.2 h)
    obtain ⟨s₀, hs₀⟩ := (eventually_all.2 hleft).exists
    refine ⟨stepFun r a s₀, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_all.2 hleft] with s hs
    exact stepFun_congr fun j ↦ (hs₀ j).trans (hs j).symm

variable [TopologicalSpace E]

/-- The càdlàg step path with values `a 0, …, a v` and jump times `r 0, …, r (v - 1)`: at time `t`
it takes the value `a k`, where `k` is the number of jump times at most `t`. The jump times need
not be ordered or distinct; when they increase, the path is `a 0` before `r 0`, `a i` on
`[r (i - 1), r i)` and `a v` from `r (v - 1)` on. This path is càdlàg for all `r` and `a`, so no
junk value is needed. -/
noncomputable def finStepPath (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E) : Cadlag E :=
  ⟨stepFun r a, isCadlag_stepFun r a⟩

/-- At time `t`, `finStepPath r a` takes the value `a k`, where `k` is the number of jump times at
most `t`. -/
@[simp] theorem finStepPath_apply (r : Fin v → ℝ≥0) (a : Fin (v + 1) → E) (t : ℝ≥0) :
    finStepPath r a t = a ⟨(Finset.univ.filter fun j ↦ r j ≤ t).card,
      Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin v))⟩ :=
  (rfl)

/-- The step path takes the same value at two times that have the same jump times before them. -/
theorem finStepPath_congr {t t' : ℝ≥0} (h : ∀ j, r j ≤ t ↔ r j ≤ t') :
    finStepPath r a t = finStepPath r a t' :=
  stepFun_congr h

/-- Between the jump times `r (i - 1)` and `r i`, the step path takes the value `a i`. -/
theorem finStepPath_eq_castSucc {t : ℝ≥0} {i : Fin v} (h₁ : ∀ j < i, r j ≤ t)
    (h₂ : ∀ j, i ≤ j → t < r j) : finStepPath r a t = a i.castSucc := by
  have hfilter : (Finset.univ.filter fun j ↦ r j ≤ t) = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun hj ↦ lt_of_not_ge fun hij ↦ (h₂ j hij).not_ge hj, h₁ j⟩
  rw [finStepPath_apply]
  congr 1
  ext
  simp [hfilter]

/-- After all the jump times, the step path takes the value `a v`. -/
theorem finStepPath_eq_last {t : ℝ≥0} (h : ∀ j, r j ≤ t) : finStepPath r a t = a (Fin.last v) := by
  rw [finStepPath_apply]
  congr 1
  ext
  simp [h]

/-- The step path is constant on an interval containing none of its jump times. -/
theorem finStepPath_eq_of_forall_notMem_uIcc {u w t : ℝ≥0} (h : ∀ j, r j ∉ uIcc u w)
    (ht : t ∈ uIcc u w) : finStepPath r a t = finStepPath r a u :=
  finStepPath_congr fun j ↦ by
    simp only [uIcc, mem_Icc, not_and_or, not_le] at h ht
    rcases h j with hj | hj
    · exact iff_of_true (hj.trans_le ht.1).le (hj.trans_le inf_le_left).le
    · exact iff_of_false (not_le.2 (ht.2.trans_lt hj)) (not_le.2 (le_sup_left.trans_lt hj))

end StepPath

section GridStepPath

variable [TopologicalSpace E]

/-- The jump times of the grid of mesh `1 / (m + 1)`, truncated after `(m + 1)²` intervals. -/
noncomputable def gridTimes (m : ℕ) : Fin ((m + 1) ^ 2) → ℝ≥0 :=
  fun j ↦ ((j.val + 1 : ℕ) : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0)

/-- The `j`-th grid jump time is `(j + 1) / (m + 1)`. -/
@[simp] theorem gridTimes_apply (m : ℕ) (j : Fin ((m + 1) ^ 2)) :
    gridTimes m j = ((j.val + 1 : ℕ) : ℝ≥0) / ((m + 1 : ℕ) : ℝ≥0) :=
  (rfl)

/-- The step path with value `x (i / (m + 1))` on `[i / (m + 1), (i + 1) / (m + 1))`
for `i < (m + 1)²`, and `x (m + 1)` from time `m + 1` on; indexing by `m + 1` avoids a
zero mesh. -/
noncomputable def gridStepPath (m : ℕ) (x : Cadlag E) : Cadlag E :=
  finStepPath (gridTimes m)
    (fun i : Fin ((m + 1) ^ 2 + 1) ↦ x ((i.val : ℕ) / ((m + 1 : ℕ) : ℝ≥0)))

/-- `gridStepPath` is the finite step path with jumps and values on the grid of mesh
`1 / (m + 1)`. -/
theorem gridStepPath_def (m : ℕ) (x : Cadlag E) :
    gridStepPath m x =
      finStepPath (gridTimes m)
        (fun i : Fin ((m + 1) ^ 2 + 1) ↦ x ((i.val : ℕ) / ((m + 1 : ℕ) : ℝ≥0))) := by
  rfl

/-- A grid path is the finite step-path construction applied to finitely many evaluations. -/
theorem gridStepPath_eq_comp (m : ℕ) :
    gridStepPath m =
      (fun a : Fin ((m + 1) ^ 2 + 1) → E ↦ finStepPath (gridTimes m) a) ∘
        (fun x (i : Fin ((m + 1) ^ 2 + 1)) ↦ x ((i.val : ℕ) / ((m + 1 : ℕ) : ℝ≥0))) := by
  rfl

/-- Positivity of the grid mesh denominator. -/
private theorem natCast_succ_pos (m : ℕ) :
    (0 : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) :=
  Nat.cast_pos.2 (Nat.succ_pos m)

/-- The floor grid point precedes its argument. -/
private theorem gridStepPath_floor_le (m : ℕ) (t : ℝ≥0) :
    ((⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ : ℕ) / ((m + 1 : ℕ) : ℝ≥0)) ≤ t := by
  rw [div_le_iff₀ (natCast_succ_pos m)]
  rw [mul_comm t ((m + 1 : ℕ) : ℝ≥0)]
  exact Nat.floor_le (a := ((m + 1 : ℕ) : ℝ≥0) * t) (by positivity)

/-- A time precedes the grid point immediately after its floor grid point. -/
private theorem gridStepPath_lt_floor_add_one (m : ℕ) (t : ℝ≥0) :
    t < ((((⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ : ℕ) : ℝ≥0) + 1) /
      ((m + 1 : ℕ) : ℝ≥0)) := by
  rw [lt_div_iff₀ (natCast_succ_pos m)]
  rw [mul_comm t ((m + 1 : ℕ) : ℝ≥0)]
  exact Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ≥0) * t)

/-- The floor-grid index is below the horizon exactly before time `m + 1`. -/
private theorem gridStepPath_floor_lt_iff (m : ℕ) (t : ℝ≥0) :
    ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ < (m + 1) ^ 2 ↔
      t < ((m + 1 : ℕ) : ℝ≥0) := by
  rw [Nat.floor_lt (by positivity), Nat.cast_pow, pow_two,
    mul_lt_mul_iff_right₀ (natCast_succ_pos m)]

/-- Below the horizon, the floor-grid index is one of the untruncated grid indices. -/
private theorem gridStepPath_floor_lt {m : ℕ} {t : ℝ≥0} (ht : t < ((m + 1 : ℕ) : ℝ≥0)) :
    ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ < (m + 1) ^ 2 :=
  (gridStepPath_floor_lt_iff m t).2 ht

/-- Before the horizon, a grid path reads the value at its floor grid point. -/
theorem gridStepPath_apply_of_lt (m : ℕ) (x : Cadlag E) {t : ℝ≥0}
    (ht : t < ((m + 1 : ℕ) : ℝ≥0)) :
    gridStepPath m x t = x ((⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ : ℕ) / ((m + 1 : ℕ) : ℝ≥0)) := by
  have hk := gridStepPath_floor_lt ht
  rw [gridStepPath_def]
  apply finStepPath_eq_castSucc (i := ⟨⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊, hk⟩)
  · intro j hj
    simp only [Fin.lt_def] at hj
    calc
      gridTimes m j ≤ (⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ : ℕ) /
          ((m + 1 : ℕ) : ℝ≥0) := by
        rw [gridTimes_apply, div_le_div_iff_of_pos_right (natCast_succ_pos m)]
        exact_mod_cast (by omega : j.val + 1 ≤ ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊)
      _ ≤ t := gridStepPath_floor_le m t
  · intro j hj
    simp only [Fin.le_def] at hj
    calc
      t < ((((⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ : ℕ) : ℝ≥0) + 1) /
          ((m + 1 : ℕ) : ℝ≥0)) := gridStepPath_lt_floor_add_one m t
      _ ≤ gridTimes m j := by
        rw [gridTimes_apply, div_le_div_iff_of_pos_right (natCast_succ_pos m)]
        exact_mod_cast (by omega : ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ + 1 ≤ j.val + 1)

/-- At every time, a grid path reads the value at its floor grid point, truncated to the
last sample after the horizon `(m + 1)`. -/
@[simp] theorem gridStepPath_apply (m : ℕ) (x : Cadlag E) (t : ℝ≥0) :
    gridStepPath m x t = x ((min ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ ((m + 1) ^ 2) : ℕ) /
      ((m + 1 : ℕ) : ℝ≥0)) := by
  by_cases ht : t < ((m + 1 : ℕ) : ℝ≥0)
  · rw [min_eq_left (gridStepPath_floor_lt ht).le]
    exact gridStepPath_apply_of_lt m x ht
  · have hk : (m + 1) ^ 2 ≤ ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ := by
      exact not_lt.1 fun h ↦ ht ((gridStepPath_floor_lt_iff m t).1 h)
    rw [min_eq_right hk, gridStepPath_def, finStepPath_eq_last]
    · simp only [Fin.val_last, pow_two]
    · intro j
      calc
        gridTimes m j ≤ (⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ : ℕ) /
            ((m + 1 : ℕ) : ℝ≥0) := by
          rw [gridTimes_apply, div_le_div_iff_of_pos_right (natCast_succ_pos m)]
          exact_mod_cast (by omega : j.val + 1 ≤ ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊)
        _ ≤ t := gridStepPath_floor_le m t

end GridStepPath

end Cadlag

end TauCeti

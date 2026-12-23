/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Basic

public import Mathlib.Basic.NNReal.Basic
import TauCeti.Topology.Instances.NNReal.UniformGrid
import Mathlib.Order.Interval.Finset.Fin

/-!
# Càdlàg step paths with finitely many jumps

`TauCeti.Cadlag.finStepPath r a` is the càdlàg path `ℝ≥0 → E` with values `a 0, …, a v` and jump
times `r 0, …, r (v - 1)`: at time `t` it takes the value `a k`, where `k` is the number of jump
times at most `t`. The jump times need not be ordered or distinct, so the path is càdlàg for all
`r` and `a`. We compute its value between consecutive jump times
(`TauCeti.Cadlag.finStepPath_eq_castSucc`), after all of them
(`TauCeti.Cadlag.finStepPath_eq_last`), and on intervals containing no jump time
(`TauCeti.Cadlag.finStepPath_eq_of_forall_notMem_uIcc`), and write the paths with one and two jumps
as functions defined by cases (`TauCeti.Cadlag.coe_finStepPath_one`,
`TauCeti.Cadlag.coe_finStepPath_two`). A time change moves the jump times and keeps the values
(`OrderIso.finStepPath_comp_apply`). A step path that jumps at the cut points of a partition is
close to every function that varies little on each cell and is close to the step path at the cut
points (`TauCeti.Cadlag.edist_finStepPath_le`).

`TauCeti.Cadlag.gridStepPath m x` samples `x` on the grid of mesh `1 / (m + 1)`, truncated
after `(m + 1)²` intervals, using `TauCeti.Cadlag.gridTimes m` as its jump times. The composite
formula `TauCeti.Cadlag.gridStepPath_eq_comp` separates the step-path construction from the finite
family of evaluations. The order characterization `TauCeti.Cadlag.gridTimes_le_iff` locates
a jump relative to a time. The characteristic value formulas of
`TauCeti.Cadlag.gridStepPath` are
`TauCeti.Cadlag.gridStepPath_apply_of_lt` below the horizon and
`TauCeti.Cadlag.gridStepPath_apply` at every time.

## References

* `TauCeti.Cadlag.gridStepPath` is Ethier–Kurtz's step path `η_m` on the grid `i / m`, with
  `m + 1` in place of `m`; see S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization
  and Convergence*, Wiley, 1986, Chapter 3, (7.4) and the paragraph before (7.6), p. 128.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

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

/-- Applying one time change to the time and to all the jump times does not change the value of a
step path. -/
theorem _root_.OrderIso.finStepPath_comp_apply (l : ℝ≥0 ≃o ℝ≥0) (r : Fin v → ℝ≥0)
    (a : Fin (v + 1) → E) (t : ℝ≥0) :
    finStepPath (fun j ↦ l (r j)) a (l t) = finStepPath r a t := by
  simp only [finStepPath_apply, l.le_iff_le]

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

/-- The step path with one jump, at time `r`, is `a` before `r` and `b` from `r` on. -/
theorem coe_finStepPath_one (r : ℝ≥0) (a b : E) :
    ⇑(finStepPath ![r] ![a, b]) = fun t ↦ if t < r then a else b := by
  ext t
  split_ifs with h
  · exact finStepPath_eq_castSucc (i := 0) (by simp) (by simpa using h)
  · exact finStepPath_eq_last (by simpa using h)

/-- The step path with jumps at times `r ≤ s` is `a` before `r`, `b` on `[r, s)` and `c` from `s`
on. If `r = s`, it jumps from `a` to `c`. -/
theorem coe_finStepPath_two {r s : ℝ≥0} (hrs : r ≤ s) (a b c : E) :
    ⇑(finStepPath ![r, s] ![a, b, c]) = fun t ↦ if t < r then a else if t < s then b else c := by
  ext t
  split_ifs with h h'
  · exact finStepPath_eq_castSucc (i := 0) (by simp) (by simpa using ⟨h, h.trans_le hrs⟩)
  · exact finStepPath_eq_castSucc (i := 1) (by simpa [Fin.forall_fin_two] using h)
      (by simpa [Fin.forall_fin_two] using h')
  · exact finStepPath_eq_last (by simpa [Fin.forall_fin_two] using ⟨not_lt.1 h, not_lt.1 h'⟩)

end StepPath

/-- Let `0 = p 0 ≤ ⋯ ≤ p v` be cut points and `x` a function such that `x (p k)` is within `c'` of
`a k` for every `k`. If `x t` is within `c` of the value of `x` at the last cut point `p k ≤ t`,
then `x t` is within `c + c'` of the value at `t` of the step path that jumps at `p 1, …, p v` and
takes the values `a 0, …, a v`. -/
theorem edist_finStepPath_le [PseudoEMetricSpace E] {v : ℕ} {p : Fin (v + 1) → ℝ≥0}
    (hp0 : p 0 = 0) (hp : Monotone p) {x : ℝ≥0 → E} {a : Fin (v + 1) → E} {c c' : ℝ≥0∞} {t : ℝ≥0}
    (hx : ∀ k, p k ≤ t → (∀ j, k < j → t < p j) → edist (x t) (x (p k)) ≤ c)
    (ha : ∀ k, edist (x (p k)) (a k) ≤ c') :
    edist (x t) (finStepPath (fun j : Fin v ↦ p j.succ) a t) ≤ c + c' := by
  obtain ⟨k, hk, hkmax⟩ :=
    (Finset.univ.filter fun k ↦ p k ≤ t).exists_max_image id ⟨0, by simp [hp0]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hk hkmax
  have hlt (j : Fin (v + 1)) (hj : k < j) : t < p j := lt_of_not_ge fun h ↦ (hkmax j h).not_gt hj
  have hval : finStepPath (fun j : Fin v ↦ p j.succ) a t = a k := by
    induction k using Fin.lastCases with
    | last => exact finStepPath_eq_last fun j ↦ (hp (Fin.le_last _)).trans hk
    | cast i =>
      exact finStepPath_eq_castSucc (fun j hj ↦ (hp (Fin.succ_le_castSucc_iff.2 hj)).trans hk)
        fun j hj ↦ hlt _ (Fin.castSucc_lt_succ_iff.2 hj)
  rw [hval]
  exact (edist_triangle _ (x (p k)) _).trans (add_le_add (hx k hk hlt) (ha k))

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

/-- The `j`-th grid jump time is at most `t` exactly when `j` is below the floor-grid index
`⌊(m + 1) t⌋₊`. -/
theorem gridTimes_le_iff (m : ℕ) (j : Fin ((m + 1) ^ 2)) (t : ℝ≥0) :
    gridTimes m j ≤ t ↔ j.val < ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ := by
  rw [gridTimes_apply, div_le_iff₀' (by positivity), Nat.lt_iff_add_one_le,
    Nat.le_floor_iff (by positivity)]

/-- Before the horizon, a grid path reads the value at its floor grid point. -/
theorem gridStepPath_apply_of_lt (m : ℕ) (x : Cadlag E) {t : ℝ≥0}
    (ht : t < ((m + 1 : ℕ) : ℝ≥0)) :
    gridStepPath m x t = x ((⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ : ℕ) / ((m + 1 : ℕ) : ℝ≥0)) := by
  have hk := (NNReal.natFloor_mul_lt_sq_iff m t).2 ht
  rw [gridStepPath_def]
  apply finStepPath_eq_castSucc (i := ⟨⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊, hk⟩)
  · intro j hj
    simp only [Fin.lt_def] at hj
    exact (gridTimes_le_iff m j t).2 hj
  · intro j hj
    simp only [Fin.le_def] at hj
    exact not_le.1 fun h ↦ (not_lt_of_ge hj) ((gridTimes_le_iff m j t).1 h)

/-- At every time, a grid path reads the value at its floor grid point, truncated to the
last sample after the horizon `(m + 1)`. -/
@[simp] theorem gridStepPath_apply (m : ℕ) (x : Cadlag E) (t : ℝ≥0) :
    gridStepPath m x t = x ((min ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ ((m + 1) ^ 2) : ℕ) /
      ((m + 1 : ℕ) : ℝ≥0)) := by
  by_cases ht : t < ((m + 1 : ℕ) : ℝ≥0)
  · rw [min_eq_left ((NNReal.natFloor_mul_lt_sq_iff m t).2 ht).le]
    exact gridStepPath_apply_of_lt m x ht
  · have hk : (m + 1) ^ 2 ≤ ⌊((m + 1 : ℕ) : ℝ≥0) * t⌋₊ := by
      exact not_lt.1 fun h ↦ ht ((NNReal.natFloor_mul_lt_sq_iff m t).1 h)
    rw [min_eq_right hk, gridStepPath_def, finStepPath_eq_last]
    · simp only [Fin.val_last, pow_two]
    · intro j
      exact (gridTimes_le_iff m j t).2 (by omega)

end GridStepPath

end Cadlag

end TauCeti

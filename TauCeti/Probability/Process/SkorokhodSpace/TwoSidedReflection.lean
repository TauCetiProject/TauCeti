/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Map.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.Reflection
import TauCeti.Topology.Order.Cadlag.Jumps
import TauCeti.Topology.Order.Monotone.OneSidedLimit

/-!
# The two-sided Skorokhod reflection map

Let `x` be a real càdlàg path on `ℝ≥0` and let `0 < b`. The *two-sided Skorokhod reflection problem*
asks for two nondecreasing càdlàg paths `l` and `u` that start at `0` and push `x` upwards and
downwards just enough to keep it in `[0, b]`: the reflected path `z = x + l - u` takes values in
`[0, b]`, and `l` and `u` increase only at times at which `z` is `0` and `b`, respectively, in the
sense that their Stieltjes measures give mass `0` to `{t | 0 < z t}` and `{t | z t < b}`.

The problem has a solution exactly when `x 0 ∈ [0, b]`, and the solution is then unique. The two
*regulators* `l` and `u` are described by a minimality property. Say that nonnegative nondecreasing
functions `k` and `m` *confine* `x` up to time `t` if `x + k - m` takes values in `[0, b]` up to
time `t`. Then `l t` is the smallest value `k t` over all confining pairs `(k, m)`, and `u t` is the
smallest value `m t`. We define the regulators as these infima and show that they form a confining
pair themselves. It follows that `l` is the regulator of the one-sided reflection of `x - u`, and
this gives the condition on its Stieltjes measure.

For `b = 0` the regulators would not be unique, since the same nondecreasing path can be added to
both.

## Main definitions

* `TauCeti.Cadlag.IsConfining`: two functions confine a path to `[0, b]` at given times.
* `TauCeti.Cadlag.IsTwoSidedSkorokhodReflection`: the triple `(z, l, u)` solves the two-sided
  reflection problem for `x`.
* `TauCeti.Cadlag.lowerSkorokhodRegulator`, `TauCeti.Cadlag.upperSkorokhodRegulator`,
  `TauCeti.Cadlag.twoSidedSkorokhodReflection`: the solution.

## Main results

* `TauCeti.Cadlag.isTwoSidedSkorokhodReflection_iff`: a solution exists exactly when
  `x 0 ∈ [0, b]`, and then it is unique.
* `TauCeti.Cadlag.lowerSkorokhodRegulator_eq_skorokhodRegulator`: the lower regulator as a one-sided
  regulator.
* `TauCeti.Cadlag.IsTwoSidedSkorokhodReflection.le_of_isConfining`: both regulators of a solution
  are minimal.
* `TauCeti.Cadlag.IsTwoSidedSkorokhodReflection.continuousAt`: reflection preserves continuity at a
  time.
* `TauCeti.Cadlag.twoSidedSkorokhodReflection_eq_self_iff`: reflection fixes exactly the paths with
  values in `[0, b]`.

## References

* L. Kruk, J. Lehoczky, K. Ramanan, S. Shreve, *An explicit formula for the Skorokhod map on
  `[0, a]`*, Annals of Probability 35 (2007), 1740–1768. The proofs here are different: they do not
  use the explicit formula.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

/-- The functions `k` and `m` *confine* the path `x` to `[0, b]` at the times in `S`: they are
nonnegative and nondecreasing, and `x + k - m` takes values in `[0, b]` on `S`. -/
structure IsConfining (b : ℝ) (x : ℝ≥0 → ℝ) (S : Set ℝ≥0) (k m : ℝ≥0 → ℝ) : Prop where
  /-- The upward push is nondecreasing. -/
  monotone_left : Monotone k
  /-- The downward push is nondecreasing. -/
  monotone_right : Monotone m
  /-- The upward push is nonnegative at time `0`. -/
  left_zero_nonneg : 0 ≤ k 0
  /-- The downward push is nonnegative at time `0`. -/
  right_zero_nonneg : 0 ≤ m 0
  /-- The pushed path stays in the interval. -/
  mem_Icc : ∀ s ∈ S, x s + k s - m s ∈ Icc 0 b

namespace IsConfining

variable {b : ℝ} {x k m : ℝ≥0 → ℝ} {S S' : Set ℝ≥0} {t : ℝ≥0}

/-- The upward push is nonnegative at every time. -/
theorem left_nonneg (h : IsConfining b x S k m) (t : ℝ≥0) : 0 ≤ k t :=
  h.left_zero_nonneg.trans (h.monotone_left zero_le)

/-- Turning the interval upside down exchanges the two pushes. -/
theorem symm (h : IsConfining b x S k m) : IsConfining b (fun t ↦ b - x t) S m k where
  monotone_left := h.monotone_right
  monotone_right := h.monotone_left
  left_zero_nonneg := h.right_zero_nonneg
  right_zero_nonneg := h.left_zero_nonneg
  mem_Icc s hs := by
    have := h.mem_Icc s hs
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- The downward push is nonnegative at every time. -/
theorem right_nonneg (h : IsConfining b x S k m) (t : ℝ≥0) : 0 ≤ m t :=
  h.symm.left_nonneg t

/-- Two functions that confine a path at the times in `S` do so at the times in a subset. -/
theorem mono (h : IsConfining b x S k m) (hS : S' ⊆ S) : IsConfining b x S' k m :=
  { h with mem_Icc := fun s hs ↦ h.mem_Icc s (hS hs) }

/-- Whether two functions confine a path at the times in `S` depends only on the path on `S`. -/
theorem congr {y : ℝ≥0 → ℝ} (h : IsConfining b x S k m) (hxy : EqOn x y S) :
    IsConfining b y S k m :=
  { h with mem_Icc := fun s hs ↦ hxy hs ▸ h.mem_Icc s hs }

open Classical in
/-- A confining pair can be continued by constants on a final segment `U` of the time axis on which
the path stays close to a number `d`. -/
private theorem extend (h : IsConfining b x S k m) {U : Set ℝ≥0} (hU : IsUpperSet U)
    (ht : ∀ w ∉ U, w ≤ t) (hS : ∀ w ∈ S', w ∉ U → w ∈ S) {d δ D : ℝ}
    (hd : ∀ w ∈ S', w ∈ U → |x w - d| ≤ δ) (hD : d + k t - m t + D ∈ Icc δ (b - δ)) :
    IsConfining b x S' (fun w ↦ if w ∈ U then k t + D⁺ else k w)
      (fun w ↦ if w ∈ U then m t + D⁻ else m w) := by
  have hmono {f : ℝ≥0 → ℝ} {C : ℝ} (hf : Monotone f) (hC : 0 ≤ C) :
      Monotone fun w ↦ if w ∈ U then f t + C else f w := fun v w hvw ↦ by
    by_cases hv : v ∈ U
    · simp [hv, hU hvw hv]
    · by_cases hw : w ∈ U
      · simpa [hv, hw] using (hf (ht v hv)).trans (le_add_of_nonneg_right hC)
      · simpa [hv, hw] using hf hvw
  have hzero {f : ℝ≥0 → ℝ} {C : ℝ} (hf : ∀ w, 0 ≤ f w) (hC : 0 ≤ C) (w : ℝ≥0) :
      0 ≤ if w ∈ U then f t + C else f w := by
    split_ifs
    exacts [add_nonneg (hf t) hC, hf w]
  refine ⟨hmono h.monotone_left (posPart_nonneg D), hmono h.monotone_right (negPart_nonneg D),
    hzero h.left_nonneg (posPart_nonneg D) 0, hzero h.right_nonneg (negPart_nonneg D) 0,
    fun w hw ↦ ?_⟩
  by_cases hwU : w ∈ U
  · have h1 := abs_le.1 (hd w hw hwU)
    have h2 := posPart_sub_negPart D
    simp only [hwU, ite_true]
    constructor <;> linarith [hD.1, hD.2, h1.1, h1.2]
  · simpa [hwU] using h.mem_Icc w (hS w hw hwU)

end IsConfining

/-- Every càdlàg path can be confined to a nondegenerate interval up to any given time. -/
private theorem exists_isConfining {b : ℝ} (hb : 0 < b) (x : Cadlag ℝ) (t : ℝ≥0) :
    ∃ k m, IsConfining b x (Iic t) k m := by
  -- Cut the time axis into cells on which the path moves by less than `b / 2`. A confining pair can
  -- be continued by constants from each cell to the next one.
  obtain ⟨v, p, hp0, hpv, hp, hosc⟩ := x.isCadlag.exists_partition_dist_lt (half_pos hb) (t + 1)
  have hD {y : ℝ} : y + (b / 2 - y) ∈ Icc (b / 2) (b - b / 2) := by constructor <;> linarith
  have hcell (i : Fin (v + 1)) : ∃ k m, IsConfining b x (Iio (p i)) k m := by
    induction i using Fin.induction with
    | zero => exact ⟨0, 0, monotone_const, monotone_const, le_rfl, le_rfl, by simp [hp0]⟩
    | succ i ih =>
      obtain ⟨k, m, hkm⟩ := ih
      refine ⟨_, _, hkm.extend (d := x (p i.castSucc)) (IsUpperSet.Ici (p i.castSucc))
        (fun w hw ↦ (not_le.1 hw).le) (fun w _ ↦ not_le.1) (fun w hw hiw ↦ ?_) hD⟩
      rw [← Real.dist_eq]
      exact (hosc i w ⟨hiw, hw⟩ _ ⟨le_rfl, hp i.castSucc_lt_succ⟩).le
  obtain ⟨k, m, hkm⟩ := hcell (Fin.last v)
  exact ⟨k, m, hkm.mono (hpv ▸ Iic_subset_Iio.2 (lt_add_one t))⟩

/-! ### The least pushes -/

/-- The infimum of the upward pushes at time `t` of the pairs that confine `x` to `[0, b]` up to
time `t`. -/
private noncomputable def leastPush (b : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  sInf {a | ∃ k m, IsConfining b x (Iic t) k m ∧ k t = a}

section LeastPush

variable {b : ℝ} {x k m : ℝ≥0 → ℝ} {s t : ℝ≥0}

/-- The least push lies below the upward push of every confining pair. -/
private theorem leastPush_le (h : IsConfining b x (Iic t) k m) : leastPush b x t ≤ k t :=
  csInf_le ⟨0, fun _ ⟨_, _, h, ha⟩ ↦ ha ▸ h.left_nonneg t⟩ ⟨k, m, h, rfl⟩

/-- A lower bound of the upward pushes of all confining pairs is a lower bound of the least push. -/
private theorem le_leastPush {a : ℝ} (hx : ∃ k m, IsConfining b x (Iic t) k m)
    (h : ∀ k m, IsConfining b x (Iic t) k m → a ≤ k t) : a ≤ leastPush b x t :=
  let ⟨k, m, hkm⟩ := hx
  le_csInf ⟨k t, k, m, hkm, rfl⟩ fun _ ⟨k, m, hkm, ha⟩ ↦ ha ▸ h k m hkm

/-- The least push is nondecreasing in time. -/
private theorem monotone_leastPush (hx : ∀ t, ∃ k m, IsConfining b x (Iic t) k m) :
    Monotone (leastPush b x) := fun _ t hst ↦
  le_leastPush (hx t) fun _ _ h ↦
    (leastPush_le (h.mono (Iic_subset_Iic.2 hst))).trans (h.monotone_left hst)

/-- The two least pushes confine the path at all times. -/
private theorem isConfining_leastPush (hx : ∀ t, ∃ k m, IsConfining b x (Iic t) k m) :
    IsConfining b x univ (leastPush b x) (leastPush b fun t ↦ b - x t) := by
  have hx' (t : ℝ≥0) : ∃ k m, IsConfining b (fun t ↦ b - x t) (Iic t) k m :=
    let ⟨k, m, h⟩ := hx t
    ⟨m, k, h.symm⟩
  refine ⟨monotone_leastPush hx, monotone_leastPush hx', le_leastPush (hx 0) fun _ _ h ↦
    h.left_zero_nonneg, le_leastPush (hx' 0) fun _ _ h ↦ h.left_zero_nonneg, fun s _ ↦ ⟨?_, ?_⟩⟩
  · have : leastPush b (fun t ↦ b - x t) s - x s ≤ leastPush b x s :=
      le_leastPush (hx s) fun k m h ↦ by
        linarith [(h.mem_Icc s self_mem_Iic).1, leastPush_le h.symm]
    linarith
  · have : leastPush b x s + x s - b ≤ leastPush b (fun t ↦ b - x t) s :=
      le_leastPush (hx' s) fun k m h ↦ by
        have h1 := h.symm
        simp only [sub_sub_cancel] at h1
        linarith [(h1.mem_Icc s self_mem_Iic).2, leastPush_le h1]
    linarith

/-- If the path moves by at most `δ` after `s`, the least push grows by at most `δ`. -/
private theorem leastPush_le_add (hx : ∀ t, ∃ k m, IsConfining b x (Iic t) k m) {δ : ℝ}
    (h0 : 0 ≤ δ) (hδ : δ ≤ b / 4) (hst : s < t) (h : ∀ w ∈ Ioc s t, |x w - x s| ≤ δ) :
    leastPush b x t ≤ leastPush b x s + δ := by
  have hc := isConfining_leastPush hx
  have hz := hc.mem_Icc s (mem_univ s)
  obtain ⟨D, hD, hDδ⟩ : ∃ D, x s + leastPush b x s - leastPush b (fun t ↦ b - x t) s + D ∈
      Icc δ (b - δ) ∧ D ≤ δ := by
    rcases le_total (x s + leastPush b x s - leastPush b (fun t ↦ b - x t) s) (b / 2) with h2 | h2
    · exact ⟨δ, ⟨by linarith [hz.1], by linarith⟩, le_rfl⟩
    · exact ⟨-δ, ⟨by linarith, by linarith [hz.2]⟩, by linarith⟩
  have hle := leastPush_le (hc.extend (S' := Iic t) (IsUpperSet.Ioi s) (fun w ↦ not_lt.1)
    (fun w _ _ ↦ mem_univ w) (fun w hw hsw ↦ h w ⟨hsw, hw⟩) hD)
  rw [ite_eq_left (mem_Ioi.2 hst)] at hle
  exact hle.trans (add_le_add_right (posPart_def D ▸ sup_le hDδ h0) _)

/-- For `0 < b`, the least push for a right-continuous path that can be confined up to every time is
càdlàg. -/
private theorem isCadlag_leastPush (hb : 0 < b) (hx : ∀ t, ∃ k m, IsConfining b x (Iic t) k m)
    (hc : IsRightContinuous x) : IsCadlag (leastPush b x) := by
  refine (monotone_leastPush hx).isCadlag fun t ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw using
      ha.trans_le (monotone_leastPush hx (le_of_lt hw))
  · obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min (sub_pos.2 ha) (by positivity : 0 < b / 4))
    obtain ⟨v, hv, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      ((hc t).eventually (Metric.closedBall_mem_nhds (x t) hδ))
    filter_upwards [Ioc_mem_nhdsGT hv] with w hw
    have h1 := leastPush_le_add hx hδ.le (hδ'.le.trans (min_le_right _ _)) hw.1 fun u hu ↦ by
      simpa [Real.dist_eq] using hsub ⟨hu.1, hu.2.trans hw.2⟩
    linarith [hδ'.trans_le (min_le_left _ _)]

end LeastPush

/-! ### The two regulators and the reflected path -/

variable {b : ℝ} (x : Cadlag ℝ) {s t : ℝ≥0}

/-- The path `x` seen from the upper end of `[0, b]`. -/
private theorem coe_map_const_sub (b : ℝ) : ⇑(x.map (b - ·)) = fun t ↦ b - x t := by
  rw [coe_map x (by fun_prop), comp_def]

/-- The value of the path `x` seen from the upper end of `[0, b]`. -/
private theorem map_const_sub_apply (b : ℝ) (t : ℝ≥0) : x.map (b - ·) t = b - x t :=
  map_apply x (by fun_prop) t

/-- The *lower regulator* of the two-sided Skorokhod reflection of `x` in `[0, b]`: the smallest
upward push that, together with some downward push, keeps the path in `[0, b]`. It is only
meaningful for `0 < b`. -/
noncomputable def lowerSkorokhodRegulator (b : ℝ) (x : Cadlag ℝ) : Cadlag ℝ :=
  ofFun (leastPush b x)

/-- The *upper regulator* of the two-sided Skorokhod reflection of `x` in `[0, b]`: the lower
regulator of the path seen from the upper end of the interval. -/
noncomputable def upperSkorokhodRegulator (b : ℝ) (x : Cadlag ℝ) : Cadlag ℝ :=
  lowerSkorokhodRegulator b (x.map (b - ·))

/-- The *two-sided Skorokhod reflection* of the path `x` in `[0, b]`: the path plus its lower
regulator minus its upper regulator. -/
noncomputable def twoSidedSkorokhodReflection (b : ℝ) (x : Cadlag ℝ) : Cadlag ℝ :=
  ⟨fun t ↦ x t + lowerSkorokhodRegulator b x t - upperSkorokhodRegulator b x t,
    (x.isCadlag.add (lowerSkorokhodRegulator b x).isCadlag).sub
      (upperSkorokhodRegulator b x).isCadlag⟩

/-- The value of the reflected path. -/
theorem twoSidedSkorokhodReflection_apply (b : ℝ) (t : ℝ≥0) :
    twoSidedSkorokhodReflection b x t =
      x t + lowerSkorokhodRegulator b x t - upperSkorokhodRegulator b x t := by
  rfl

/-- For `0 < b`, the lower regulator is the least push for the path. -/
private theorem coe_lowerSkorokhodRegulator (hb : 0 < b) :
    ⇑(lowerSkorokhodRegulator b x) = leastPush b x :=
  coe_ofFun (isCadlag_leastPush hb (exists_isConfining hb x) x.isCadlag.isRightContinuous)

/-- For `0 < b`, the upper regulator is the least push for the path seen from the upper end. -/
private theorem coe_upperSkorokhodRegulator (hb : 0 < b) :
    ⇑(upperSkorokhodRegulator b x) = leastPush b fun t ↦ b - x t := by
  rw [upperSkorokhodRegulator, coe_lowerSkorokhodRegulator _ hb, coe_map_const_sub]

/-- The upper regulator is the lower regulator of the path seen from the upper end. -/
@[simp]
theorem lowerSkorokhodRegulator_map_const_sub (b : ℝ) :
    lowerSkorokhodRegulator b (x.map (b - ·)) = upperSkorokhodRegulator b x := by
  rfl

/-- The lower regulator is the upper regulator of the path seen from the upper end. -/
@[simp]
theorem upperSkorokhodRegulator_map_const_sub (b : ℝ) :
    upperSkorokhodRegulator b (x.map (b - ·)) = lowerSkorokhodRegulator b x := by
  rw [upperSkorokhodRegulator]
  congr 1
  ext t
  rw [map_const_sub_apply, map_const_sub_apply, sub_sub_cancel]

/-- Two-sided reflection commutes with turning the interval upside down. -/
@[simp]
theorem twoSidedSkorokhodReflection_map_const_sub (b : ℝ) :
    twoSidedSkorokhodReflection b (x.map (b - ·)) =
      (twoSidedSkorokhodReflection b x).map (b - ·) := by
  ext t
  rw [twoSidedSkorokhodReflection_apply, lowerSkorokhodRegulator_map_const_sub,
    upperSkorokhodRegulator_map_const_sub,
    map_const_sub_apply, map_const_sub_apply, twoSidedSkorokhodReflection_apply]
  ring

/-- For `0 < b`, the two regulators confine the path to `[0, b]` at all times. -/
theorem isConfining_lowerSkorokhodRegulator_upperSkorokhodRegulator (hb : 0 < b) :
    IsConfining b x univ (lowerSkorokhodRegulator b x) (upperSkorokhodRegulator b x) := by
  rw [coe_lowerSkorokhodRegulator x hb, coe_upperSkorokhodRegulator x hb]
  exact isConfining_leastPush (exists_isConfining hb x)

section LowerBound

variable {x} {k m : ℝ≥0 → ℝ}

/-- Two functions that confine a path confine the path seen from the upper end when exchanged. -/
private theorem isConfining_map_const_sub {S : Set ℝ≥0} (h : IsConfining b x S k m) :
    IsConfining b (x.map (b - ·)) S m k := by
  rw [coe_map_const_sub]
  exact h.symm

/-- The lower regulator at time `t` lies below the upward push of every pair of functions that
confines the path up to time `t`. -/
theorem lowerSkorokhodRegulator_le (h : IsConfining b x (Iic t) k m) :
    lowerSkorokhodRegulator b x t ≤ k t := by
  rw [lowerSkorokhodRegulator]
  by_cases hc : IsCadlag (leastPush b x)
  · rw [coe_ofFun hc]
    exact leastPush_le h
  · -- Otherwise the regulator is by definition the constant path with the value at time `0`.
    rw [ofFun_of_not_isCadlag hc, const_apply]
    exact (leastPush_le (h.mono (Iic_subset_Iic.2 zero_le))).trans (h.monotone_left zero_le)

/-- The upper regulator at time `t` lies below the downward push of every pair of functions that
confines the path up to time `t`. -/
theorem upperSkorokhodRegulator_le (h : IsConfining b x (Iic t) k m) :
    upperSkorokhodRegulator b x t ≤ m t := by
  rw [← lowerSkorokhodRegulator_map_const_sub]
  exact lowerSkorokhodRegulator_le (isConfining_map_const_sub h)

end LowerBound

/-- For `0 < b`, the reflected path takes values in `[0, b]`. -/
theorem twoSidedSkorokhodReflection_mem_Icc (hb : 0 < b) (t : ℝ≥0) :
    twoSidedSkorokhodReflection b x t ∈ Icc 0 b := by
  rw [twoSidedSkorokhodReflection_apply]
  exact (x.isConfining_lowerSkorokhodRegulator_upperSkorokhodRegulator hb).mem_Icc t (mem_univ t)

/-- For `0 < b`, the lower regulator is the regulator of the one-sided reflection of the path from
which the upper regulator is subtracted. -/
theorem lowerSkorokhodRegulator_eq_skorokhodRegulator (hb : 0 < b) {y : Cadlag ℝ}
    (hy : ∀ t, y t = x t - upperSkorokhodRegulator b x t) :
    lowerSkorokhodRegulator b x = y.skorokhodRegulator := by
  have h := x.isConfining_lowerSkorokhodRegulator_upperSkorokhodRegulator hb
  have hle (t : ℝ≥0) : y.skorokhodRegulator t ≤ lowerSkorokhodRegulator b x t :=
    (y.skorokhodRegulator_le_iff).2 ⟨h.left_nonneg t, fun s hs ↦ by
      linarith [hy s, (h.mem_Icc s (mem_univ s)).1, h.monotone_left hs]⟩
  -- The one-sided regulator of `y` and the upper regulator of `x` confine `x` as well.
  have hy' : IsConfining b x univ y.skorokhodRegulator (upperSkorokhodRegulator b x) :=
    ⟨y.monotone_skorokhodRegulator, h.monotone_right, y.skorokhodRegulator_nonneg 0,
      h.right_zero_nonneg, fun s hs ↦
      ⟨by linarith [hy s, y.skorokhodReflection_nonneg s, y.skorokhodReflection_apply s],
        by linarith [hle s, (h.mem_Icc s hs).2]⟩⟩
  exact ext fun t ↦ (lowerSkorokhodRegulator_le (hy'.mono (subset_univ (Iic t)))).antisymm (hle t)

/-- A path with values in `[0, b]` up to time `t` is confined without any push. -/
private theorem isConfining_zero (h : ∀ s ≤ t, x s ∈ Icc 0 b) : IsConfining b x (Iic t) 0 0 :=
  ⟨monotone_const, monotone_const, le_rfl, le_rfl, fun s hs ↦ by simpa using h s hs⟩

/-- For `0 < b`, the lower regulator vanishes as long as the path has not left `[0, b]`. -/
private theorem lowerSkorokhodRegulator_eq_zero (hb : 0 < b) (h : ∀ s ≤ t, x s ∈ Icc 0 b) :
    lowerSkorokhodRegulator b x t = 0 :=
  (lowerSkorokhodRegulator_le (x.isConfining_zero h)).antisymm
    ((x.isConfining_lowerSkorokhodRegulator_upperSkorokhodRegulator hb).left_nonneg t)

/-- For `0 < b`, the upper regulator vanishes as long as the path has not left `[0, b]`. -/
private theorem upperSkorokhodRegulator_eq_zero (hb : 0 < b) (h : ∀ s ≤ t, x s ∈ Icc 0 b) :
    upperSkorokhodRegulator b x t = 0 :=
  (upperSkorokhodRegulator_le (x.isConfining_zero h)).antisymm
    ((x.isConfining_lowerSkorokhodRegulator_upperSkorokhodRegulator hb).right_nonneg t)

/-- For `0 < b` and a path that starts in `[0, b]`, the lower regulator solves a one-sided
problem. -/
private theorem exists_isSkorokhodReflection_lower (hb : 0 < b) (h0 : x 0 ∈ Icc 0 b) :
    ∃ y, IsSkorokhodReflection y (twoSidedSkorokhodReflection b x)
      (lowerSkorokhodRegulator b x) := by
  let y : Cadlag ℝ := ⟨fun t ↦ x t - upperSkorokhodRegulator b x t,
    x.isCadlag.sub (upperSkorokhodRegulator b x).isCadlag⟩
  have hy (t : ℝ≥0) : y t = x t - upperSkorokhodRegulator b x t := rfl
  have hl := x.lowerSkorokhodRegulator_eq_skorokhodRegulator hb hy
  refine ⟨y, (y.isSkorokhodReflection_iff).2 ⟨?_, ext fun t ↦ ?_, hl⟩⟩
  · rw [hy, x.upperSkorokhodRegulator_eq_zero hb fun s hs ↦ nonpos_iff_eq_zero.1 hs ▸ h0, sub_zero]
    exact h0.1
  · rw [twoSidedSkorokhodReflection_apply, skorokhodReflection_apply, hl, hy, sub_add_eq_add_sub]

/-! ### The two-sided reflection problem -/

/-- The triple `(z, l, u)` solves the *two-sided Skorokhod reflection problem* in `[0, b]` for the
path `x`: the path `z = x + l - u` takes values in `[0, b]`, and `l` and `u` are nondecreasing,
start at `0` and increase only at times at which `z` is `0` and `b`, respectively. -/
structure IsTwoSidedSkorokhodReflection (b : ℝ) (x z l u : Cadlag ℝ) : Prop where
  /-- The reflected path is the path plus the lower regulator minus the upper one. -/
  eq_add_sub (t : ℝ≥0) : z t = x t + l t - u t
  /-- The reflected path takes values in the interval. -/
  mem_Icc (t : ℝ≥0) : z t ∈ Icc 0 b
  /-- The lower regulator is nondecreasing. -/
  monotone_lower : Monotone l
  /-- The upper regulator is nondecreasing. -/
  monotone_upper : Monotone u
  /-- The lower regulator starts at `0`. -/
  lower_apply_zero : l 0 = 0
  /-- The upper regulator starts at `0`. -/
  upper_apply_zero : u 0 = 0
  /-- The lower regulator does not charge the times at which the reflected path is positive. -/
  measure_lower_eq_zero : (StieltjesFunction.ofMonotone monotone_lower
    l.isCadlag.isRightContinuous).measure {t | 0 < z t} = 0
  /-- The upper regulator does not charge the times at which the reflected path is below `b`. -/
  measure_upper_eq_zero : (StieltjesFunction.ofMonotone monotone_upper
    u.isCadlag.isRightContinuous).measure {t | z t < b} = 0

namespace IsTwoSidedSkorokhodReflection

variable {x z l u : Cadlag ℝ}

/-- Turning the interval upside down exchanges the two regulators. -/
theorem symm (h : IsTwoSidedSkorokhodReflection b x z l u) :
    IsTwoSidedSkorokhodReflection b (x.map (b - ·)) (z.map (b - ·)) u l where
  eq_add_sub t := by
    rw [map_const_sub_apply, map_const_sub_apply, h.eq_add_sub]
    ring
  mem_Icc t := by
    rw [map_const_sub_apply]
    exact ⟨by linarith [(h.mem_Icc t).2], by linarith [(h.mem_Icc t).1]⟩
  monotone_lower := h.monotone_upper
  monotone_upper := h.monotone_lower
  lower_apply_zero := h.upper_apply_zero
  upper_apply_zero := h.lower_apply_zero
  measure_lower_eq_zero := by
    simpa only [map_const_sub_apply, sub_pos] using h.measure_upper_eq_zero
  measure_upper_eq_zero := by
    simpa only [map_const_sub_apply, sub_lt_self_iff] using h.measure_lower_eq_zero

/-- For a solution of the two-sided problem, the lower regulator is the regulator of the one-sided
reflection of the path from which the upper regulator is subtracted. -/
theorem isSkorokhodReflection (h : IsTwoSidedSkorokhodReflection b x z l u) {y : Cadlag ℝ}
    (hy : ∀ t, y t = x t - u t) : IsSkorokhodReflection y z l where
  eq_add t := by rw [h.eq_add_sub, hy, sub_add_eq_add_sub]
  nonneg t := (h.mem_Icc t).1
  monotone := h.monotone_lower
  apply_zero := h.lower_apply_zero
  measure_setOf_pos_eq_zero := h.measure_lower_eq_zero

/-- The lower regulator of a solution solves a one-sided reflection problem. -/
private theorem exists_isSkorokhodReflection (h : IsTwoSidedSkorokhodReflection b x z l u) :
    ∃ y, IsSkorokhodReflection y z l :=
  ⟨⟨fun t ↦ x t - u t, x.isCadlag.sub u.isCadlag⟩, h.isSkorokhodReflection fun _ ↦ rfl⟩

/-- The regulators of a solution confine the path to `[0, b]` at all times. -/
theorem isConfining (h : IsTwoSidedSkorokhodReflection b x z l u) : IsConfining b x univ l u where
  monotone_left := h.monotone_lower
  monotone_right := h.monotone_upper
  left_zero_nonneg := h.lower_apply_zero.ge
  right_zero_nonneg := h.upper_apply_zero.ge
  mem_Icc t _ := h.eq_add_sub t ▸ h.mem_Icc t

/-- The lower regulator is constant on every interval on which the reflected path is positive. -/
theorem lower_eq_of_forall_pos (h : IsTwoSidedSkorokhodReflection b x z l u) (hst : s ≤ t)
    (hz : ∀ v ∈ Ioc s t, 0 < z v) : l s = l t :=
  let ⟨_, hy⟩ := h.exists_isSkorokhodReflection
  hy.eq_of_forall_pos hst hz

/-- The upper regulator is constant on every interval on which the reflected path is below `b`. -/
theorem upper_eq_of_forall_lt (h : IsTwoSidedSkorokhodReflection b x z l u) (hst : s ≤ t)
    (hz : ∀ v ∈ Ioc s t, z v < b) : u s = u t :=
  h.symm.lower_eq_of_forall_pos hst fun v hv ↦ by
    rw [map_const_sub_apply]
    exact sub_pos.2 (hz v hv)

/-- The lower regulator has no jump at a time at which the reflected path is positive. -/
theorem lower_le_leftLim_of_pos (h : IsTwoSidedSkorokhodReflection b x z l u) (hz : 0 < z t) :
    l t ≤ leftLim l t :=
  let ⟨_, hy⟩ := h.exists_isSkorokhodReflection
  hy.le_leftLim_of_pos hz

/-- The upper regulator has no jump at a time at which the reflected path is below `b`. -/
theorem upper_le_leftLim_of_lt (h : IsTwoSidedSkorokhodReflection b x z l u) (hz : z t < b) :
    u t ≤ leftLim u t :=
  h.symm.lower_le_leftLim_of_pos (by
    rw [map_const_sub_apply]
    exact sub_pos.2 hz)

variable {k m : ℝ≥0 → ℝ}

/-- If the upper regulator is below `m` at `s` and the lower one is above `k`, then the reflected
path is positive. -/
private theorem pos_of_lt (h : IsTwoSidedSkorokhodReflection b x z l u)
    (hkm : IsConfining b x (Iic t) k m) (hs : s ≤ t) (hu : u s ≤ m s) (hl : k s < l s) :
    0 < z s := by
  linarith [h.eq_add_sub s, (hkm.mem_Icc s hs).1]

/-- If the regulators are below `k` and `m` just before a time at which the reflected path is below
`b`, then they are so at this time. -/
private theorem le_of_leftLim_le (h : IsTwoSidedSkorokhodReflection b x z l u)
    (hkm : IsConfining b x (Iic t) k m) (hs : s ≤ t) (hz : z s < b)
    (hl : leftLim l s ≤ k s) (hu : leftLim u s ≤ m s) : l s ≤ k s ∧ u s ≤ m s := by
  have hus : u s ≤ m s := (h.upper_le_leftLim_of_lt hz).trans hu
  refine ⟨?_, hus⟩
  by_contra! hls
  exact ((h.lower_le_leftLim_of_pos (h.pos_of_lt hkm hs hus hls)).trans hl).not_gt hls

/-- If the regulators are below `k` and `m` at a time `s < t` at which the reflected path is below
`b`, then they are so at some later time. -/
private theorem exists_le_of_le (h : IsTwoSidedSkorokhodReflection b x z l u)
    (hkm : IsConfining b x (Iic t) k m) (hs : s < t) (hz : z s < b)
    (hl : l s ≤ k s) (hu : u s ≤ m s) : ∃ v ∈ Ioc s t, l v ≤ k v ∧ u v ≤ m v := by
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    ((z.isCadlag.isRightContinuous s).eventually (gt_mem_nhds hz))
  have hv : s < min c t := lt_min hc hs
  -- The upper regulator is constant on `(s, v]`, where `v = min c t`.
  have huw {w : ℝ≥0} (hw : w ∈ Ioc s (min c t)) : u w ≤ m w := by
    rw [← h.upper_eq_of_forall_lt hw.1.le fun r hr ↦
      hsub ⟨hr.1, hr.2.trans (hw.2.trans (min_le_left _ _))⟩]
    exact hu.trans (hkm.monotone_right hw.1.le)
  by_contra! hcon
  have hlw {w : ℝ≥0} (hw : w ∈ Ioc s (min c t)) : k w < l w :=
    not_le.1 fun hle ↦ (hcon w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩ hle).not_ge (huw hw)
  -- So the reflected path is positive on `(s, v]` and the lower regulator is constant there too.
  have hls := h.lower_eq_of_forall_pos hv.le fun w hw ↦
    h.pos_of_lt hkm (hw.2.trans (min_le_right _ _)) (huw hw) (hlw hw)
  exact (hls ▸ hlw ⟨hv, le_rfl⟩).not_ge (hl.trans (hkm.monotone_left hv.le))

/-- **The regulators are minimal.** For `0 < b`, the regulators of a solution lie below every pair
of functions that confines the path to `[0, b]` up to time `t`. -/
theorem le_of_isConfining (h : IsTwoSidedSkorokhodReflection b x z l u) (hb : 0 < b)
    (hkm : IsConfining b x (Iic t) k m) : l t ≤ k t ∧ u t ≤ m t := by
  -- Let `s` be the supremum of the times `v ≤ t` at which the claim holds.
  let A := {v | v ≤ t ∧ l v ≤ k v ∧ u v ≤ m v}
  have hA0 : (0 : ℝ≥0) ∈ A := ⟨zero_le, h.lower_apply_zero.trans_le hkm.left_zero_nonneg,
    h.upper_apply_zero.trans_le hkm.right_zero_nonneg⟩
  have hAt : BddAbove A := ⟨t, fun v hv ↦ hv.1⟩
  have hst : sSup A ≤ t := csSup_le ⟨0, hA0⟩ fun v hv ↦ hv.1
  have hkm' := isConfining_map_const_sub hkm
  have hz' (h0 : b ≤ z (sSup A)) : z.map (b - ·) (sSup A) < b := by
    rw [map_const_sub_apply]
    linarith
  have hs : l (sSup A) ≤ k (sSup A) ∧ u (sSup A) ≤ m (sSup A) := by
    have hlub := isLUB_csSup ⟨0, hA0⟩ hAt
    have hl := h.monotone_lower.leftLim_le_of_isLUB hlub ⟨0, hA0⟩ fun v hv ↦
      hv.2.1.trans (hkm.monotone_left (hlub.1 hv))
    have hu := h.monotone_upper.leftLim_le_of_isLUB hlub ⟨0, hA0⟩ fun v hv ↦
      hv.2.2.trans (hkm.monotone_right (hlub.1 hv))
    rcases lt_or_ge (z (sSup A)) b with hz | hz
    · exact h.le_of_leftLim_le hkm hst hz hl hu
    · exact (h.symm.le_of_leftLim_le hkm' hst (hz' hz) hu hl).symm
  rcases hst.eq_or_lt with he | hlt
  · rwa [he] at hs
  -- If `s < t`, the claim also holds at some time after `s`.
  exfalso
  obtain ⟨v, hv, hvA⟩ : ∃ v ∈ Ioc (sSup A) t, l v ≤ k v ∧ u v ≤ m v := by
    rcases lt_or_ge (z (sSup A)) b with hz | hz
    · exact h.exists_le_of_le hkm hlt hz hs.1 hs.2
    · exact (h.symm.exists_le_of_le hkm' hlt (hz' hz) hs.2 hs.1).imp fun _ ↦ And.imp_right And.symm
  exact hv.1.not_ge (le_csSup hAt ⟨hv.2, hvA⟩)

/-- For `0 < b`, the lower regulator of a solution is the explicit one. -/
private theorem eq_lowerSkorokhodRegulator (h : IsTwoSidedSkorokhodReflection b x z l u)
    (hb : 0 < b) : l = lowerSkorokhodRegulator b x :=
  ext fun t ↦ (h.le_of_isConfining hb
    ((x.isConfining_lowerSkorokhodRegulator_upperSkorokhodRegulator hb).mono
      (subset_univ (Iic t)))).1.antisymm
    (lowerSkorokhodRegulator_le (h.isConfining.mono (subset_univ (Iic t))))

/-- For `0 < b`, the upper regulator of a solution is the explicit one. -/
private theorem eq_upperSkorokhodRegulator (h : IsTwoSidedSkorokhodReflection b x z l u)
    (hb : 0 < b) : u = upperSkorokhodRegulator b x := by
  rw [h.symm.eq_lowerSkorokhodRegulator hb, lowerSkorokhodRegulator_map_const_sub]

/-- For `0 < b`, the lower regulator of a solution is continuous wherever the path is. -/
theorem continuousAt_lower (h : IsTwoSidedSkorokhodReflection b x z l u) (hb : 0 < b)
    (hx : ContinuousAt x t) : ContinuousAt l t := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact l.continuousAt_zero
  have hle : l t ≤ leftLim l t := by
    rcases (h.mem_Icc t).1.eq_or_lt with hz | hz
    · -- The upper regulator has no jump at `t`, and the left limit of `z` is nonnegative.
      have hu := h.upper_le_leftLim_of_lt (hz ▸ hb)
      have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
      have hlim := ((hx.mono_left nhdsWithin_le_nhds).add (h.monotone_lower.tendsto_leftLim t)).sub
        (h.monotone_upper.tendsto_leftLim t)
      have h0 := ge_of_tendsto' hlim fun s ↦ h.eq_add_sub s ▸ (h.mem_Icc s).1
      linarith [h.eq_add_sub t]
    · exact h.lower_le_leftLim_of_pos hz
  exact l.isCadlag.inseparable_leftLim_iff.1
    (.of_eq ((h.monotone_lower.leftLim_le le_rfl).antisymm hle))

/-- For `0 < b`, the upper regulator of a solution is continuous wherever the path is. -/
theorem continuousAt_upper (h : IsTwoSidedSkorokhodReflection b x z l u) (hb : 0 < b)
    (hx : ContinuousAt x t) : ContinuousAt u t := by
  refine h.symm.continuousAt_lower hb ?_
  rw [coe_map_const_sub]
  exact continuousAt_const.sub hx

/-- The reflected path of a solution is continuous wherever the path is. -/
theorem continuousAt (h : IsTwoSidedSkorokhodReflection b x z l u) (hx : ContinuousAt x t) :
    ContinuousAt z t := by
  rcases le_or_gt b 0 with hb | hb
  · have hz : ⇑z = fun _ ↦ 0 := funext fun s ↦
      ((h.mem_Icc s).2.trans hb).antisymm (h.mem_Icc s).1
    rw [hz]
    exact continuousAt_const
  rw [funext h.eq_add_sub]
  exact (hx.add (h.continuousAt_lower hb hx)).sub (h.continuousAt_upper hb hx)

end IsTwoSidedSkorokhodReflection

variable {x}

/-- **Existence in the two-sided Skorokhod reflection problem.** For `0 < b` and a path that starts
in `[0, b]`, the reflected path and the two regulators solve the problem. -/
theorem isTwoSidedSkorokhodReflection (hb : 0 < b) (h0 : x 0 ∈ Icc 0 b) :
    IsTwoSidedSkorokhodReflection b x (twoSidedSkorokhodReflection b x)
      (lowerSkorokhodRegulator b x) (upperSkorokhodRegulator b x) := by
  have h := x.isConfining_lowerSkorokhodRegulator_upperSkorokhodRegulator hb
  have hx (s : ℝ≥0) (hs : s ≤ 0) : x s ∈ Icc 0 b := nonpos_iff_eq_zero.1 hs ▸ h0
  obtain ⟨y, hy⟩ := x.exists_isSkorokhodReflection_lower hb h0
  obtain ⟨y', hy'⟩ := (x.map (b - ·)).exists_isSkorokhodReflection_lower hb (by
    rw [map_const_sub_apply]
    exact ⟨by linarith [h0.2], by linarith [h0.1]⟩)
  refine ⟨x.twoSidedSkorokhodReflection_apply b, x.twoSidedSkorokhodReflection_mem_Icc hb,
    h.monotone_left, h.monotone_right, x.lowerSkorokhodRegulator_eq_zero hb hx,
    x.upperSkorokhodRegulator_eq_zero hb hx, hy.measure_setOf_pos_eq_zero, ?_⟩
  simpa only [lowerSkorokhodRegulator_map_const_sub, twoSidedSkorokhodReflection_map_const_sub,
    map_const_sub_apply, sub_pos] using hy'.measure_setOf_pos_eq_zero

/-- **The two-sided Skorokhod reflection problem** in `[0, b]` with `0 < b` is solvable exactly for
the paths that start in `[0, b]`, and then its only solution is given by the two regulators. -/
theorem isTwoSidedSkorokhodReflection_iff (hb : 0 < b) {z l u : Cadlag ℝ} :
    IsTwoSidedSkorokhodReflection b x z l u ↔ x 0 ∈ Icc 0 b ∧ z = twoSidedSkorokhodReflection b x ∧
      l = lowerSkorokhodRegulator b x ∧ u = upperSkorokhodRegulator b x := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, hz, hl, hu⟩ ↦ hz ▸ hl ▸ hu ▸ isTwoSidedSkorokhodReflection hb h0⟩
  have hl := h.eq_lowerSkorokhodRegulator hb
  have hu := h.eq_upperSkorokhodRegulator hb
  refine ⟨by simpa [h.eq_add_sub, h.lower_apply_zero, h.upper_apply_zero] using h.mem_Icc 0,
    ext fun t ↦ ?_, hl, hu⟩
  rw [h.eq_add_sub, hl, hu, twoSidedSkorokhodReflection_apply]

/-- A one-sided reflection that stays below `b` is a two-sided reflection without upper
regulator. -/
theorem IsSkorokhodReflection.isTwoSidedSkorokhodReflection {z l : Cadlag ℝ}
    (h : IsSkorokhodReflection x z l) (hz : ∀ t, z t ≤ b) :
    IsTwoSidedSkorokhodReflection b x z l (const 0) where
  eq_add_sub t := by rw [h.eq_add, const_apply, sub_zero]
  mem_Icc t := ⟨h.nonneg t, hz t⟩
  monotone_lower := h.monotone
  monotone_upper := by simpa using monotone_const
  lower_apply_zero := h.apply_zero
  upper_apply_zero := const_apply 0 0
  measure_lower_eq_zero := h.measure_setOf_pos_eq_zero
  measure_upper_eq_zero := by
    have h0 : StieltjesFunction.ofMonotone (f := const (0 : ℝ)) (by simpa using monotone_const)
        (const 0).isCadlag.isRightContinuous = StieltjesFunction.const ℝ≥0 0 := by
      ext
      simp
    rw [h0, StieltjesFunction.measure_const, FunLike.coe_zero, Pi.zero_apply]

/-- For `0 < b`, the two-sided reflection fixes exactly the paths with values in `[0, b]`. -/
theorem twoSidedSkorokhodReflection_eq_self_iff (hb : 0 < b) :
    twoSidedSkorokhodReflection b x = x ↔ ∀ t, x t ∈ Icc 0 b := by
  refine ⟨fun h t ↦ h ▸ x.twoSidedSkorokhodReflection_mem_Icc hb t, fun h ↦ ext fun t ↦ ?_⟩
  rw [twoSidedSkorokhodReflection_apply, x.lowerSkorokhodRegulator_eq_zero hb fun s _ ↦ h s,
    x.upperSkorokhodRegulator_eq_zero hb fun s _ ↦ h s, add_zero, sub_zero]

/-- For `0 < b`, the lower regulator at time `t` depends only on the path up to time `t`. -/
theorem lowerSkorokhodRegulator_congr (hb : 0 < b) {y : Cadlag ℝ} (h : ∀ s ≤ t, x s = y s) :
    lowerSkorokhodRegulator b x t = lowerSkorokhodRegulator b y t := by
  have hx := (x.isConfining_lowerSkorokhodRegulator_upperSkorokhodRegulator hb).mono
    (subset_univ (Iic t))
  have hy := (y.isConfining_lowerSkorokhodRegulator_upperSkorokhodRegulator hb).mono
    (subset_univ (Iic t))
  exact (lowerSkorokhodRegulator_le (hy.congr fun s hs ↦ (h s hs).symm)).antisymm
    (lowerSkorokhodRegulator_le (hx.congr h))

/-- For `0 < b`, the upper regulator at time `t` depends only on the path up to time `t`. -/
theorem upperSkorokhodRegulator_congr (hb : 0 < b) {y : Cadlag ℝ} (h : ∀ s ≤ t, x s = y s) :
    upperSkorokhodRegulator b x t = upperSkorokhodRegulator b y t := by
  rw [← lowerSkorokhodRegulator_map_const_sub, ← lowerSkorokhodRegulator_map_const_sub]
  exact lowerSkorokhodRegulator_congr hb fun s hs ↦ by
    rw [map_const_sub_apply, map_const_sub_apply, h s hs]

/-- For `0 < b`, the two-sided reflection at time `t` depends only on the path up to time `t`. -/
theorem twoSidedSkorokhodReflection_congr (hb : 0 < b) {y : Cadlag ℝ} (h : ∀ s ≤ t, x s = y s) :
    twoSidedSkorokhodReflection b x t = twoSidedSkorokhodReflection b y t := by
  rw [twoSidedSkorokhodReflection_apply, twoSidedSkorokhodReflection_apply, h t le_rfl,
    lowerSkorokhodRegulator_congr hb h, upperSkorokhodRegulator_congr hb h]

end TauCeti.Cadlag

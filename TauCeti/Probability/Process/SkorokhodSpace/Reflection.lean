/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.Probability.Process.SkorokhodSpace.Reflected
import TauCeti.Topology.Order.Monotone.OneSidedLimit

/-!
# The Skorokhod reflection map

Let `x` be a real càdlàg path on `ℝ≥0` with `0 ≤ x 0`. The *Skorokhod reflection problem* asks for
a nondecreasing càdlàg path `l` with `l 0 = 0` that pushes `x` upwards just enough to keep it
nonnegative: the reflected path `z = x + l` is nonnegative, and `l` increases only at times at
which `z` is `0`, in the sense that the Stieltjes measure of `l` gives mass `0` to `{t | 0 < z t}`.

The problem has exactly one solution. Its *regulator* is the running supremum of the negative part
of the path, `l t = sup_{s ≤ t} (x s)⁻`. The regulator is also the smallest nonnegative
nondecreasing function that keeps the path nonnegative. If `x` is continuous, so are `l` and `z`.

In Tanaka's formula `|B| = β + L` for a Brownian motion `B`, almost every path of `|B|` is the
reflection of the path of the Brownian motion `β`, and the local time `L` of `B` at `0` is the
regulator. This is not proved here.

## Main definitions

* `TauCeti.Cadlag.IsSkorokhodReflection`: the pair `(z, l)` solves the reflection problem for `x`.
* `TauCeti.Cadlag.skorokhodRegulator`, `TauCeti.Cadlag.skorokhodReflection`: the explicit solution.

## Main results

* `TauCeti.Cadlag.isSkorokhodReflection_iff`: a solution exists exactly when `0 ≤ x 0`, and
  then it is unique.
* `TauCeti.Cadlag.IsSkorokhodReflection.le_of_forall_nonneg_add`: the regulator is minimal.
* `TauCeti.Cadlag.skorokhodRegulator_eq_negPart_runningInf`: the regulator is the negative part of
  the running infimum of the path.
* `TauCeti.Cadlag.dist_skorokhodRegulator_le`, `TauCeti.Cadlag.dist_skorokhodReflection_le`: both
  maps are Lipschitz for the uniform distance up to a time, with constants `1` and `2`.
* `TauCeti.Cadlag.skorokhodReflection_eq_self_iff`: reflection fixes exactly the nonnegative paths.
* `TauCeti.Cadlag.continuousAt_skorokhodReflection`: reflection preserves continuity at a time.

## References

* D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter VI, Lemma 2.1, for continuous paths.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

/-- The pair `(z, l)` solves the *Skorokhod reflection problem* for the path `x`: the path
`z = x + l` is nonnegative, and `l` is nondecreasing, starts at `0` and increases only at times at
which `z` is `0`. -/
structure IsSkorokhodReflection (x z l : Cadlag ℝ) : Prop where
  /-- The reflected path is the sum of the path and the regulator. -/
  eq_add (t : ℝ≥0) : z t = x t + l t
  /-- The reflected path is nonnegative. -/
  nonneg (t : ℝ≥0) : 0 ≤ z t
  /-- The regulator is nondecreasing. -/
  monotone : Monotone l
  /-- The regulator starts at `0`. -/
  apply_zero : l 0 = 0
  /-- The regulator does not charge the times at which the reflected path is positive. -/
  measure_setOf_pos_eq_zero :
    (StieltjesFunction.ofMonotone monotone l.isCadlag.isRightContinuous).measure {t | 0 < z t} = 0

namespace IsSkorokhodReflection

variable {x z l : Cadlag ℝ} {s t : ℝ≥0}

/-- The regulator is constant on every interval on which the reflected path is positive. -/
theorem eq_of_forall_pos (h : IsSkorokhodReflection x z l) (hst : s ≤ t)
    (hz : ∀ u ∈ Ioc s t, 0 < z u) : l s = l t := by
  have hsub : Ioc s t ⊆ {u | 0 < z u} := hz
  have h0 := measure_mono_null hsub h.measure_setOf_pos_eq_zero
  rw [StieltjesFunction.measure_Ioc, StieltjesFunction.coe_ofMonotone, ENNReal.ofReal_eq_zero,
    sub_nonpos] at h0
  exact (h.monotone hst).antisymm h0

/-- The regulator has no jump at a time at which the reflected path is positive. -/
theorem le_leftLim_of_pos (h : IsSkorokhodReflection x z l) (hz : 0 < z t) : l t ≤ leftLim l t := by
  have h0 := measure_mono_null (singleton_subset_iff.2 hz) h.measure_setOf_pos_eq_zero
  rwa [StieltjesFunction.measure_singleton, StieltjesFunction.coe_ofMonotone,
    ENNReal.ofReal_eq_zero, sub_nonpos] at h0

/-- **The regulator is minimal.** Every nonnegative nondecreasing function `k` that keeps `x + k`
nonnegative lies above the regulator. -/
theorem le_of_forall_nonneg_add (h : IsSkorokhodReflection x z l) {k : ℝ≥0 → ℝ}
    (hk : Monotone k) (h0 : 0 ≤ k 0) (hxk : ∀ t, 0 ≤ x t + k t) (t : ℝ≥0) : l t ≤ k t := by
  by_contra! hlt
  -- Let `s = sSup A` be the supremum of the times `u ≤ t` with `l u ≤ k u`. After `s` the reflected
  -- path is positive, so `l` stays constant.
  have hpos {u : ℝ≥0} (hu : k u < l u) : 0 < z u := by
    linarith [h.eq_add u, hxk u]
  let A := {u | u ≤ t ∧ l u ≤ k u}
  have hA0 : (0 : ℝ≥0) ∈ A := ⟨zero_le, h.apply_zero.trans_le h0⟩
  have hAt : BddAbove A := ⟨t, fun u hu ↦ hu.1⟩
  have hst : sSup A ≤ t := csSup_le ⟨0, hA0⟩ fun u hu ↦ hu.1
  have hafter {u : ℝ≥0} (hu : sSup A < u) (hut : u ≤ t) : k u < l u :=
    not_le.1 fun hle ↦ hu.not_ge (le_csSup hAt ⟨hut, hle⟩)
  rw [← h.eq_of_forall_pos hst fun u hu ↦ hpos (hafter hu.1 hu.2)] at hlt
  rcases le_or_gt (l (sSup A)) (k (sSup A)) with hs | hs
  · exact hlt.not_ge (hs.trans (hk hst))
  · -- Here `l` has no jump at `s`, and times with `l ≤ k` accumulate at `s` from the left.
    have hlim := h.monotone.leftLim_le_of_isLUB (isLUB_csSup ⟨0, hA0⟩ hAt) ⟨0, hA0⟩ fun u hu ↦
      hu.2.trans (hk hu.1)
    exact ((h.le_leftLim_of_pos (hpos hs)).trans hlim).not_gt hlt

/-- **Uniqueness in the Skorokhod reflection problem**, for the regulator. -/
theorem regulator_unique (h : IsSkorokhodReflection x z l) {z' l' : Cadlag ℝ}
    (h' : IsSkorokhodReflection x z' l') : l = l' := by
  ext t
  exact (h.le_of_forall_nonneg_add h'.monotone h'.apply_zero.ge
    (fun u ↦ h'.eq_add u ▸ h'.nonneg u) t).antisymm
    (h'.le_of_forall_nonneg_add h.monotone h.apply_zero.ge (fun u ↦ h.eq_add u ▸ h.nonneg u) t)

end IsSkorokhodReflection

variable (x y : Cadlag ℝ) {s t : ℝ≥0}

/-- The *regulator* `t ↦ sup_{s ≤ t} (x s)⁻` of the Skorokhod reflection of the path `x`. -/
noncomputable def skorokhodRegulator : Cadlag ℝ :=
  (x.map (·⁻)).runningSup

/-- The *Skorokhod reflection* of the path `x` at `0`: the path plus its regulator. -/
noncomputable def skorokhodReflection : Cadlag ℝ :=
  ⟨fun t ↦ x t + x.skorokhodRegulator t, x.isCadlag.add x.skorokhodRegulator.isCadlag⟩

/-- The regulator at `t` is the supremum of the negative part of the path over `[0, t]`. -/
theorem skorokhodRegulator_apply (t : ℝ≥0) :
    x.skorokhodRegulator t = sSup ((fun s ↦ (x s)⁻) '' Iic t) := by
  rw [skorokhodRegulator, runningSup_apply, coe_map x continuous_negPart, comp_def]

/-- The regulator starts at the negative part of the initial value of the path. -/
@[simp]
theorem skorokhodRegulator_zero : x.skorokhodRegulator 0 = (x 0)⁻ := by
  rw [skorokhodRegulator, runningSup_zero, map_apply_zero]

/-- The regulator at `t` is the larger of its left limit and the negative part of `x t`. -/
theorem skorokhodRegulator_eq_max_leftLim (t : ℝ≥0) :
    x.skorokhodRegulator t = max (leftLim x.skorokhodRegulator t) (x t)⁻ := by
  simpa only [skorokhodRegulator, map_apply x continuous_negPart] using
    (x.map (·⁻)).runningSup_eq_max_leftLim t

/-- The regulator at `t` is bounded by `a` exactly when `0 ≤ a` and the path stays above `-a` up
to time `t`. -/
theorem skorokhodRegulator_le_iff {a : ℝ} :
    x.skorokhodRegulator t ≤ a ↔ 0 ≤ a ∧ ∀ s ≤ t, -a ≤ x s := by
  simp only [skorokhodRegulator, runningSup_le_iff, map_apply x continuous_negPart]
  simp only [negPart_def, sup_le_iff, neg_le]
  exact ⟨fun h ↦ ⟨(h t le_rfl).2, fun s hs ↦ (h s hs).1⟩, fun h s hs ↦ ⟨h.2 s hs, h.1⟩⟩

/-- The regulator is the negative part of the running infimum of the path. -/
theorem skorokhodRegulator_eq_negPart_runningInf (t : ℝ≥0) :
    x.skorokhodRegulator t = (runningInf x t)⁻ :=
  eq_of_forall_ge_iff fun a ↦ by
    rw [skorokhodRegulator_le_iff, negPart_def, sup_le_iff, neg_le, le_runningInf_iff, and_comm]

variable {x} in
/-- The regulator at `t` dominates the negated path at every earlier time. -/
theorem neg_le_skorokhodRegulator (hst : s ≤ t) : -x s ≤ x.skorokhodRegulator t :=
  neg_le.1 (((x.skorokhodRegulator_le_iff).1 le_rfl).2 s hst)

/-- The value of the reflected path. -/
theorem skorokhodReflection_apply (t : ℝ≥0) :
    x.skorokhodReflection t = x t + x.skorokhodRegulator t := by
  rfl

/-- The regulator is nonnegative. -/
theorem skorokhodRegulator_nonneg (t : ℝ≥0) : 0 ≤ x.skorokhodRegulator t :=
  ((x.skorokhodRegulator_le_iff).1 le_rfl).1

/-- The regulator is nondecreasing. -/
theorem monotone_skorokhodRegulator : Monotone x.skorokhodRegulator :=
  monotone_runningSup _

/-- The reflected path is nonnegative. -/
theorem skorokhodReflection_nonneg (t : ℝ≥0) : 0 ≤ x.skorokhodReflection t := by
  rw [skorokhodReflection_apply]
  exact neg_le_iff_add_nonneg'.1 (neg_le_skorokhodRegulator le_rfl)

/-- The reflected path starts at the positive part of the initial value of the path. -/
@[simp]
theorem skorokhodReflection_zero : x.skorokhodReflection 0 = (x 0)⁺ := by
  rw [skorokhodReflection_apply, skorokhodRegulator_zero, ← eq_sub_iff_add_eq, posPart_sub_negPart]

/-- The regulator vanishes up to time `t` exactly when the path is nonnegative up to time `t`. -/
theorem skorokhodRegulator_eq_zero_iff :
    x.skorokhodRegulator t = 0 ↔ ∀ s ≤ t, 0 ≤ x s := by
  rw [← (x.skorokhodRegulator_nonneg t).ge_iff_eq', skorokhodRegulator_le_iff]
  simp

/-- The paths fixed by the Skorokhod reflection are exactly the nonnegative ones. -/
theorem skorokhodReflection_eq_self_iff : x.skorokhodReflection = x ↔ ∀ t, 0 ≤ x t := by
  refine ⟨fun h t ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact x.skorokhodReflection_nonneg t
  · ext t
    rw [skorokhodReflection_apply, (x.skorokhodRegulator_eq_zero_iff).2 fun s _ ↦ h s, add_zero]

/-- The Skorokhod reflection of a path is its own Skorokhod reflection. -/
@[simp]
theorem skorokhodReflection_skorokhodReflection :
    x.skorokhodReflection.skorokhodReflection = x.skorokhodReflection :=
  (skorokhodReflection_eq_self_iff _).2 x.skorokhodReflection_nonneg

/-- The regulator does not increase over an interval on which the reflected path is bounded away
from `0`. -/
private theorem skorokhodRegulator_le_of_forall_le {ε : ℝ} (hε : 0 < ε)
    (h : ∀ u ∈ Ioc s t, ε ≤ x.skorokhodReflection u) :
    x.skorokhodRegulator t ≤ x.skorokhodRegulator s := by
  have key : x.skorokhodRegulator t ≤
      max (x.skorokhodRegulator s) (x.skorokhodRegulator t - ε) := by
    refine (x.skorokhodRegulator_le_iff).2
      ⟨(x.skorokhodRegulator_nonneg s).trans (le_max_left _ _), fun u hu ↦ neg_le.1 ?_⟩
    rcases le_or_gt u s with hus | hsu
    · exact (neg_le_skorokhodRegulator hus).trans (le_max_left _ _)
    · have h1 := h u ⟨hsu, hu⟩
      rw [skorokhodReflection_apply] at h1
      exact le_max_of_le_right (by linarith [x.monotone_skorokhodRegulator hu])
  exact (le_max_iff.1 key).resolve_right (by linarith)

/-- The regulator has no jump at a time at which the reflected path is positive. -/
private theorem skorokhodRegulator_le_leftLim (h : 0 < x.skorokhodReflection t) :
    x.skorokhodRegulator t ≤ leftLim x.skorokhodRegulator t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [leftLim_eq_of_eq_bot _ (by simp)]
  have h0 : 0 ≤ leftLim x.skorokhodRegulator t := (x.skorokhodRegulator_nonneg 0).trans
    (x.monotone_skorokhodRegulator.le_leftLim (pos_iff_ne_zero.2 ht))
  have hmax := x.skorokhodRegulator_eq_max_leftLim t
  rw [skorokhodReflection_apply] at h
  -- If the regulator jumped at `t`, its value there would be `-x t`.
  rcases le_max_iff.1 hmax.le with h1 | h1
  · exact h1
  · rcases le_sup_iff.1 (negPart_def (x t) ▸ h1) with h2 | h2 <;> linarith

/-- **Existence in the Skorokhod reflection problem.** For a path that starts at a nonnegative
point, the reflected path and the regulator solve the problem. -/
theorem isSkorokhodReflection (h0 : 0 ≤ x 0) :
    IsSkorokhodReflection x x.skorokhodReflection x.skorokhodRegulator where
  eq_add := x.skorokhodReflection_apply
  nonneg := x.skorokhodReflection_nonneg
  monotone := x.monotone_skorokhodRegulator
  apply_zero := (x.skorokhodRegulator_eq_zero_iff).2 fun s hs ↦ nonpos_iff_eq_zero.1 hs ▸ h0
  measure_setOf_pos_eq_zero := by
    set f := StieltjesFunction.ofMonotone x.monotone_skorokhodRegulator
      x.skorokhodRegulator.isCadlag.isRightContinuous
    have hf : ⇑f = x.skorokhodRegulator := StieltjesFunction.coe_ofMonotone _ _
    have hsing {t : ℝ≥0} (ht : 0 < x.skorokhodReflection t) : f.measure {t} = 0 := by
      rw [StieltjesFunction.measure_singleton, hf, ENNReal.ofReal_eq_zero, sub_nonpos]
      exact x.skorokhodRegulator_le_leftLim ht
    -- The discontinuity times of the reflected path are countable, so they carry no mass.
    -- Around a continuity time the reflected path is bounded away from `0`.
    rw [← inter_union_compl {t | 0 < x.skorokhodReflection t}
      {t | ContinuousAt x.skorokhodReflection t}, measure_union_null_iff]
    constructor
    · refine measure_null_of_locally_null _ fun t ht ↦ ?_
      obtain ⟨a, b, -, hab, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
        (ht.2.eventually (lt_mem_nhds (half_lt_self ht.1)))
      refine ⟨Icc a b, mem_nhdsWithin_of_mem_nhds hab, ?_⟩
      have hle : a ≤ b := nonempty_Icc.1 ⟨t, mem_of_mem_nhds hab⟩
      rw [← Icc_union_Ioc_eq_Icc le_rfl hle, Icc_self, measure_union_null_iff]
      refine ⟨hsing ((half_pos ht.1).trans (hsub (left_mem_Icc.2 hle))), ?_⟩
      rw [StieltjesFunction.measure_Ioc, hf, ENNReal.ofReal_eq_zero, sub_nonpos]
      exact x.skorokhodRegulator_le_of_forall_le (half_pos ht.1) fun u hu ↦
        (hsub (Ioc_subset_Icc_self hu)).le
    · refine (measure_null_iff_singleton ?_).2 fun t ht ↦ hsing ht.1
      exact x.skorokhodReflection.countable_setOf_not_continuousAt.mono inter_subset_right

/-- **The Skorokhod reflection problem** is solvable exactly for the paths that start at a
nonnegative point, and then its only solution is given by the explicit regulator. -/
theorem isSkorokhodReflection_iff {z l : Cadlag ℝ} :
    IsSkorokhodReflection x z l ↔
      0 ≤ x 0 ∧ z = x.skorokhodReflection ∧ l = x.skorokhodRegulator := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, hz, hl⟩ ↦ hz ▸ hl ▸ x.isSkorokhodReflection h0⟩
  have h0 : 0 ≤ x 0 := by
    simpa [h.apply_zero] using (h.eq_add 0 ▸ h.nonneg 0 : 0 ≤ x 0 + l 0)
  have hl := h.regulator_unique (x.isSkorokhodReflection h0)
  refine ⟨h0, ?_, hl⟩
  ext t
  rw [h.eq_add, hl, skorokhodReflection_apply]

variable {x y}

/-- The regulator is a contraction for the uniform distance of the paths up to time `t`. -/
theorem dist_skorokhodRegulator_le {C : ℝ} (h : ∀ s ≤ t, dist (x s) (y s) ≤ C) :
    dist (x.skorokhodRegulator t) (y.skorokhodRegulator t) ≤ C := by
  refine dist_runningSup_le fun s hs ↦ ?_
  rw [map_apply x continuous_negPart, map_apply y continuous_negPart]
  exact (lipschitzWith_negPart.dist_le_mul _ _).trans (by simpa using h s hs)

/-- The Skorokhod reflection map is Lipschitz with constant `2` for the uniform distance of the
paths up to time `t`. -/
theorem dist_skorokhodReflection_le {C : ℝ} (h : ∀ s ≤ t, dist (x s) (y s) ≤ C) :
    dist (x.skorokhodReflection t) (y.skorokhodReflection t) ≤ 2 * C := by
  rw [skorokhodReflection_apply, skorokhodReflection_apply, two_mul]
  exact (dist_add_add_le _ _ _ _).trans
    (add_le_add (h t le_rfl) (dist_skorokhodRegulator_le h))

/-- The regulator is continuous wherever the path is. -/
theorem continuousAt_skorokhodRegulator (hx : ContinuousAt x t) :
    ContinuousAt x.skorokhodRegulator t := by
  refine continuousAt_runningSup ?_
  rw [coe_map x continuous_negPart]
  exact continuous_negPart.continuousAt.comp hx

/-- The reflected path is continuous wherever the path is. -/
theorem continuousAt_skorokhodReflection (hx : ContinuousAt x t) :
    ContinuousAt x.skorokhodReflection t :=
  hx.add (continuousAt_skorokhodRegulator hx)

/-- The regulator commutes with a change of time. -/
@[simp]
theorem skorokhodRegulator_timeChange (x : Cadlag ℝ) (c : ℝ≥0 ≃o ℝ≥0) :
    (x.timeChange c).skorokhodRegulator = x.skorokhodRegulator.timeChange c := by
  rw [skorokhodRegulator, skorokhodRegulator, ← runningSup_timeChange]
  congr 1
  ext t
  rw [map_apply _ continuous_negPart, timeChange_apply, timeChange_apply,
    map_apply _ continuous_negPart]

/-- The Skorokhod reflection commutes with a change of time. -/
@[simp]
theorem skorokhodReflection_timeChange (x : Cadlag ℝ) (c : ℝ≥0 ≃o ℝ≥0) :
    (x.timeChange c).skorokhodReflection = x.skorokhodReflection.timeChange c := by
  ext t
  rw [skorokhodReflection_apply, skorokhodRegulator_timeChange]
  simp only [timeChange_apply, skorokhodReflection_apply]

end TauCeti.Cadlag

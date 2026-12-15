/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.RunningSup
public import TauCeti.Probability.Process.SkorokhodSpace.Evaluation

import TauCeti.Probability.Process.SkorokhodSpace.LogConvergence
import TauCeti.Topology.Order.Cadlag

/-!
# Running suprema and largest jumps

The running-supremum operator on real càdlàg paths is continuous for the J1 topology. At a path
continuous at a fixed time, both evaluation of its running supremum and its largest jump up to
that time are continuous functionals. The largest jump is attained, and its dependence on the
horizon is continuous at the same times.

## Main declarations

* `TauCeti.Cadlag.maxJump`: the largest jump of a path on an initial segment.
* `TauCeti.Cadlag.exists_jumpSize_eq_maxJump`: the largest jump is attained.
* `TauCeti.Cadlag.continuous_runningSup`: J1-continuity of the running supremum.
* `TauCeti.Cadlag.continuousAt_runningSup_apply`: continuity of the running supremum at a fixed
  time.
* `TauCeti.Cadlag.continuousAt_maxJump`: continuity of the largest jump at a fixed time.

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Example 12.1,
  p. 125, for the largest jump on `[0, 1]`.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} [PseudoMetricSpace E]

/-- The largest jump of `x` on `[0, T]`, including the jump at `T` (Billingsley, Example 12.1,
p. 125, on `[0, 1]`). -/
noncomputable def maxJump (x : Cadlag E) (T : ℝ≥0) : ℝ :=
  ⨆ t : Set.Iic T, x.jumpSize t

/-- Only finitely many jumps on `[0, T]` exceed a fixed positive threshold. -/
private theorem finite_large_jump_subtype (x : Cadlag E) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {t : Set.Iic T | ε < x.jumpSize t}.Finite := by
  refine Set.Finite.of_injOn (t := {t : ℝ≥0 | t ≤ T ∧ ε < x.jumpSize t}) ?_
    (Set.injOn_of_injective Subtype.coe_injective) (x.finite_setOf_jumpSize_gt T hε).1
  exact fun (t : Set.Iic T) ht ↦ ⟨t.property, ht⟩


/-- The jump sizes on a bounded initial segment are bounded above. -/
private theorem bddAbove_jumpSize (x : Cadlag E) (T : ℝ≥0) :
    BddAbove (Set.range fun t : Set.Iic T ↦ x.jumpSize t) := by
  obtain ⟨b, hb⟩ := (finite_large_jump_subtype x T zero_lt_one).image
    (fun t : Set.Iic T ↦ x.jumpSize t) |>.bddAbove
  refine ⟨max b 1, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : 1 < x.jumpSize t
  · exact (hb ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  · exact (not_lt.1 ht).trans (le_max_right _ _)

/-- The largest jump is bounded by `a` exactly when every jump up to the horizon is. -/
theorem maxJump_le_iff {x : Cadlag E} {T : ℝ≥0} {a : ℝ} :
    x.maxJump T ≤ a ↔ ∀ t ≤ T, x.jumpSize t ≤ a := by
  rw [maxJump, ciSup_le_iff (bddAbove_jumpSize x T)]
  exact ⟨fun h t ht ↦ h ⟨t, ht⟩, fun h ⟨t, ht⟩ ↦ h t ht⟩

/-- Every jump up to the horizon is bounded by the largest jump. -/
theorem le_maxJump {x : Cadlag E} {T t : ℝ≥0} (ht : t ≤ T) : x.jumpSize t ≤ x.maxJump T :=
  le_ciSup (bddAbove_jumpSize x T) ⟨t, ht⟩

/-- The largest jump is nonnegative. -/
theorem maxJump_nonneg (x : Cadlag E) (T : ℝ≥0) : 0 ≤ x.maxJump T := by
  simpa only [jumpSize_zero] using le_maxJump (x := x) (T := T) (t := 0) zero_le

/-- There are no jumps at horizon zero. -/
@[simp] theorem maxJump_zero (x : Cadlag E) : x.maxJump 0 = 0 := by
  apply le_antisymm _ (maxJump_nonneg x 0)
  rw [maxJump_le_iff]
  intro t ht
  rw [nonpos_iff_eq_zero.1 ht, jumpSize_zero]

/-- The largest jump is nondecreasing in the horizon. -/
theorem monotone_maxJump (x : Cadlag E) : Monotone x.maxJump := by
  intro S T hST
  rw [maxJump_le_iff]
  exact fun t ht ↦ le_maxJump (ht.trans hST)

/-- A nonnegative bounded family with finitely many values above each positive threshold attains
its conditionally complete supremum. -/
private theorem exists_eq_ciSup_of_finite_large {ι : Type*} [Nonempty ι] (f : ι → ℝ)
    (hfin : ∀ ε : ℝ, 0 < ε → {i | ε < f i}.Finite) (hnonneg : ∀ i, 0 ≤ f i) :
    ∃ i, f i = ⨆ i, f i := by
  have hbdd : BddAbove (Set.range f) := by
    obtain ⟨b, hb⟩ := (hfin 1 zero_lt_one).image f |>.bddAbove
    refine ⟨max b 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : 1 < f i
    · exact (hb ⟨i, hi, rfl⟩).trans (le_max_left _ _)
    · exact (not_lt.1 hi).trans (le_max_right _ _)
  by_cases hM : (⨆ i, f i) = 0
  · refine ⟨Classical.arbitrary ι, ?_⟩
    rw [hM]
    exact le_antisymm ((le_ciSup hbdd _).trans_eq hM) (hnonneg _)
  have hMpos : 0 < ⨆ i, f i := ((hnonneg (Classical.arbitrary ι)).trans
    (le_ciSup hbdd _)).lt_of_ne' hM
  have hhalf : (⨆ i, f i) / 2 < ⨆ i, f i := by linarith
  let S : Set ℝ := f '' {i | (⨆ i, f i) / 2 < f i}
  have hfin : S.Finite := (hfin _ (half_pos hMpos)).image f
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := (lt_ciSup_iff hbdd).1 hhalf
    exact ⟨f i, i, hi, rfl⟩
  have hle : sSup S ≤ ⨆ i, f i := csSup_le hne (by
    rintro _ ⟨i, _hi, rfl⟩
    exact le_ciSup hbdd i)
  have hge : (⨆ i, f i) ≤ sSup S := by
    by_contra! hlt
    have hbound : ∀ i, f i ≤ max (sSup S) ((⨆ i, f i) / 2) := by
      intro i
      by_cases _hi : (⨆ i, f i) / 2 < f i
      · exact (le_csSup hfin.bddAbove ⟨i, _hi, rfl⟩).trans (le_max_left _ _)
      · exact (not_lt.1 _hi).trans (le_max_right _ _)
    exact (not_le.2 (max_lt hlt hhalf)) (ciSup_le hbound)
  obtain ⟨i, _hi, hieq⟩ := hne.csSup_mem hfin
  exact ⟨i, hieq.trans (le_antisymm hle hge)⟩

/-- The largest jump up to a finite horizon is attained. -/
theorem exists_jumpSize_eq_maxJump (x : Cadlag E) (T : ℝ≥0) :
    ∃ t ≤ T, x.jumpSize t = x.maxJump T := by
  obtain ⟨t, ht⟩ := exists_eq_ciSup_of_finite_large
    (fun t : Set.Iic T ↦ x.jumpSize t)
    (fun _ hε ↦ finite_large_jump_subtype x T hε) (fun t ↦ x.jumpSize_nonneg t)
  exact ⟨t, t.property, ht⟩

/-- The distances between two càdlàg paths on an initial segment are bounded above. -/
private theorem bddAbove_dist (x y : Cadlag E) (T : ℝ≥0) :
    BddAbove (Set.range fun t : Set.Iic T ↦ dist (x t) (y t)) := by
  have hx := isBounded_image_of_isCadlag_of_isCompact x.isCadlag
    (Set.Icc_bot (a := T) ▸ isCompact_Icc)
  have hy := isBounded_image_of_isCadlag_of_isCompact y.isCadlag
    (Set.Icc_bot (a := T) ▸ isCompact_Icc)
  refine ⟨Metric.diam (x '' Iic T ∪ y '' Iic T), ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Metric.dist_le_diam_of_mem (hx.union hy)
    (Or.inl ⟨t, t.property, rfl⟩) (Or.inr ⟨t, t.property, rfl⟩)

/-- A uniform bound on path distances on `[0, t]` bounds the distance between running suprema. -/
private theorem dist_runningSup_le_of_forall {x y : Cadlag ℝ} {t : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ t, dist (x s) (y s) ≤ C) :
    dist (x.runningSup t) (y.runningSup t) ≤ C := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · have hle : x.runningSup t ≤ y.runningSup t + C := by
      rw [runningSup_le_iff]
      intro s hs
      have hd := h s hs
      rw [Real.dist_eq, abs_sub_le_iff] at hd
      calc x s ≤ y s + C := by linarith [hd.1]
        _ ≤ y.runningSup t + C := add_le_add_left (y.le_runningSup hs) C
    linarith
  · have hle : y.runningSup t ≤ x.runningSup t + C := by
      rw [runningSup_le_iff]
      intro s hs
      have hd := h s hs
      rw [Real.dist_eq, abs_sub_le_iff] at hd
      calc y s ≤ x s + C := by linarith [hd.2]
        _ ≤ x.runningSup t + C := add_le_add_left (x.le_runningSup hs) C
    linarith

/-- The distance between running suprema is at most the uniform path distance on the same
horizon. -/
theorem dist_runningSup_le (x y : Cadlag ℝ) (t : ℝ≥0) :
    dist (x.runningSup t) (y.runningSup t) ≤ ⨆ s : Set.Iic t, dist (x s) (y s) :=
  dist_runningSup_le_of_forall fun s hs ↦ le_ciSup (bddAbove_dist x y t) ⟨s, hs⟩

/-- The extended distance between running suprema is bounded by the uniform extended path
distance on the same initial segment. -/
private theorem edist_runningSup_le (x y : Cadlag ℝ) (t : ℝ≥0) :
    edist (x.runningSup t) (y.runningSup t) ≤ ⨆ s, ⨆ (_ : s ≤ t), edist (x s) (y s) := by
  by_cases htop : (⨆ s, ⨆ (_ : s ≤ t), edist (x s) (y s)) = ∞
  · rw [htop]
    exact le_top
  rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal htop]
  apply dist_runningSup_le_of_forall
  intro s hs
  apply (ENNReal.ofReal_le_iff_le_toReal htop).1
  simpa only [edist_dist] using
    (le_iSup₂_of_le s hs le_rfl : edist (x s) (y s) ≤ ⨆ s, ⨆ (_ : s ≤ t), edist (x s) (y s))

/-- The càdlàg path obtained by precomposing `x` with a time order isomorphism `c`. -/
private noncomputable def timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) : Cadlag E :=
  ⟨fun t ↦ x (c t), x.isCadlag.comp_strictMono c.strictMono c.continuous⟩

@[simp] private theorem timeChange_apply (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    timeChange x c t = x (c t) := rfl

/-- The left limits of a path and its time change correspond up to inseparability. -/
private theorem inseparable_leftLim_timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0)
    (t : ℝ≥0) : Inseparable (leftLim (timeChange x c) t) (leftLim x (c t)) := by
  rcases eq_or_neBot (𝓝[<] t) with ht | ht
  · have ht0 : t = 0 := by
      rcases nhdsLT_eq_bot_iff.1 ht with hbot | ⟨b, hb⟩
      · exact isBot_iff_eq_bot.1 hbot
      · exact (not_covBy_of_denselyOrdered hb).elim
    subst t
    have hc0 : c 0 = 0 := by simpa [bot_eq_zero'] using c.map_bot
    rw [leftLim_eq_of_isBot isBot_zero, timeChange_apply, hc0,
      leftLim_eq_of_isBot isBot_zero]
  · exact tendsto_nhds_unique_inseparable
      ((timeChange x c).isCadlag.tendsto_nhdsLT_leftLim t)
      ((x.isCadlag.tendsto_nhdsLT_leftLim (c t)).comp
        (c.continuous.continuousWithinAt.tendsto_nhdsWithin c.strictMono.mapsTo_Iio))


/-- Time change transports the jump at `t` to the jump at `c t`. -/
private theorem jumpSize_timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    (timeChange x c).jumpSize t = x.jumpSize (c t) := by
  rw [jumpSize_eq_dist, jumpSize_eq_dist, timeChange_apply]
  exact ((inseparable_leftLim_timeChange x c t).map
    (continuous_id.dist continuous_const)).eq

/-- Running suprema commute with evaluation after a time order isomorphism. -/
private theorem runningSup_timeChange_apply (x : Cadlag ℝ) (c : ℝ≥0 ≃o ℝ≥0) (t : ℝ≥0) :
    (timeChange x c).runningSup t = x.runningSup (c t) := by
  apply le_antisymm
  · rw [runningSup_le_iff]
    exact fun s hs ↦ x.le_runningSup (c.monotone hs)
  · rw [runningSup_le_iff]
    intro s hs
    calc x s = timeChange x c (c.symm s) := by simp
      _ ≤ (timeChange x c).runningSup t := (timeChange x c).le_runningSup (by
        simpa only [c.symm_apply_apply] using c.symm.monotone hs)

/-- The largest jump of a time-changed path up to `c⁻¹ T` is the largest jump up to `T`. -/
private theorem maxJump_timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) :
    (timeChange x c).maxJump (c.symm T) = x.maxJump T := by
  apply le_antisymm
  · rw [maxJump_le_iff]
    intro s hs
    rw [jumpSize_timeChange]
    exact le_maxJump ((c.monotone hs).trans_eq (c.apply_symm_apply T))
  · rw [maxJump_le_iff]
    intro s hs
    calc
      x.jumpSize s = (timeChange x c).jumpSize (c.symm s) := by
        rw [jumpSize_timeChange, c.apply_symm_apply]
      _ ≤ (timeChange x c).maxJump (c.symm T) := le_maxJump (c.symm.monotone hs)

/-- The running-supremum operator is continuous for the J1 topology. -/
theorem continuous_runningSup : Continuous (runningSup : Cadlag ℝ → Cadlag ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt]
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1
    (tendsto_id : Tendsto (id : Cadlag ℝ → Cadlag ℝ) (𝓝 x) (𝓝 x))
  apply tendsto_iff_exists_logSlope.2
  refine ⟨clocks, hlog, fun T ↦ ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hstate T)
    (Eventually.of_forall fun _ ↦ bot_le)
  apply Eventually.of_forall
  intro y
  apply iSup₂_le
  intro t ht
  rw [← runningSup_timeChange_apply]
  exact (edist_runningSup_le (timeChange y (clocks y)) x t).trans
    (iSup₂_le fun s (hs : s ≤ t) ↦ le_iSup₂_of_le s (hs.trans ht) le_rfl)

/-- The running supremum of a path is continuous at every continuity time of the path. -/
theorem continuousAt_runningSup {x : Cadlag ℝ} {t : ℝ≥0} (hx : ContinuousAt x t) :
    ContinuousAt x.runningSup t := by
  apply (x.runningSup.jumpSize_eq_zero_iff t).1
  rw [jumpSize_eq_dist]
  have hx0 : dist (leftLim x t) (x t) = 0 := by
    simpa only [jumpSize_eq_dist] using (x.jumpSize_eq_zero_iff t).2 hx
  have hle : x t ≤ leftLim x.runningSup t := by
    rw [← dist_eq_zero.1 hx0]
    exact x.leftLim_le_leftLim_runningSup t
  have hmax := x.runningSup_eq_max_leftLim t
  rw [max_eq_left hle] at hmax
  rw [← hmax, dist_self]

/-- Evaluation of the running supremum at `t` is J1-continuous at every path continuous at
`t`. -/
theorem continuousAt_runningSup_apply {x : Cadlag ℝ} {t : ℝ≥0} (hx : ContinuousAt x t) :
    ContinuousAt (fun y : Cadlag ℝ ↦ y.runningSup t) x := by
  have heval : ContinuousAt (fun z : Cadlag ℝ ↦ z t) x.runningSup :=
    continuousAt_eval_iff.2 (continuousAt_runningSup hx)
  simpa only [Function.comp_def] using heval.comp continuous_runningSup.continuousAt

/-- A uniform path-distance bound also bounds the distance between corresponding left limits. -/
private theorem dist_leftLim_le_of_forall {x y : Cadlag E} {T : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ T, dist (x s) (y s) ≤ C) {t : ℝ≥0} (ht : t ≤ T) :
    dist (leftLim x t) (leftLim y t) ≤ C := by
  rcases eq_or_neBot (𝓝[<] t) with hbot | hbot
  · rw [leftLim_eq_of_eq_bot _ hbot, leftLim_eq_of_eq_bot _ hbot]
    exact h t ht
  · apply le_of_tendsto_of_tendsto
      ((x.isCadlag.tendsto_nhdsLT_leftLim t).dist (y.isCadlag.tendsto_nhdsLT_leftLim t))
      tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact h s (hs.le.trans ht)

/-- A uniform path-distance bound controls the distance between largest jumps, with factor two. -/
private theorem dist_maxJump_le_of_forall {x y : Cadlag E} {T : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ T, dist (x s) (y s) ≤ C) :
    dist (x.maxJump T) (y.maxJump T) ≤ 2 * C := by
  have hleft : ∀ t ≤ T, dist (leftLim x t) (leftLim y t) ≤ C :=
    fun _ ht ↦ dist_leftLim_le_of_forall h ht
  have hjump : ∀ t ≤ T, dist (x.jumpSize t) (y.jumpSize t) ≤ 2 * C := by
    intro t ht
    have h4 := dist_triangle4 (leftLim x t) (leftLim y t) (y t) (x t)
    have h4' := dist_triangle4 (leftLim y t) (leftLim x t) (x t) (y t)
    have hx := h t ht
    have hl := hleft t ht
    have hl' : dist (leftLim y t) (leftLim x t) ≤ C := by rwa [dist_comm]
    have hy : dist (y t) (x t) ≤ C := by rwa [dist_comm]
    rw [jumpSize_eq_dist, jumpSize_eq_dist, Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · have hle : x.maxJump T ≤ y.maxJump T + 2 * C := by
      rw [maxJump_le_iff]
      intro t ht
      have hd := hjump t ht
      rw [Real.dist_eq, abs_sub_le_iff] at hd
      calc x.jumpSize t ≤ y.jumpSize t + 2 * C := by linarith [hd.1]
        _ ≤ y.maxJump T + 2 * C := add_le_add (le_maxJump ht) le_rfl
    linarith
  · have hle : y.maxJump T ≤ x.maxJump T + 2 * C := by
      rw [maxJump_le_iff]
      intro t ht
      have hd := hjump t ht
      rw [Real.dist_eq, abs_sub_le_iff] at hd
      calc y.jumpSize t ≤ x.jumpSize t + 2 * C := by linarith [hd.2]
        _ ≤ x.maxJump T + 2 * C := add_le_add (le_maxJump ht) le_rfl
    linarith

/-- The distance between largest jumps is at most twice the uniform path distance on the same
horizon. -/
theorem dist_maxJump_le (x y : Cadlag E) (T : ℝ≥0) :
    dist (x.maxJump T) (y.maxJump T) ≤ 2 * ⨆ s : Set.Iic T, dist (x s) (y s) :=
  dist_maxJump_le_of_forall fun s hs ↦ le_ciSup (bddAbove_dist x y T) ⟨s, hs⟩

/-- Jump sizes tend to zero along strict right neighborhoods of any fixed time. -/
private theorem tendsto_jumpSize_nhdsGT (x : Cadlag E) (t : ℝ≥0) :
    Tendsto x.jumpSize (𝓝[>] t) (𝓝 0) := by
  have hleft := x.isCadlag.tendsto_nhdsGT_leftLim t
  have hright : Tendsto x (𝓝[>] t) (𝓝 (x t)) :=
    (x.isCadlag.isRightContinuous t).tendsto
  rw [show x.jumpSize = (fun s ↦ dist (leftLim x s) (x s)) from
    funext (x.jumpSize_eq_dist)]
  simpa only [dist_self] using hleft.dist hright

/-- The largest-jump function is right-continuous in its horizon. -/
private theorem continuousWithinAt_maxJump_Ioi (x : Cadlag E) (t : ℝ≥0) :
    ContinuousWithinAt x.maxJump (Ioi t) t := by
  rw [ContinuousWithinAt]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ha.trans_le (x.monotone_maxJump hs.le)
  · intro a ha
    have hsmall : ∀ᶠ s in 𝓝[>] t, x.jumpSize s < a - x.maxJump t :=
      (tendsto_jumpSize_nhdsGT x t).eventually (Iio_mem_nhds (sub_pos.2 ha))
    obtain ⟨b, hbt, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
    filter_upwards [Ioo_mem_nhdsGT hbt] with s hs
    obtain ⟨u, hus, hu⟩ := x.exists_jumpSize_eq_maxJump s
    by_cases hut : u ≤ t
    · exact (hu ▸ le_maxJump hut).trans_lt ha
    · have hua := hb ⟨lt_of_not_ge hut, hus.trans_lt hs.2⟩
      calc x.maxJump s = x.jumpSize u := hu.symm
        _ < a - x.maxJump t := hua
        _ ≤ a := sub_le_self _ (x.maxJump_nonneg t)

/-- At a continuity time of the path, the largest-jump function is left-continuous in its
horizon. -/
private theorem continuousWithinAt_maxJump_Iio {x : Cadlag E} {t : ℝ≥0}
    (hx : ContinuousAt x t) : ContinuousWithinAt x.maxJump (Iio t) t := by
  rw [ContinuousWithinAt]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨u, hut, hu⟩ := x.exists_jumpSize_eq_maxJump t
    by_cases hut' : u = t
    · have ha0 : a < 0 := by
        calc a < x.maxJump t := ha
          _ = x.jumpSize t := (hut' ▸ hu).symm
          _ = 0 := (x.jumpSize_eq_zero_iff t).2 hx
      exact Eventually.of_forall fun s ↦ ha0.trans_le (x.maxJump_nonneg s)
    · have hutlt : u < t := lt_of_le_of_ne hut hut'
      filter_upwards [Ioo_mem_nhdsLT hutlt] with s hs
      calc a < x.maxJump t := ha
        _ = x.jumpSize u := hu.symm
        _ ≤ x.maxJump s := le_maxJump hs.1.le
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (x.monotone_maxJump hs.le).trans_lt ha

/-- At a continuity time of the path, the largest-jump function is continuous in its horizon. -/
private theorem continuousAt_maxJump_horizon {x : Cadlag E} {t : ℝ≥0}
    (hx : ContinuousAt x t) : ContinuousAt x.maxJump t :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_maxJump_Iio hx, continuousWithinAt_maxJump_Ioi x t⟩

/-- The largest jump up to `t` is J1-continuous at every path continuous at `t`. -/
theorem continuousAt_maxJump {x : Cadlag E} {t : ℝ≥0} (hx : ContinuousAt x t) :
    ContinuousAt (fun y : Cadlag E ↦ y.maxJump t) x := by
  obtain ⟨clocks, hlog, hstate⟩ := tendsto_iff_exists_logSlope.1
    (tendsto_id : Tendsto (id : Cadlag E → Cadlag E) (𝓝 x) (𝓝 x))
  have hclock : Tendsto (fun y : Cadlag E ↦ (clocks y).symm t) (𝓝 x) (𝓝 t) := by
    rw [tendsto_iff_forall_eventually_mem]
    intro U hU
    obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem t hU
    filter_upwards [hlog.eventually_lt_const hc] with y hy
    exact hcU (clocks y).symm (by simpa only [OrderIso.logSlope_symm] using hy)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.2 (by positivity)
  have hhorizon : Tendsto (fun y : Cadlag E ↦ x.maxJump ((clocks y).symm t))
      (𝓝 x) (𝓝 (x.maxJump t)) :=
    (continuousAt_maxJump_horizon hx).tendsto.comp hclock
  have hhor : ∀ᶠ y in 𝓝 x, dist (x.maxJump ((clocks y).symm t)) (x.maxJump t) < ε / 2 :=
    hhorizon.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hclockBound : ∀ᶠ y in 𝓝 x, (clocks y).symm t ∈ Iic (t + 1) :=
    hclock.eventually (Iic_mem_nhds (lt_add_one t))
  filter_upwards [hhor, hclockBound, (hstate (t + 1)).eventually_lt_const hε4]
    with y hy hyT hyS
  have hpoint : ∀ s ≤ (clocks y).symm t,
      dist (timeChange y (clocks y) s) (x s) ≤ ε / 4 := by
    intro s hs
    have hsT : s ≤ t + 1 := hs.trans (Set.mem_Iic.1 hyT)
    have hd := (le_iSup₂_of_le s hsT le_rfl).trans_lt hyS
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hd
    exact hd.le
  have hfirst := dist_maxJump_le_of_forall hpoint
  rw [maxJump_timeChange] at hfirst
  calc dist (y.maxJump t) (x.maxJump t)
      ≤ dist (y.maxJump t) (x.maxJump ((clocks y).symm t)) +
        dist (x.maxJump ((clocks y).symm t)) (x.maxJump t) := dist_triangle _ _ _
    _ < 2 * (ε / 4) + ε / 2 := add_lt_add_of_le_of_lt hfirst hy
    _ = ε := by ring

end TauCeti.Cadlag

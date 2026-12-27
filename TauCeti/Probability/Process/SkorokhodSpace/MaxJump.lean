/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.TimeChange
public import TauCeti.Topology.Order.Cadlag.Modulus

import TauCeti.Data.Real.Supremum
import TauCeti.Data.Set.Finite

/-!
# The largest jump of a càdlàg path

For a càdlàg path `x`, `TauCeti.Cadlag.maxJump x T` is the largest jump size on `[0, T]`. This
module characterizes that supremum, proves that it is attained, and shows that it is nonnegative,
zero exactly when `x` is continuous at every time up to the horizon
(`TauCeti.Cadlag.maxJump_eq_zero_iff`), nondecreasing and right-continuous in the horizon. It is
continuous in its horizon at every continuity time of `x`.

A time order isomorphism transports the largest jump (`TauCeti.Cadlag.maxJump_timeChange`), and
a uniform path-distance bound on `[0, T]` controls the distance between largest jumps, with a
factor two (`TauCeti.Cadlag.dist_maxJump_le`). The largest jump is the functional through which J1
limits control jumps; it is J1-continuous at paths continuous at the horizon
(`TauCeti.Cadlag.continuousAt_maxJump_apply`, in `Extrema`).

The largest jump on `[0, T]` and the càdlàg modulus `w'(x, δ, T)` (`TauCeti.cadlagModulus`) together
bound the diameter of the set of values of the path before `T`
(`TauCeti.Cadlag.ediam_image_Iio_le_of_cadlagModulus_lt`).

## References

* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Example 12.1,
  p. 125, for the largest jump on `[0, 1]`, its invariance under time changes and its bound by
  twice the uniform distance.
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*} [PseudoMetricSpace E]

/-- The largest jump of `x` on `[0, T]`, including the jump at `T`. -/
noncomputable def maxJump (x : Cadlag E) (T : ℝ≥0) : ℝ :=
  ⨆ t : Set.Iic T, x.jumpSize t

/-- The largest jump is the indexed supremum of the jump sizes up to the horizon. -/
theorem maxJump_def (x : Cadlag E) (T : ℝ≥0) :
    x.maxJump T = ⨆ t : Set.Iic T, x.jumpSize t := (rfl)

/-- Time change transports the largest jump at `T` to the largest jump at `c T`. -/
@[simp] theorem maxJump_timeChange (x : Cadlag E) (c : ℝ≥0 ≃o ℝ≥0) (T : ℝ≥0) :
    (x.timeChange c).maxJump T = x.maxJump (c T) := by
  have hfun : (x.timeChange c).jumpSize = x.jumpSize ∘ c :=
    funext (jumpSize_timeChange x c)
  calc
    (x.timeChange c).maxJump T = sSup ((x.timeChange c).jumpSize '' Iic T) := by
      rw [maxJump_def, sSup_image']
    _ = sSup ((x.jumpSize ∘ c) '' Iic T) := by rw [← hfun]
    _ = sSup (x.jumpSize '' (c '' Iic T)) := by rw [Set.image_comp]
    _ = sSup (x.jumpSize '' Iic (c T)) := by rw [c.image_Iic]
    _ = x.maxJump (c T) := by rw [maxJump_def, sSup_image']

/-- The jump sizes on a bounded initial segment are bounded above. -/
private theorem bddAbove_jumpSize (x : Cadlag E) (T : ℝ≥0) :
    BddAbove (x.jumpSize '' Iic T) := by
  exact Set.Finite.bddAbove_image_of_setOf_gt
    (p := fun t : ℝ≥0 ↦ t ≤ T) (f := x.jumpSize) (C := 1)
    (x.finite_setOf_jumpSize_gt T zero_lt_one).1

/-- The largest jump is bounded by `a` exactly when every jump up to the horizon is. -/
theorem maxJump_le_iff {x : Cadlag E} {T : ℝ≥0} {a : ℝ} :
    x.maxJump T ≤ a ↔ ∀ t ≤ T, x.jumpSize t ≤ a := by
  rw [maxJump_def]
  simpa only [Set.mem_Iic] using
    ciSup_set_le_iff (a := a) Set.nonempty_Iic (bddAbove_jumpSize x T)

/-- The largest jump exceeds `a` exactly when some jump up to the horizon does. -/
theorem lt_maxJump_iff {x : Cadlag E} {T : ℝ≥0} {a : ℝ} :
    a < x.maxJump T ↔ ∃ t ≤ T, a < x.jumpSize t := by
  rw [← not_le, maxJump_le_iff, not_forall]
  simp only [not_imp, not_le]

/-- Every jump up to the horizon is bounded by the largest jump. -/
theorem le_maxJump (x : Cadlag E) {T t : ℝ≥0} (ht : t ≤ T) : x.jumpSize t ≤ x.maxJump T :=
  maxJump_le_iff.1 le_rfl t ht

/-- The largest jump is nonnegative. -/
@[simp] theorem maxJump_nonneg (x : Cadlag E) (T : ℝ≥0) : 0 ≤ x.maxJump T := by
  simpa only [jumpSize_zero] using le_maxJump x (T := T) (t := 0) zero_le

/-- The largest jump up to `T` is zero exactly when the path is continuous at every time up to
`T`. -/
@[simp] theorem maxJump_eq_zero_iff {x : Cadlag E} {T : ℝ≥0} :
    x.maxJump T = 0 ↔ ∀ t ≤ T, ContinuousAt x t := by
  simp only [← jumpSize_eq_zero_iff, ← (x.maxJump_nonneg T).ge_iff_eq', maxJump_le_iff,
    ← (x.jumpSize_nonneg _).ge_iff_eq']

/-- There are no jumps at horizon zero. -/
@[simp] theorem maxJump_zero (x : Cadlag E) : x.maxJump 0 = 0 := by
  apply le_antisymm _ (maxJump_nonneg x 0)
  rw [maxJump_le_iff]
  intro t ht
  rw [nonpos_iff_eq_zero.1 ht, jumpSize_zero]

/-- The largest jump of a constant path is zero. -/
@[simp] theorem maxJump_const (e : E) (T : ℝ≥0) : (const e).maxJump T = 0 := by
  apply le_antisymm _ (maxJump_nonneg (const e) T)
  exact maxJump_le_iff.2 fun _ _ ↦ (jumpSize_const e _).le

/-- The largest jump is nondecreasing in the horizon. -/
theorem monotone_maxJump (x : Cadlag E) : Monotone x.maxJump := by
  intro S T hST
  rw [maxJump_le_iff]
  exact fun t ht ↦ le_maxJump x (ht.trans hST)

/-- The largest jump up to a finite horizon is attained. -/
theorem exists_jumpSize_eq_maxJump (x : Cadlag E) (T : ℝ≥0) :
    ∃ t ≤ T, x.jumpSize t = x.maxJump T := by
  by_cases hM : x.maxJump T = 0
  · exact ⟨0, bot_le, by rw [jumpSize_zero, hM]⟩
  have hMpos : 0 < x.maxJump T := (x.maxJump_nonneg T).lt_of_ne' hM
  obtain ⟨t, htT, ht⟩ := lt_maxJump_iff.1 (div_two_lt_of_pos hMpos)
  obtain ⟨_r, _M, _hr, _hrM, hgreatest, _hfinite, _hgap⟩ :=
    Set.exists_isGreatest_image_and_gap_of_finite_superlevel (Iic T) x.jumpSize
      (x.finite_setOf_jumpSize_gt T (half_pos hMpos)).1 ⟨t, htT, ht⟩
  obtain ⟨u, huT, hu⟩ := hgreatest.csSup_mem
  refine ⟨u, huT, ?_⟩
  simpa only [maxJump_def, ← sSup_image'] using hu

/-- A uniform path-distance bound controls the distance between largest jumps, with the factor
two from Billingsley's Example 12.1. -/
theorem dist_maxJump_le {x y : Cadlag E} {T : ℝ≥0} {C : ℝ}
    (h : ∀ s ≤ T, dist (x s) (y s) ≤ C) :
    dist (x.maxJump T) (y.maxJump T) ≤ 2 * C := by
  have hdist (t : ℝ≥0) (ht : t ≤ T) :
      dist (x.jumpSize t) (y.jumpSize t) ≤ 2 * C := by
    rw [jumpSize_eq_dist, jumpSize_eq_dist]
    exact (dist_dist_dist_le _ _ _ _).trans
      ((add_le_add (dist_leftLim_le h ht) (h t ht)).trans_eq (two_mul C).symm)
  rw [maxJump_def, maxJump_def, ← sSup_image', ← sSup_image', Real.dist_eq]
  apply Real.abs_sSup_image_sub_sSup_image_le_of_abs_le
    (mul_nonneg zero_le_two (dist_nonneg.trans (h 0 bot_le)))
  intro u hu
  simpa only [Real.dist_eq] using hdist u hu

/-- The largest-jump function is right-continuous in its horizon. -/
theorem isRightContinuous_maxJump (x : Cadlag E) : IsRightContinuous x.maxJump := by
  intro t
  rw [ContinuousWithinAt]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ha.trans_le (x.monotone_maxJump hs.le)
  · intro a ha
    have hsmall : ∀ᶠ s in 𝓝[>] t, x.jumpSize s < a - x.maxJump t :=
      (x.tendsto_jumpSize_nhdsGT t).eventually (Iio_mem_nhds (sub_pos.2 ha))
    obtain ⟨b, hbt, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsmall
    filter_upwards [Ioo_mem_nhdsGT hbt] with s hs
    obtain ⟨u, hus, hu⟩ := x.exists_jumpSize_eq_maxJump s
    by_cases hut : u ≤ t
    · exact (hu ▸ le_maxJump x hut).trans_lt ha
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
        _ ≤ x.maxJump s := le_maxJump x hs.1.le
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (x.monotone_maxJump hs.le).trans_lt ha

/-- At a continuity time of the path, the largest-jump function is continuous in its horizon. -/
theorem continuousAt_maxJump {x : Cadlag E} {t : ℝ≥0}
    (hx : ContinuousAt x t) : ContinuousAt x.maxJump t :=
  continuousAt_iff_continuous_left'_right'.2
    ⟨continuousWithinAt_maxJump_Iio hx, x.isRightContinuous_maxJump t⟩

/-- **The modulus and the largest jump bound the oscillation of a path.** If `w'(x, δ, T) < c`,
then the values of `x` before `T` form a set of diameter at most `(T / δ + 1) * (c + J)`, where `J`
is the largest jump of `x` on `[0, T]`. For `T > 0` and `δ = 0` the bound is `∞`. -/
theorem ediam_image_Iio_le_of_cadlagModulus_lt {x : Cadlag E} {δ T : ℝ≥0} {c : ℝ≥0∞}
    (h : cadlagModulus x δ T < c) :
    Metric.ediam (x '' Iio T) ≤ (T / δ + 1) * (c + ENNReal.ofReal (x.maxJump T)) := by
  refine TauCeti.ediam_image_Iio_le_of_cadlagModulus_lt h fun s hs ↦
    ⟨_, x.isCadlag.tendsto_nhdsLT_leftLim s, ?_⟩
  rw [edist_dist, ← jumpSize_eq_dist]
  exact ENNReal.ofReal_le_ofReal (x.le_maxJump hs.le)

end TauCeti.Cadlag

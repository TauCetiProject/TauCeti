/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.J1EDist

import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Quantitative bounds for the Ethier–Kurtz J1 distance

This module collects fixed-clock estimates for the stopped distance and for discrepancies of paths
aligned by a time change. The first estimate accounts separately for the two endpoint errors of
the reference path and for the aligned-state error. The second converts a strict bound on the
exponentially weighted stopped-distance integral into a uniform bound on a bounded time horizon.
The third estimate chooses a J1 radius with prescribed clock log-slope and aligned-state error. The
last one bounds the J1 distance of two paths that are uniformly close before a horizon.

## Main declarations

* `TauCeti.Cadlag.stoppedEDist_le_of_uIcc_edist_le`: bounds a stopped distance by two endpoint
  errors and an aligned-state error.
* `TauCeti.Cadlag.iSup_edist_le_of_lintegral_stoppedEDist_lt`: bounds the aligned-state discrepancy
  on a bounded horizon using the exact exponential tail mass.
* `TauCeti.Cadlag.exists_pos_forall_j1EDist_lt_exists_logSlope_lt_iSup_edist_le`: supplies a J1
  radius yielding a clock with small log-slope and small aligned-state error through a horizon.
* `TauCeti.Cadlag.j1EDist_le_add_exp_of_forall_lt_edist_le`: paths within `c` of each other before
  time `T` are within `c + exp (-T)` for `j1EDist`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Cadlag

variable {E : Type*}

/-- Bound a stopped distance by two endpoint errors on `uIcc u (clock.symm u)` and the aligned-state
error up to `clock.symm u`. -/
theorem stoppedEDist_le_of_uIcc_edist_le [PseudoEMetricSpace E]
    {x y : Cadlag E} {clock : ℝ≥0 ≃o ℝ≥0} {u : ℝ≥0} {c d : ℝ≥0∞}
    (hy : ∀ r ∈ uIcc u (clock.symm u), edist (y r) (y u) ≤ c)
    (hx : ∀ s ≤ clock.symm u, edist (x (clock s)) (y s) ≤ d) :
    stoppedEDist y x clock u ≤ min 1 (c + c + d) := by
  rw [stoppedEDist_le_iff]
  intro t
  let v := clock.symm u
  let a := min t u
  let b := min t v
  have hclock : min (clock t) u = clock b := by
    simpa only [b, v, clock.apply_symm_apply] using
      (clock.monotone.map_min (a := t) (b := clock.symm u)).symm
  rw [hclock]
  by_cases hab : a = b
  · refine min_le_min_left 1 ?_
    have htu : min t u = b := by simpa only [a] using hab
    rw [htu, edist_comm]
    exact (hx b (min_le_right _ _)).trans le_add_self
  have hmin : min u v ≤ t := by
    by_contra! ht
    apply hab
    simp [a, b, min_eq_left (lt_min_iff.1 ht).1.le, min_eq_left (lt_min_iff.1 ht).2.le]
  have ha : a ∈ uIcc u v := by
    rw [Set.uIcc, Set.mem_Icc]
    exact ⟨le_min hmin (min_le_left _ _),
      (min_le_right _ _).trans (le_max_left _ _)⟩
  have hb : b ∈ uIcc u v := by
    rw [Set.uIcc, Set.mem_Icc]
    exact ⟨le_min hmin (min_le_right _ _),
      (min_le_right _ _).trans (le_max_right _ _)⟩
  refine min_le_min_left 1 ((edist_triangle _ (y u) _).trans ?_)
  calc
    edist (y a) (y u) + edist (y u) (x (clock b)) ≤
        c + edist (y u) (x (clock b)) := add_le_add (hy a ha) le_rfl
    _ ≤ c + (edist (y u) (y b) + d) := add_le_add le_rfl
      ((edist_triangle (y u) (y b) (x (clock b))).trans
        (add_le_add le_rfl ((edist_comm _ _).trans_le (hx b (min_le_right _ _)))))
    _ ≤ c + (c + d) := add_le_add le_rfl (add_le_add
      ((edist_comm _ _).trans_le (hy b hb)) le_rfl)
    _ = c + c + d := (add_assoc _ _ _).symm

/-- If the exponentially weighted stopped-distance integral is strictly below the tail mass from
`A` times `min 1 ε`, then the aligned-state discrepancy is at most `ε` through any horizon `T ≤ A`
whose image under the clock is also at most `A`. -/
theorem iSup_edist_le_of_lintegral_stoppedEDist_lt [PseudoEMetricSpace E]
    {x y : Cadlag E} {clock : ℝ≥0 ≃o ℝ≥0} {T A : ℝ≥0} {ε : ℝ≥0∞}
    (hTA : T ≤ A) (hclock : clock T ≤ A)
    (hint : ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
      stoppedEDist y x clock u.toNNReal < ENNReal.ofReal (Real.exp (-(A : ℝ))) * min 1 ε) :
    (⨆ t ∈ Iic T, edist (x (clock t)) (y t)) ≤ ε := by
  let w : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(A : ℝ)))
  have hw0 : w ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hwtop : w ≠ ∞ := ENNReal.ofReal_ne_top
  have htail : (∫⁻ u in Ioi (A : ℝ), ENNReal.ofReal (Real.exp (-u))) = w := by
    simpa [w] using TauCeti.lintegral_Ioi_ofReal_exp_mul (a := -1) (by norm_num) (A : ℝ)
  refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
  have ht : t ≤ T := mem_Iic.1 ht
  let e := min 1 (edist (y t) (x (clock t)))
  have hpoint (u : ℝ) (hu : u ∈ Ioi (A : ℝ)) :
      ENNReal.ofReal (Real.exp (-u)) * e ≤
        ENNReal.ofReal (Real.exp (-u)) * stoppedEDist y x clock u.toNNReal := by
    have hu0 : 0 ≤ u := A.coe_nonneg.trans hu.le
    have hTA' : (T : ℝ) ≤ (A : ℝ) := by exact_mod_cast hTA
    have hclockA : (clock t : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast (clock.monotone ht).trans hclock
    have hTu : T ≤ u.toNNReal :=
      (Real.le_toNNReal_iff_coe_le hu0).2 (hTA'.trans hu.le)
    have hclocku : clock t ≤ u.toNNReal :=
      (Real.le_toNNReal_iff_coe_le hu0).2 (hclockA.trans hu.le)
    have he : e ≤ stoppedEDist y x clock u.toNNReal := by
      simpa only [e, min_eq_left (ht.trans hTu), min_eq_left hclocku] using
        min_one_edist_le_stoppedEDist y x clock u.toNNReal t
    exact mul_le_mul' le_rfl he
  have hlower : w * e ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
      stoppedEDist y x clock u.toNNReal := by
    calc
      w * e = (∫⁻ u in Ioi (A : ℝ), ENNReal.ofReal (Real.exp (-u))) * e := by rw [htail]
      _ = ∫⁻ u in Ioi (A : ℝ), ENNReal.ofReal (Real.exp (-u)) * e :=
        (lintegral_mul_const _ (by fun_prop)).symm
      _ ≤ ∫⁻ u in Ioi (A : ℝ), ENNReal.ofReal (Real.exp (-u)) *
          stoppedEDist y x clock u.toNNReal := setLIntegral_mono' measurableSet_Ioi hpoint
      _ ≤ _ := lintegral_mono_set fun _ hu ↦ mem_Ioi.2 (A.coe_nonneg.trans_lt hu)
  have he : e < min 1 ε :=
    (ENNReal.mul_right_strictMono hw0 hwtop).lt_iff_lt.1 (hlower.trans_lt hint)
  rcases min_lt_iff.1 he with hone | he
  · exact (not_lt_of_ge (min_le_left 1 ε) hone).elim
  · rw [edist_comm]
    exact he.le.trans (min_le_right 1 ε)

/-- For every horizon `T` and positive error `ε`, there is a positive J1 radius `δ` such that,
whenever `j1EDist x y < δ`, some clock has log-slope below `ε` and aligns `x` with `y` to within
`ε` throughout `Iic T`. -/
theorem exists_pos_forall_j1EDist_lt_exists_logSlope_lt_iSup_edist_le [PseudoEMetricSpace E]
    (T : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ δ > (0 : ℝ≥0∞), ∀ x y : Cadlag E,
      j1EDist x y < δ → ∃ l : ℝ≥0 ≃o ℝ≥0, l.logSlope < ε ∧
        (⨆ t ∈ Iic T, edist (x (l t)) (y t)) ≤ ε := by
  obtain ⟨c, hc, hcU⟩ := OrderIso.exists_forall_logSlope_lt_apply_mem T
    (Iio_mem_nhds (lt_add_one T))
  let w := ENNReal.ofReal (Real.exp (-((T : ℝ) + 1))) * min 1 ε
  have hw : 0 < w := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    (lt_min one_pos hε).ne'
  refine ⟨min ε (min c w), lt_min hε (lt_min hc hw), fun x y hxy ↦ ?_⟩
  have hyx : j1EDist y x < min ε (min c w) := by rwa [j1EDist_comm]
  obtain ⟨l, hlog, hint⟩ := j1EDist_lt_iff.1 hyx
  refine ⟨l, hlog.trans_le (min_le_left ε (min c w)), ?_⟩
  apply iSup_edist_le_of_lintegral_stoppedEDist_lt (A := T + 1) (by simp)
    (hcU l (hlog.trans_le ((min_le_right ε (min c w)).trans (min_le_left c w)))).le
  simpa only [w, NNReal.coe_add, NNReal.coe_one] using
    hint.trans_le ((min_le_right ε (min c w)).trans (min_le_right c w))

/-- If two paths are within `c` of each other before the horizon `T`, their J1 distance is at most
`c + exp (-T)`. -/
theorem j1EDist_le_add_exp_of_forall_lt_edist_le [PseudoEMetricSpace E]
    {x y : Cadlag E} {T : ℝ≥0} {c : ℝ≥0∞} (h : ∀ t < T, edist (x t) (y t) ≤ c) :
    j1EDist x y ≤ c + ENNReal.ofReal (Real.exp (-T)) := by
  refine (j1EDist_le_max_of_forall_stoppedEDist_le (l := OrderIso.refl ℝ≥0) (T := T) (c := c)
    (measurableSet_singleton (T : ℝ)) fun u hu huT hne ↦ ?_).trans (by simp)
  have huT' : u.toNNReal < T := by
    rw [Real.toNNReal_lt_iff_lt_coe hu.le]
    exact lt_of_le_of_ne huT hne
  exact stoppedEDist_le_iff.2 fun t ↦
    (min_le_right _ _).trans (h _ ((min_le_right _ _).trans_lt huT'))

end TauCeti.Cadlag

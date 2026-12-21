/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Convergence
public import TauCeti.Probability.Process.SkorokhodSpace.Measurable

import TauCeti.Topology.Instances.NNReal.OrderIso
import TauCeti.Topology.Order.Cadlag

/-!
# Shift, stopping and concatenation of càdlàg paths

For a time `s` and half-line càdlàg paths `x` and `y`, this module defines the shifted path
`TauCeti.Cadlag.shift s x = x (s + ·)`, the stopped path `TauCeti.Cadlag.stop s x = x (min · s)`
and the concatenation `TauCeti.Cadlag.concat s x y`, which follows `x` before `s` and then `y`
restarted at `s`. The three formulas are càdlàg for all inputs, so no junk value is needed. Every
path is the concatenation of its stopped path and its shift (`TauCeti.Cadlag.concat_stop_shift`).

The three maps are Borel measurable for a second-countable state space, since each evaluation of
an image is an evaluation of an input. They are continuous for the J1 topology at every path that
is continuous at `s` (`TauCeti.Cadlag.continuousAt_shift`, `TauCeti.Cadlag.continuousAt_stop`,
`TauCeti.Cadlag.continuousAt_concat`). They rest on the fact that J1 convergence towards a path
continuous at `s` can be realized by time changes fixing `s`
(`TauCeti.Cadlag.exists_orderIso_apply_eq_of_continuousAt`). Continuity at `s` is needed:
`x n = 1_{[1 + 1/n, ∞)}` converges to `x = 1_{[1, ∞)}`, but `shift 1 (x n) = 1_{[1/n, ∞)}` does
not converge to `shift 1 x`, the constant path at `1`, since the values at `0` do not.

## Main declarations

* `TauCeti.Cadlag.shift`, `TauCeti.Cadlag.stop`, `TauCeti.Cadlag.concat`: the three maps.
* `TauCeti.Cadlag.concat_stop_shift`: `concat s (stop s x) (shift s x) = x`.
* `TauCeti.Cadlag.measurable_shift`, `TauCeti.Cadlag.measurable_stop`,
  `TauCeti.Cadlag.measurable_concat`: Borel measurability.
* `TauCeti.Cadlag.exists_orderIso_apply_eq_of_continuousAt`: time changes realizing J1
  convergence can be chosen to fix a continuity time of the limit.
* `TauCeti.Cadlag.continuousAt_shift`, `TauCeti.Cadlag.continuousAt_stop`,
  `TauCeti.Cadlag.continuousAt_concat`: J1 continuity at paths continuous at the cut time.

## References

* P. Billingsley, *Convergence of Probability Measures*, second edition, Wiley, 1999, §16,
  Lemma 1, p. 167.
* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley,
  1986, Chapter 3, Proposition 5.3, pp. 119–120.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace TauCeti.Cadlag

variable {E : Type*}

section Defs

variable [TopologicalSpace E]

/-- Concatenation at `s` of two càdlàg functions on the half-line is càdlàg. -/
private theorem isCadlag_concat {f g : ℝ≥0 → E} (hf : IsCadlag f) (hg : IsCadlag g) (s : ℝ≥0) :
    IsCadlag fun t ↦ if t < s then f t else g (t - s) where
  isRightContinuous t := by
    by_cases hts : t < s
    · refine (hf.isRightContinuous t).congr_of_eventuallyEq ?_ (by simp [hts])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hts)] with w hw
      simp [mem_Iio.1 hw]
    · have hst : s ≤ t := not_lt.1 hts
      have hmaps : MapsTo (· - s) (Ioi t) (Ioi (t - s)) := fun w hw ↦
        tsub_lt_tsub_right_of_le hst hw
      have hc : Continuous fun w : ℝ≥0 ↦ w - s := continuous_id.sub continuous_const
      have h := ContinuousWithinAt.comp (g := g) (f := fun w : ℝ≥0 ↦ w - s)
        (hg.isRightContinuous (t - s)) hc.continuousWithinAt hmaps
      refine h.congr (fun w hw ↦ ?_) (by simp [hts])
      simp [not_lt.2 (hst.trans (le_of_lt hw))]
  tendsto_nhdsLT t := by
    by_cases hts : t ≤ s
    · obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [(mem_Iio.1 hw).trans_le hts]
    · have hst : s < t := not_le.1 hts
      obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT (t - s)
      have hmaps : MapsTo (· - s) (Iio t) (Iio (t - s)) := fun w hw ↦ by
        rcases le_total w s with hws | hsw
        · simpa [tsub_eq_zero_of_le hws] using tsub_pos_of_lt hst
        · exact tsub_lt_tsub_right_of_le hsw hw
      have hc : Continuous fun w : ℝ≥0 ↦ w - s := continuous_id.sub continuous_const
      refine ⟨l, (hl.comp (hc.continuousWithinAt.tendsto_nhdsWithin hmaps)).congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hst] with w hw
      simp [not_lt.2 hw.1.le]

/-- The path shifted by `s`: `shift s x = x (s + ·)`. -/
def shift (s : ℝ≥0) (x : Cadlag E) : Cadlag E :=
  ⟨fun t ↦ x (s + t), x.isCadlag.comp_strictMono (fun _ _ h ↦ by gcongr)
    (continuous_const.add continuous_id)⟩

/-- The path stopped at `s`: `stop s x = x (min · s)`. -/
def stop (s : ℝ≥0) (x : Cadlag E) : Cadlag E :=
  ⟨fun t ↦ x (min t s), x.isCadlag.comp_min_const s⟩

/-- The concatenation at `s` of `x` and `y`: it follows `x` before `s` and `y` restarted at `s`,
`concat s x y t = y (t - s)` for `s ≤ t`. -/
noncomputable def concat (s : ℝ≥0) (x y : Cadlag E) : Cadlag E :=
  ⟨fun t ↦ if t < s then x t else y (t - s), isCadlag_concat x.isCadlag y.isCadlag s⟩

variable {s t : ℝ≥0} {x y : Cadlag E}

/-- The shifted path at `t` is the path at `s + t`. -/
@[simp] theorem shift_apply (s : ℝ≥0) (x : Cadlag E) (t : ℝ≥0) : shift s x t = x (s + t) := (rfl)

/-- The stopped path at `t` is the path at `min t s`. -/
@[simp] theorem stop_apply (s : ℝ≥0) (x : Cadlag E) (t : ℝ≥0) : stop s x t = x (min t s) := (rfl)

/-- The concatenation at `t` reads the first path before `s` and the second one restarted at `s`
afterwards. -/
theorem concat_apply (s : ℝ≥0) (x y : Cadlag E) (t : ℝ≥0) :
    concat s x y t = if t < s then x t else y (t - s) := (rfl)

/-- Before the cut time, the concatenation follows the first path. -/
@[simp] theorem concat_apply_of_lt (h : t < s) : concat s x y t = x t := by
  rw [concat_apply, ite_eq_left h]

/-- From the cut time on, the concatenation follows the second path restarted at the cut time. -/
@[simp] theorem concat_apply_of_le (h : s ≤ t) : concat s x y t = y (t - s) := by
  rw [concat_apply, ite_eq_right (not_lt.2 h)]

/-- Every path is the concatenation at `s` of its stopped path and its shift. -/
@[simp] theorem concat_stop_shift (s : ℝ≥0) (x : Cadlag E) :
    concat s (stop s x) (shift s x) = x := by
  ext t
  rcases lt_or_ge t s with h | h
  · simp [h, h.le]
  · simp [h, add_tsub_cancel_of_le h]

/-- Shifting a concatenation at its cut time recovers the second path. -/
@[simp] theorem shift_concat (s : ℝ≥0) (x y : Cadlag E) : shift s (concat s x y) = y := by
  ext t
  simp

/-- Shifting by `0` does nothing. -/
@[simp] theorem shift_zero (x : Cadlag E) : shift 0 x = x := by
  ext t
  simp

/-- Successive shifts add up. -/
theorem shift_shift (s s' : ℝ≥0) (x : Cadlag E) : shift s (shift s' x) = shift (s' + s) x := by
  ext t
  simp [add_assoc]

/-- Stopping twice is stopping at the earlier time. -/
theorem stop_stop (s s' : ℝ≥0) (x : Cadlag E) : stop s (stop s' x) = stop (min s s') x := by
  ext t
  simp [min_assoc]

/-- Stopping is idempotent. -/
@[simp] theorem stop_stop_self (s : ℝ≥0) (x : Cadlag E) : stop s (stop s x) = stop s x := by
  rw [stop_stop, min_self]

/-- Concatenation at time `0` is the second path. -/
@[simp] theorem concat_zero (x y : Cadlag E) : concat 0 x y = y := by
  ext t
  simp

/-- Continuing a path by the constant path at its value at `s` stops it at `s`. -/
theorem concat_const_eq_stop (s : ℝ≥0) (x : Cadlag E) : concat s x (const (x s)) = stop s x := by
  ext t
  rcases lt_or_ge t s with h | h
  · simp [h, h.le]
  · simp [h]

end Defs

section Measurable

variable [PseudoEMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- The shift is Borel measurable on half-line càdlàg paths. -/
theorem measurable_shift (s : ℝ≥0) : Measurable (shift (E := E) s) :=
  measurable_iff_eval.2 fun t ↦ measurable_eval (s + t)

/-- Stopping is Borel measurable on half-line càdlàg paths. -/
theorem measurable_stop (s : ℝ≥0) : Measurable (stop (E := E) s) :=
  measurable_iff_eval.2 fun t ↦ measurable_eval (min t s)

/-- Concatenation is Borel measurable on pairs of half-line càdlàg paths. -/
theorem measurable_concat (s : ℝ≥0) :
    Measurable fun p : Cadlag E × Cadlag E ↦ concat s p.1 p.2 := by
  refine measurable_iff_eval.2 fun t ↦ ?_
  rcases lt_or_ge t s with h | h
  · simp only [concat_apply_of_lt h]
    exact (measurable_eval t).comp measurable_fst
  · simp only [concat_apply_of_le h]
    exact (measurable_eval (t - s)).comp measurable_snd

end Measurable

section Continuity

variable [PseudoEMetricSpace E] {ι : Type*} {l : Filter ι} {s : ℝ≥0}

/-- For positive `u` and `v` there is a time change sending `u` to `v` that moves only times
within `2 * dist v u` of `u`, and keeps them there. -/
private theorem exists_orderIso_apply_eq_window {u v : ℝ≥0} (hu : 0 < u) (hv : 0 < v) :
    ∃ φ : ℝ≥0 ≃o ℝ≥0, φ u = v ∧ ∀ t, φ t = t ∨
      (dist t u ≤ 2 * dist v u ∧ dist (φ t) u ≤ 2 * dist v u) := by
  rcases eq_or_ne u v with rfl | huv
  · exact ⟨OrderIso.refl _, rfl, fun t ↦ Or.inl rfl⟩
  set D : ℝ≥0 := nnDist v u
  have hDv : (D : ℝ) = dist v u := rfl
  have hD : (0 : ℝ) < D := dist_pos.2 huv.symm
  have hD' : 0 < 2 * D := mul_pos two_pos (by exact_mod_cast hD)
  have habs : |(v : ℝ) - u| = D := by rw [hDv, NNReal.dist_eq]
  obtain ⟨hvu₁, hvu₂⟩ := abs_sub_le_iff.1 habs.le
  have hmem {w : ℝ≥0} (h₁ : u - 2 * D ≤ w) (h₂ : w ≤ u + 2 * D) : dist w u ≤ 2 * dist v u := by
    have h₁ : (u : ℝ) ≤ w + 2 * D := by exact_mod_cast tsub_le_iff_right.1 h₁
    have h₂ : (w : ℝ) ≤ u + 2 * D := by exact_mod_cast h₂
    rw [NNReal.dist_eq, abs_sub_le_iff, ← hDv]
    constructor <;> linarith
  have hau : u - 2 * D < u := tsub_lt_self hu hD'
  have hav : u - 2 * D < v := by
    rcases le_total u (2 * D) with h | h
    · rwa [tsub_eq_zero_of_le h]
    · rw [← NNReal.coe_lt_coe, NNReal.coe_sub h]
      push_cast
      linarith
  have hub : u < u + 2 * D := lt_add_of_pos_right u hD'
  have hvb : v < u + 2 * D := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  obtain ⟨φ, hφu, hφ⟩ := NNReal.exists_orderIso_apply_eq_of_lt hau hav hub hvb
  refine ⟨φ, hφu, fun t ↦ ?_⟩
  by_cases ht : t ≤ u - 2 * D ∨ u + 2 * D ≤ t
  · exact Or.inl (hφ t ht)
  push Not at ht
  have ha := hφ _ (Or.inl le_rfl)
  have hb := hφ _ (Or.inr le_rfl)
  refine Or.inr ⟨hmem ht.1.le ht.2.le, hmem ?_ ?_⟩
  · simpa [ha] using φ.monotone ht.1.le
  · simpa [hb] using φ.monotone ht.2.le

/-- If `x i ∘ m i → y` uniformly on bounded horizons, `y` is continuous at `s`, and `φ i` moves
only times within `2 D i` of `s`, keeping them there, with `D i → 0`, then also
`x i ∘ m i ∘ φ i → y` uniformly on bounded horizons. -/
private theorem tendsto_iSup_edist_comp_of_window {x : ι → Cadlag E} {y : Cadlag E}
    {m φ : ι → ℝ≥0 ≃o ℝ≥0} {D : ι → ℝ}
    (hxm : ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (m i t)) (y t)) l (𝓝 0))
    (hy : ContinuousAt y s) (hD : Tendsto D l (𝓝 0))
    (hφ : ∀ i t, φ i t = t ∨ (dist t s ≤ 2 * D i ∧ dist (φ i t) s ≤ 2 * D i)) (T : ℝ≥0) :
    Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (m i (φ i t))) (y t)) l (𝓝 0) := by
  -- Compare first with `y ∘ φ i`, then use continuity of `y` at `s`.
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hyδ⟩ := Metric.eventually_nhds_iff.1
    (hy.eventually (Metric.eball_mem_nhds (y s) (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne')))
  filter_upwards [(hxm (T + s + 2)).eventually_le_const (ENNReal.half_pos hε.ne'),
    hD.eventually_lt_const (lt_min one_pos (half_pos hδ))] with i hxi hDi
  have hD1 : D i < 1 := hDi.trans_le (min_le_left _ _)
  have hDδ : 2 * D i < δ := by linarith [hDi.trans_le (min_le_right _ _)]
  refine iSup₂_le fun t ht ↦ ?_
  have hφT : φ i t ≤ T + s + 2 := by
    rcases hφ i t with h | ⟨-, hφt⟩
    · rw [h]
      exact (mem_Iic.1 ht).trans (by simp [add_assoc])
    · have hle : (φ i t : ℝ) ≤ s + 2 := by
        have := (le_abs_self _).trans ((NNReal.dist_eq (φ i t) s).symm.le.trans hφt)
        linarith
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith [T.coe_nonneg]
  have hyφ : edist (y (φ i t)) (y t) ≤ ε / 2 := by
    rcases hφ i t with h | ⟨ht', hφt⟩
    · simp [h]
    have h₁ : edist (y (φ i t)) (y s) < ε / 2 / 2 := hyδ (hφt.trans_lt hDδ)
    have h₂ : edist (y t) (y s) < ε / 2 / 2 := hyδ (ht'.trans_lt hDδ)
    calc edist (y (φ i t)) (y t) ≤ edist (y (φ i t)) (y s) + edist (y t) (y s) :=
          edist_triangle_right _ _ _
      _ ≤ ε / 2 / 2 + ε / 2 / 2 := add_le_add h₁.le h₂.le
      _ = ε / 2 := ENNReal.add_halves _
  calc edist (x i (m i (φ i t))) (y t)
      ≤ edist (x i (m i (φ i t))) (y (φ i t)) + edist (y (φ i t)) (y t) :=
        edist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ((le_iSup₂ (f := fun u (_ : u ∈ Iic (T + s + 2)) ↦
        edist (x i (m i u)) (y u)) (φ i t) hφT).trans hxi) hyφ
    _ = ε := ENNReal.add_halves ε

/-- **Time changes fixing a continuity time.** If `x i → y` in the J1 topology and `y` is
continuous at `s`, the time changes realizing the convergence can be chosen to fix `s`. -/
theorem exists_orderIso_apply_eq_of_continuousAt {x : ι → Cadlag E} {y : Cadlag E}
    (hx : Tendsto x l (𝓝 y)) (hy : ContinuousAt y s) :
    ∃ r : ι → ℝ≥0 ≃o ℝ≥0, (∀ i, r i s = s) ∧
      Tendsto (fun i ↦ ⨆ t, edist (r i t) t) l (𝓝 0) ∧
      ∀ T : ℝ≥0, Tendsto (fun i ↦ ⨆ t ∈ Iic T, edist (x i (r i t)) (y t)) l (𝓝 0) := by
  obtain ⟨m, hm, hxm⟩ := tendsto_iff_exists_orderIso.1 hx
  rcases eq_zero_or_pos s with rfl | hs
  · exact ⟨m, fun i ↦ by simpa only [bot_eq_zero'] using (m i).map_bot, hm, hxm⟩
  -- The clock `m i` sends `σ i` to `s`. Precompose it with a time change `φ i` sending `s` to
  -- `σ i` and moving only times within `2 D i` of `s`, where `D i = dist (σ i) s → 0`.
  set σ := fun i ↦ (m i).symm s
  have hσ0 (i : ι) : 0 < σ i := by
    have h0 : (m i).symm 0 = 0 := by simpa only [bot_eq_zero'] using (m i).symm.map_bot
    simpa [σ, h0] using (m i).symm.strictMono hs
  choose φ hφs hφ using fun i ↦ exists_orderIso_apply_eq_window hs (hσ0 i)
  set D := fun i ↦ dist (σ i) s
  have hD : Tendsto D l (𝓝 0) := by
    refine tendsto_iff_dist_tendsto_zero.1 (tendsto_iff_edist_tendsto_0.2 ?_)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun _ ↦ zero_le)
      fun i ↦ ?_
    rw [edist_comm]
    simpa [σ] using le_iSup (fun t ↦ edist (m i t) t) (σ i)
  have hφd (i : ι) (t : ℝ≥0) : edist (φ i t) t ≤ ENNReal.ofReal (4 * D i) := by
    rcases hφ i t with h | ⟨ht, hφt⟩
    · simp [h]
    · rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ((dist_triangle_right _ _ s).trans ?_)
      simp only [D]
      linarith
  refine ⟨fun i ↦ (φ i).trans (m i), fun i ↦ by simp [hφs, σ], ?_, fun T ↦ ?_⟩
  · have hlim : Tendsto (fun i ↦ (⨆ t, edist (m i t) t) + ENNReal.ofReal (4 * D i)) l (𝓝 0) := by
      simpa using hm.add (ENNReal.tendsto_ofReal (hD.const_mul 4))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
      fun i ↦ iSup_le fun t ↦ ?_
    refine (edist_triangle _ (φ i t) _).trans (add_le_add ?_ (hφd i t))
    exact le_iSup (fun t ↦ edist (m i t) t) (φ i t)
  simpa using tendsto_iSup_edist_comp_of_window hxm hy hD hφ T

/-- Stopping at `s` is J1 continuous at every path continuous at `s`. -/
theorem continuousAt_stop {x : Cadlag E} (hx : ContinuousAt x s) : ContinuousAt (stop s) x := by
  obtain ⟨r, hrs, hr, hxr⟩ := exists_orderIso_apply_eq_of_continuousAt
    (tendsto_id (x := 𝓝 x)) hx
  refine tendsto_iff_exists_orderIso.2 ⟨r, hr, fun T ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hxr T) (fun _ ↦ zero_le)
    fun z ↦ iSup₂_le fun t ht ↦ ?_
  have hmin : min (r z t) s = r z (min t s) := by
    rw [(r z).monotone.map_min, hrs]
  rw [stop_apply, stop_apply, hmin]
  exact le_iSup₂ (f := fun u (_ : u ∈ Iic T) ↦ edist (id z (r z u)) (x u)) (min t s)
    ((min_le_left t s).trans ht)

/-- Shifting by `s` is J1 continuous at every path continuous at `s`. -/
theorem continuousAt_shift {x : Cadlag E} (hx : ContinuousAt x s) :
    ContinuousAt (shift s) x := by
  obtain ⟨r, hrs, hr, hxr⟩ := exists_orderIso_apply_eq_of_continuousAt
    (tendsto_id (x := 𝓝 x)) hx
  -- The clock of the shifted paths is `t ↦ r z (s + t) - s`.
  choose c hc using fun z ↦ (r z).exists_shift (hrs z)
  refine tendsto_of_tendsto_orderIso (r := c) (fun t ↦ ?_) fun T ↦ ?_
  · simpa [hc] using (OrderIso.tendsto_apply_of_tendsto_iSup_edist hr (s + t)).sub_const s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hxr (s + T))
    (fun _ ↦ zero_le) fun z ↦ iSup₂_le fun t ht ↦ ?_
  have hs : s ≤ r z (s + t) := (hrs z).symm.le.trans ((r z).monotone le_self_add)
  rw [shift_apply, shift_apply, hc, add_tsub_cancel_of_le hs]
  exact le_iSup₂ (f := fun u (_ : u ∈ Iic (s + T)) ↦ edist (id z (r z u)) (x u)) (s + t)
    (mem_Iic.2 (by gcongr; exact mem_Iic.1 ht))

/-- Concatenation at `s` is J1 continuous at every pair whose first path is continuous at `s`. -/
theorem continuousAt_concat {x y : Cadlag E} (hx : ContinuousAt x s) :
    ContinuousAt (fun p : Cadlag E × Cadlag E ↦ concat s p.1 p.2) (x, y) := by
  obtain ⟨r, hrs, hr, hxr⟩ := exists_orderIso_apply_eq_of_continuousAt
    (continuousAt_fst (p := (x, y))) hx
  obtain ⟨q, hq, hyq⟩ := tendsto_iff_exists_orderIso.1 (continuousAt_snd (p := (x, y)))
  -- Concatenate the two clocks at `s`.
  choose c hc₁ hc₂ using fun p : Cadlag E × Cadlag E ↦ (r p).exists_concat (q p) (hrs p)
  refine tendsto_of_tendsto_orderIso (r := c) (fun t ↦ ?_) fun T ↦ ?_
  · rcases le_total t s with ht | ht
    · simpa [hc₁ _ t ht] using OrderIso.tendsto_apply_of_tendsto_iSup_edist hr t
    · have := (OrderIso.tendsto_apply_of_tendsto_iSup_edist hq (t - s)).const_add s
      simpa [hc₂ _ t ht, add_tsub_cancel_of_le ht] using this
  have hsum := (hxr T).add (hyq T)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun p ↦ iSup₂_le fun t ht ↦ ?_
  rcases lt_or_ge t s with hts | hst
  · have hrt : r p t < s := hrs p ▸ (r p).strictMono hts
    rw [hc₁ p t hts.le, concat_apply_of_lt hrt, concat_apply_of_lt hts]
    exact (le_iSup₂ (f := fun u (_ : u ∈ Iic T) ↦ edist (p.1 (r p u)) (x u)) t ht).trans
      le_self_add
  · rw [hc₂ p t hst, concat_apply_of_le le_self_add, concat_apply_of_le hst, add_tsub_cancel_left]
    exact (le_iSup₂ (f := fun u (_ : u ∈ Iic T) ↦ edist (p.2 (q p u)) (y u)) (t - s)
      (mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 ht)))).trans le_add_self

end Continuity

end TauCeti.Cadlag

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.PathInf

/-!
# The occupation approximation of the height process

For a real càdlàg path `x`, a time `t` and `ε`, the *occupation approximation*
`TauCeti.heightApprox ε x t = ε⁻¹ Leb {s ∈ [0, t] | x s < inf_{[s,t]} x + ε}` measures the times
`s ≤ t` at which the path is within `ε` of its future infimum `inf_{[s,t]} x`
(`TauCeti.Cadlag.pathInf`). For a spectrally positive Lévy process of finite variation, the
height `H_t = #{s ≤ t | x (s-) < inf_{[s,t]} x}` counts the jump-time ancestors of `t`. In the
infinite-variation case there is no such formula, and the height process `H_t` is defined as the
limit in probability of `heightApprox ε x t` as `ε → 0` (Duquesne–Le Gall (1.8)).

This file proves the deterministic properties of the approximation, valid on every path:

* it reads the path on `[0, t]` only (`TauCeti.heightApprox_congr`), so it is unchanged by
  stopping the path at `t` (`TauCeti.heightApprox_stop`);
* it is Borel measurable in the path (`TauCeti.measurable_heightApprox`);
* it is nonnegative, at most `t / ε`, and zero for `ε ≤ 0` or at time `0`;
* it scales exactly (`TauCeti.heightApprox_mul_of_forall_apply_eq`): if `y r = a x (r / c)` with
  `a > 0`, then `heightApprox ε y (c t) = (c / a) heightApprox (ε / a) x t`. For the stable
  scaling `a = c^{1/α}` this reads
  `heightApprox ε y (c t) = c^{1 - 1/α} heightApprox (ε c^{-1/α}) x t`, which is the source of the
  self-similarity of the height process with exponent `1 - 1/α`.

## Main declarations

* `TauCeti.heightApprox`: the occupation approximation.
* `TauCeti.heightApprox_stop`, `TauCeti.heightApprox_congr`: it reads the path before `t`.
* `TauCeti.measurable_heightApprox`: measurability in the path.
* `TauCeti.heightApprox_mul_of_forall_apply_eq`: exact scaling.

## References

* T. Duquesne and J.-F. Le Gall, *Random trees, Lévy processes and spatial branching
  processes*, Astérisque 281, 2002, (1.8), p. 26.
* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV, Lecture Notes in Math. 2078, Springer,
  2013, §2.1, p. 547.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace TauCeti

open Cadlag

/-- The **occupation approximation** of the height process,
`ε⁻¹ Leb {s ∈ [0, t] | x s < inf_{[s,t]} x + ε}`, for a real càdlàg path `x`. Times are read on
`ℝ` with Lebesgue measure. It is `0` when `ε ≤ 0` (`TauCeti.heightApprox_of_nonpos`). -/
noncomputable def heightApprox (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) : ℝ :=
  (volume {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ x s.toNNReal < x.pathInf s.toNNReal t + ε}).toReal / ε

variable {ε : ℝ} {x y : Cadlag ℝ} {t : ℝ≥0}

theorem heightApprox_def (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    heightApprox ε x t =
      (volume {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ x s.toNNReal < x.pathInf s.toNNReal t + ε}).toReal /
        ε := (rfl)

/-- For `ε ≤ 0` no time is within `ε` of the future infimum, so the approximation vanishes. -/
theorem heightApprox_of_nonpos (hε : ε ≤ 0) (x : Cadlag ℝ) (t : ℝ≥0) : heightApprox ε x t = 0 := by
  have hset : {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ x s.toNNReal < x.pathInf s.toNNReal t + ε} = ∅ :=
    eq_empty_of_forall_notMem fun s hs ↦ (hs.2.trans_le (((add_le_iff_nonpos_right _).2 hε).trans
      (x.pathInf_le le_rfl (Real.toNNReal_le_iff_le_coe.2 hs.1.2)))).false
  rw [heightApprox, hset, measure_empty, ENNReal.toReal_zero, zero_div]

@[simp] theorem heightApprox_zero_left (x : Cadlag ℝ) (t : ℝ≥0) : heightApprox 0 x t = 0 :=
  heightApprox_of_nonpos le_rfl x t

/-- At time `0` the interval `[0, 0]` is a single point, of Lebesgue measure zero. -/
@[simp] theorem heightApprox_zero_right (ε : ℝ) (x : Cadlag ℝ) : heightApprox ε x 0 = 0 := by
  rw [heightApprox, measure_mono_null (sep_subset _ _) (by simp), ENNReal.toReal_zero, zero_div]

theorem heightApprox_nonneg (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) : 0 ≤ heightApprox ε x t := by
  rcases le_or_gt ε 0 with hε | hε
  · exact (heightApprox_of_nonpos hε x t).ge
  · exact div_nonneg ENNReal.toReal_nonneg hε.le

/-- The occupation approximation at time `t` is at most `t / ε`. -/
theorem heightApprox_le_div (hε : 0 ≤ ε) (x : Cadlag ℝ) (t : ℝ≥0) :
    heightApprox ε x t ≤ t / ε := by
  refine div_le_div_of_nonneg_right ?_ hε
  calc (volume {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ x s.toNNReal < x.pathInf s.toNNReal t + ε}).toReal
      ≤ (volume (Icc 0 (t : ℝ))).toReal :=
        ENNReal.toReal_mono (by simp) (measure_mono (sep_subset _ _))
    _ = t := by simp

/-- The occupation approximation at time `t` depends only on the path on `[0, t]`. -/
theorem heightApprox_congr (h : ∀ s ≤ t, x s = y s) (ε : ℝ) :
    heightApprox ε x t = heightApprox ε y t := by
  have hset : {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ x s.toNNReal < x.pathInf s.toNNReal t + ε} =
      {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ y s.toNNReal < y.pathInf s.toNNReal t + ε} := by
    ext s
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro hs
    have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    rw [h _ hst, pathInf_congr fun r _ hrt ↦ h r hrt]
  rw [heightApprox, heightApprox, hset]

/-- Stopping the path at a time `u ≥ t` does not change the occupation approximation at `t`. -/
theorem heightApprox_stop_of_le {u : ℝ≥0} (htu : t ≤ u) (ε : ℝ) (x : Cadlag ℝ) :
    heightApprox ε (stop u x) t = heightApprox ε x t :=
  heightApprox_congr (fun s hst ↦ by rw [stop_apply, min_eq_left (hst.trans htu)]) ε

/-- The occupation approximation at time `t` reads the path on `[0, t]` only. -/
@[simp] theorem heightApprox_stop (ε : ℝ) (x : Cadlag ℝ) (t : ℝ≥0) :
    heightApprox ε (stop t x) t = heightApprox ε x t :=
  heightApprox_stop_of_le le_rfl ε x

/-- The occupation approximation at a fixed time is Borel measurable in the path. -/
theorem measurable_heightApprox (ε : ℝ) (t : ℝ≥0) :
    Measurable fun x : Cadlag ℝ ↦ heightApprox ε x t := by
  have hs : Measurable fun p : Cadlag ℝ × ℝ ↦ (p.1, p.2.toNNReal) :=
    measurable_fst.prodMk measurable_snd.real_toNNReal
  have hM : MeasurableSet {p : Cadlag ℝ × ℝ |
      p.2 ∈ Icc 0 (t : ℝ) ∧ p.1 p.2.toNNReal < p.1.pathInf p.2.toNNReal t + ε} :=
    (measurable_snd measurableSet_Icc).inter <| measurableSet_lt (measurable_eval₂.comp hs)
      (((measurable_pathInf₂ t).comp hs).add_const ε)
  exact ((measurable_measure_prodMk_left hM).ennreal_toReal).div_const ε

/-- **Exact scaling of the occupation approximation.** If `y r = a x (r / c)` with `a > 0`, then
`heightApprox ε y (c t) = (c / a) heightApprox (ε / a) x t`. With `a = c^{1/α}`, this is the scaling
`c^{1 - 1/α}` of the height process of a stable process of index `α`. -/
theorem heightApprox_mul_of_forall_apply_eq {a : ℝ} {c : ℝ≥0} (ha : 0 < a)
    (hy : ∀ r, y r = a * x (r / c)) (ε : ℝ) (t : ℝ≥0) :
    heightApprox ε y (c * t) = c / a * heightApprox (ε / a) x t := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_mul, heightApprox_zero_right, NNReal.coe_zero, zero_div, zero_mul]
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_of_ne_zero hc)
  -- The set for `y` at time `c t` is the preimage of the set for `x` at time `t` and
  -- threshold `ε / a` under the dilation `s ↦ s / c`.
  have hset : {s : ℝ | s ∈ Icc 0 ((c * t : ℝ≥0) : ℝ) ∧
      y s.toNNReal < y.pathInf s.toNNReal (c * t) + ε} =
      (fun s ↦ (c : ℝ)⁻¹ * s) ⁻¹'
        {u : ℝ | u ∈ Icc 0 (t : ℝ) ∧ x u.toNNReal < x.pathInf u.toNNReal t + ε / a} := by
    ext s
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, NNReal.coe_mul]
    rcases lt_or_ge s 0 with hs | hs
    · have : (c : ℝ)⁻¹ * s < 0 := mul_neg_of_pos_of_neg (inv_pos.2 hc') hs
      exact ⟨fun h ↦ (h.1.1.not_gt hs).elim, fun h ↦ (h.1.1.not_gt this).elim⟩
    have hsc : s.toNNReal = c * ((c : ℝ)⁻¹ * s).toNNReal := by
      rw [Real.toNNReal_mul (inv_nonneg.2 hc'.le), Real.toNNReal_inv, Real.toNNReal_coe,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    have hxs : y s.toNNReal = a * x ((c : ℝ)⁻¹ * s).toNNReal := by
      rw [hy, hsc, mul_div_cancel_left₀ _ hc]
    have key (X P : ℝ) : a * X < a * P + ε ↔ X < P + ε / a := by
      rw [← mul_lt_mul_iff_of_pos_left ha (b := X), mul_add, mul_div_cancel₀ ε ha.ne']
    rw [hxs, hsc, pathInf_mul_of_forall_apply_eq ha.le hc hy, key, inv_mul_le_iff₀ hc']
    exact and_congr_left fun _ ↦ ⟨fun h ↦ ⟨by positivity, h.2⟩, fun h ↦ ⟨hs, h.2⟩⟩
  rw [heightApprox, hset, Real.volume_preimage_mul_left (inv_ne_zero hc'.ne'), inv_inv,
    abs_of_pos hc', ENNReal.toReal_mul, ENNReal.toReal_ofReal hc'.le, heightApprox,
    div_div_eq_mul_div]
  generalize (volume (α := ℝ) _).toReal = V
  field_simp

end TauCeti

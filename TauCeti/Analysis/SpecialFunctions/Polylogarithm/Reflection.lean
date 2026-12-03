/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.ClosedDisc
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Continuity
import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Holomorphy

/-!
# Euler's reflection formula for the dilogarithm

For every complex `z`, the principal dilogarithm satisfies Euler's reflection formula

`Li₂(z) + Li₂(1 - z) = π² / 6 - Log z · Log(1 - z)`,

with Mathlib's principal logarithm and the total values of `TauCeti.Polylog.polylog` on the cut
`[1, ∞)`. No hypothesis on `z` is needed:

* on the doubly cut plane `ℂ ∖ ((-∞, 0] ∪ [1, ∞))` all four functions are principal and analytic,
  the defect has derivative zero, and its constant value is read off as `z → 0` through `(0, 1)`
  from `Li₂(1) = ζ(2) = π² / 6` and `Log x · Log(1 - x) → 0`;
* on the ray `(-∞, 0)` every term is the limit of its values from the upper half-plane: Mathlib's
  `Log z` is the upper boundary value there, and `Li₂(1 - z)` with `1 - z > 1` is the lower
  boundary value of `Li₂`, approached as `z` comes from above;
* the ray `(1, ∞)` is the image of `(-∞, 0)` under the symmetry `z ↦ 1 - z` of the identity;
* at `z = 0` and `z = 1` both sides equal `π² / 6`, since the totalised `Log 0 = 0` multiplies
  `Log 1 = 0`.

At `z = 1/2` the formula gives `Li₂(1/2) = π² / 12 - (log 2)² / 2`, and at `z = -1`, together with
`Li₂(-1) = -π² / 12`, it gives the lower boundary value `Li₂(2) = π² / 4 - π i log 2`. Reflection
feeds the Rogers dilogarithm, whose reflection `R(x) + R(1 - x) = π² / 6` it is on `(0, 1)`, and
the continuation of the identity along paths in `ℂ ∖ {0, 1}`.

## Main results

* `TauCeti.Polylog.polylog_reflection`: Euler's reflection formula for every `z : ℂ`.
* `TauCeti.Polylog.polylog_two_half`: `Li₂(1/2) = π² / 12 - (log 2)² / 2`.
* `TauCeti.Polylog.polylog_two_two`: `Li₂(2) = π² / 4 - π i log 2`.

## References

* Joseph Oesterlé, *Polylogarithmes*, Séminaire Bourbaki, exposé 762, Astérisque 216 (1993),
  §4.1, (29), p. 59.
* Don Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and
  Geometry II*, Springer (2007), Part I §1, pp. 6–7, and §2, p. 8.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti.Polylog

/-- The defect `Li₂(w) + Li₂(1 - w) + Log w · Log(1 - w)` of Euler's reflection formula. -/
private noncomputable def reflectionDefect (w : ℂ) : ℂ :=
  polylog 2 w + polylog 2 (1 - w) + Complex.log w * Complex.log (1 - w)

/-- Where `w` and `1 - w` both lie in the slit plane, the reflection defect has derivative zero:
the derivatives `-Log(1 - w) / w` and `Log w / (1 - w)` of the two dilogarithms cancel against the
derivative of the logarithmic product. -/
private lemma hasDerivAt_reflectionDefect {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hz1 : 1 - z ∈ Complex.slitPlane) : HasDerivAt reflectionDefect 0 z := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz10 : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hz1
  have h1z : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hL : HasDerivAt (polylog 2) (-Complex.log (1 - z) / z) z := by
    simpa using hasDerivAt_polylog 2 hz1 hz0
  have hR : HasDerivAt (polylog 2) (-Complex.log z / (1 - z)) (1 - z) := by
    simpa using hasDerivAt_polylog 2 (z := 1 - z) (by simpa using hz) hz10
  have h := (hL.add (hR.comp z h1z)).add
    ((Complex.hasDerivAt_log hz).mul ((Complex.hasDerivAt_log hz1).comp z h1z))
  refine h.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

/-- Euler's reflection formula on the doubly cut plane `ℂ ∖ ((-∞, 0] ∪ [1, ∞))`, where all four
functions are principal and analytic. -/
private lemma polylog_reflection_of_mem {z : ℂ} (hz : z.im ≠ 0 ∨ z.re ∈ Ioo (0 : ℝ) 1) :
    polylog 2 z + polylog 2 (1 - z) =
      (Real.pi : ℂ) ^ 2 / 6 - Complex.log z * Complex.log (1 - z) := by
  have hc : ((1 / 2 : ℝ) : ℂ).im ≠ 0 ∨ ((1 / 2 : ℝ) : ℂ).re ∈ Ioo (0 : ℝ) 1 :=
    Or.inr (by rw [Complex.ofReal_re]; norm_num)
  have hVs := (convex_Ioo (0 : ℝ) 1).starConvex_setOf_im_ne_zero_or_re_mem (c := 1 / 2)
    (by norm_num)
  -- On the doubly cut plane both `w` and `1 - w` lie in the slit plane.
  have hD : ∀ w : ℂ, w.im ≠ 0 ∨ w.re ∈ Ioo (0 : ℝ) 1 → HasDerivAt reflectionDefect 0 w := by
    intro w hw
    rcases hw with hw | hw
    · exact hasDerivAt_reflectionDefect (Complex.mem_slitPlane_iff.mpr (Or.inr hw))
        (Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hw)))
    · exact hasDerivAt_reflectionDefect (Complex.mem_slitPlane_iff.mpr (Or.inl hw.1))
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hw.2)))
  have hconst : ∀ w : ℂ, w.im ≠ 0 ∨ w.re ∈ Ioo (0 : ℝ) 1 →
      reflectionDefect w = reflectionDefect ((1 / 2 : ℝ) : ℂ) := fun w hw ↦
    (TauCeti.isOpen_setOf_im_ne_zero_or_re_mem isOpen_Ioo).is_const_of_deriv_eq_zero
      (hVs.isPathConnected hc).isConnected.isPreconnected
      (fun u hu ↦ (hD u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hD u hu).deriv) hw hc
  -- The constant is the limit of the defect as `x → 0+` through `(0, 1)`.
  have hlim : Tendsto (fun x : ℝ ↦ reflectionDefect x) (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
    have h0 : Tendsto (fun x : ℝ ↦ polylog 2 x) (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using ((continuousAt_polylog (z := 0) (n := 2)
        (Or.inl zero_ne_one) (Or.inr (Or.inr zero_le_one))).tendsto.comp
          (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun x : ℝ ↦ polylog 2 (1 - x)) (𝓝[>] 0) (𝓝 ((Real.pi : ℂ) ^ 2 / 6)) := by
      rw [← polylog_two_one]
      simpa [Function.comp_def] using ((continuousAt_polylog (z := 1) (n := 2) (Or.inr le_rfl)
        (Or.inr (Or.inr le_rfl))).tendsto.comp
          ((by fun_prop : Continuous fun x : ℝ ↦ 1 - (x : ℂ)).tendsto' 0 1 (by simp))).mono_left
            nhdsWithin_le_nhds
    -- On `(0, 1)` both logarithms are real, and `log x · log (1 - x) → 0`.
    have h2 : Tendsto (fun x : ℝ ↦ Complex.log x * Complex.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
      refine ((Complex.continuous_ofReal.tendsto 0).comp
        Real.tendsto_log_mul_log_one_sub_nhdsGT_zero).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
      rw [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_log hx.1.le,
        Complex.ofReal_log (by linarith [hx.2]), Complex.ofReal_sub, Complex.ofReal_one]
    simpa [reflectionDefect] using (h0.add h1).add h2
  have hc : reflectionDefect ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact (hconst x (Or.inr (by simpa using hx))).symm
  have h := (hconst z hz).trans hc
  simp only [reflectionDefect] at h
  linear_combination h

/-- Euler's reflection formula on the ray `(-∞, 0)`: every term is the limit of its values from the
upper half-plane, where the formula holds by `polylog_reflection_of_mem`. -/
private lemma polylog_reflection_of_neg {x : ℝ} (hx : x < 0) :
    polylog 2 x + polylog 2 (1 - x) =
      (Real.pi : ℂ) ^ 2 / 6 - Complex.log x * Complex.log (1 - x) := by
  set S : Set ℂ := {w : ℂ | 0 < w.im}
  have hx1 : (1 - x : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith)
  -- Each of the four terms is continuous within the upper half-plane at `x`.
  have hL : ContinuousWithinAt (polylog 2) S x :=
    (continuousAt_polylog (Or.inl (by exact_mod_cast (by linarith : x ≠ 1)))
      (Or.inr (Or.inr (by simp; linarith)))).continuousWithinAt
  have hR : ContinuousWithinAt (fun w ↦ polylog 2 (1 - w)) S x :=
    (continuousWithinAt_polylog_im_nonpos 2 (Or.inr le_rfl)).comp
      (by fun_prop : Continuous fun w : ℂ ↦ 1 - w).continuousWithinAt
      fun w (hw : 0 < w.im) ↦ by simp [hw.le]
  have hlog : ContinuousWithinAt Complex.log S x :=
    (Complex.continuousWithinAt_log_of_re_neg_of_im_zero (by simpa using hx) (by simp)).mono
      fun w (hw : 0 < w.im) ↦ (hw.le : 0 ≤ w.im)
  have hlog1 : ContinuousWithinAt (fun w ↦ Complex.log (1 - w)) S x :=
    ((continuousAt_clog hx1).comp
      (by fun_prop : Continuous fun w : ℂ ↦ 1 - w).continuousAt).continuousWithinAt
  have hcont : ContinuousWithinAt (fun w ↦ polylog 2 w + polylog 2 (1 - w) -
      ((Real.pi : ℂ) ^ 2 / 6 - Complex.log w * Complex.log (1 - w))) S x :=
    (hL.add hR).sub (continuousWithinAt_const.sub (hlog.mul hlog1))
  have hlim := hcont.tendsto.comp (Real.tendsto_ofReal_add_mul_I_nhdsWithin_im_pos x)
  refine sub_eq_zero.mp (tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have him : ((x : ℂ) + t * Complex.I).im ≠ 0 := by simpa using (mem_Ioi.mp ht).ne'
  dsimp only [Function.comp_apply]
  rw [polylog_reflection_of_mem (Or.inl him), sub_self]

/-- **Euler's reflection formula.** For every `z : ℂ`, the principal dilogarithm satisfies
`Li₂(z) + Li₂(1 - z) = π² / 6 - Log z · Log(1 - z)`. Off `(-∞, 0] ∪ [1, ∞)` all values are
principal; on the ray `(-∞, 0)` every term is its limit from the upper half-plane, on `(1, ∞)` from
the lower half-plane; at `0` and `1` both sides equal `π² / 6`. -/
theorem polylog_reflection (z : ℂ) :
    polylog 2 z + polylog 2 (1 - z) =
      (Real.pi : ℂ) ^ 2 / 6 - Complex.log z * Complex.log (1 - z) := by
  by_cases hz : z.im ≠ 0 ∨ z.re ∈ Ioo (0 : ℝ) 1
  · exact polylog_reflection_of_mem hz
  simp only [not_or, not_not] at hz
  obtain ⟨him, hre⟩ := hz
  have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rcases lt_trichotomy z.re 0 with h | h | h
  · rw [hz]
    exact polylog_reflection_of_neg h
  · rw [hz, h]
    simp [polylog_two_one]
  rcases eq_or_lt_of_le (not_lt.mp fun h1 ↦ hre ⟨h, h1⟩) with h1 | h1
  · rw [hz, ← h1]
    simp [polylog_two_one]
  -- On `(1, ∞)` apply the formula on `(-∞, 0)` at `1 - z`; the identity is symmetric
  -- under `z ↔ 1 - z`.
  have h' := polylog_reflection_of_neg (x := 1 - z.re) (by linarith)
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_sub_cancel, ← hz] at h'
  linear_combination h'

/-- **The dilogarithm at `1/2`.** `Li₂(1/2) = π² / 12 - (log 2)² / 2`, from Euler's reflection
formula at `z = 1/2`. -/
theorem polylog_two_half :
    polylog 2 (1 / 2) = (Real.pi : ℂ) ^ 2 / 12 - (Real.log 2 : ℂ) ^ 2 / 2 := by
  have h := polylog_reflection (1 / 2)
  have hlog : Complex.log (1 / 2) = -(Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_neg, ← Real.log_inv, ← one_div,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, hlog] at h
  linear_combination h / 2

/-- **The dilogarithm at `2`.** The total value `Li₂(2)`, the limit from the lower half-plane, is
`π² / 4 - π i log 2`; this follows from Euler's reflection formula at `z = -1` and
`Li₂(-1) = -π² / 12`. -/
theorem polylog_two_two :
    polylog 2 2 = (Real.pi : ℂ) ^ 2 / 4 - Real.pi * Complex.I * (Real.log 2 : ℂ) := by
  have h := polylog_reflection (-1)
  have hlog : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log zero_le_two, Complex.ofReal_ofNat]
  rw [polylog_two_neg_one, Complex.log_neg_one, show (1 : ℂ) - -1 = 2 by norm_num, hlog] at h
  linear_combination h

end TauCeti.Polylog

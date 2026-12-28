/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.Convex.Deriv

/-!
# The recession constant of a function on the half-line

The *recession constant* of `U : ℝ → ℝ` is the asymptotic slope `U'(∞) = lim_{s → ∞} U(s) / s`,
an extended real. It measures how `U` grows at infinity, and it is the coefficient that the internal
energy `∫ U(ρ) dm` of a measure assigns to its part singular with respect to the reference measure
`m`: concentrating mass `M` on an `m`-null set costs `U'(∞) M`.

The constant is defined as an upper limit (`TauCeti.recessionConstant`), so it exists for every
function. For `U` convex on a half-line `[a, ∞)` the slopes `(U s - U a) / (s - a)` are monotone, so
`U(s) / s` genuinely converges to it (`ConvexOn.tendsto_div_recessionConstant`), and so does the
right derivative of `U` (`ConvexOn.tendsto_rightDeriv_recessionConstant`).

## Main definitions

* `TauCeti.recessionConstant U`: the upper limit of `U(s) / s` as `s → ∞`, in `EReal`.

## Main results

* `TauCeti.tendsto_sub_div_sub_atTop_iff`: the slopes `(U(s) - c) / (s - a)` and `U(s) / s`
  have the same limit at infinity.
* `ConvexOn.tendsto_div_recessionConstant`: for `U` convex on a half-line, `U(s) / s` tends to the
  recession constant.
* `ConvexOn.tendsto_rightDeriv_recessionConstant`: so does the right derivative of `U`.
* `TauCeti.recessionConstant_mul_log`: the recession constant of `r ↦ r log r` is `⊤`.

## References

* L. Ambrosio, N. Gigli, G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Birkhäuser 2008, §9.3.
* C. Villani, *Optimal Transport: Old and New*, Springer 2009, Chapter 17.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace TauCeti

/-- The *recession constant* `U'(∞) = lim_{s → ∞} U(s) / s` of a function `U : ℝ → ℝ`, as an
extended real. It is defined as the upper limit of `U(s) / s`, so it exists for every `U`; for `U`
convex on a half-line it is a genuine limit (`ConvexOn.tendsto_div_recessionConstant`). -/
def recessionConstant (U : ℝ → ℝ) : EReal :=
  limsup (fun s : ℝ ↦ ((U s / s : ℝ) : EReal)) atTop

/-- The defining formula of the recession constant, as the upper limit of `U(s) / s`. -/
theorem recessionConstant_def (U : ℝ → ℝ) :
    recessionConstant U = limsup (fun s : ℝ ↦ ((U s / s : ℝ) : EReal)) atTop :=
  (rfl)

/-- If `U(s) / s` tends to `L` as `s → ∞`, then `L` is the recession constant of `U`. -/
theorem recessionConstant_eq_of_tendsto {U : ℝ → ℝ} {L : EReal}
    (h : Tendsto (fun s : ℝ ↦ ((U s / s : ℝ) : EReal)) atTop (𝓝 L)) :
    recessionConstant U = L :=
  h.limsup_eq

/-- Multiplying by a factor that tends to `1` and adding a term that tends to `0` does not change a
limit in `EReal`. -/
private theorem tendsto_mul_add_of_tendsto_one_of_tendsto_zero {α : Type*} {l : Filter α}
    {V r e : α → ℝ} {L : EReal} (hV : Tendsto (fun s ↦ (V s : EReal)) l (𝓝 L))
    (hr : Tendsto r l (𝓝 1)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun s ↦ ((V s * r s + e s : ℝ) : EReal)) l (𝓝 L) := by
  have hmul : Tendsto (fun s ↦ (V s : EReal) * (r s : EReal)) l (𝓝 (L * (1 : ℝ))) :=
    EReal.Tendsto.mul hV (EReal.tendsto_coe.2 hr) (.inr (EReal.coe_ne_bot _))
      (.inr (EReal.coe_ne_top _)) (.inr (by simp)) (.inr (by simp))
  have hsum := (EReal.continuousAt_add (.inr (EReal.coe_ne_bot 0))
    (.inr (EReal.coe_ne_top 0))).tendsto.comp (hmul.prodMk_nhds (EReal.tendsto_coe.2 he))
  simpa [Function.comp_def] using hsum

/-- The slopes at infinity of `U` do not depend on the point they are measured from:
`(U(s) - c) / (s - a)` and `U(s) / s` have the same limit as `s → ∞`, if any. -/
theorem tendsto_sub_div_sub_atTop_iff {U : ℝ → ℝ} {c a : ℝ} {L : EReal} :
    Tendsto (fun s : ℝ ↦ (((U s - c) / (s - a) : ℝ) : EReal)) atTop (𝓝 L) ↔
      Tendsto (fun s : ℝ ↦ ((U s / s : ℝ) : EReal)) atTop (𝓝 L) := by
  have hinv (b : ℝ) : Tendsto (fun s : ℝ ↦ (s - b)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-b) tendsto_id)
  constructor <;> intro h
  · have hr : Tendsto (fun s : ℝ ↦ 1 - a * s⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.const_mul a).const_sub 1
    have he : Tendsto (fun s : ℝ ↦ c * s⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul c
    refine (tendsto_mul_add_of_tendsto_one_of_tendsto_zero h hr he).congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop a] with s hs hsa
    have := sub_ne_zero.2 hsa.ne'
    congr 1
    field_simp
    ring
  · have hr : Tendsto (fun s : ℝ ↦ 1 + a * (s - a)⁻¹) atTop (𝓝 1) := by
      simpa using ((hinv a).const_mul a).const_add 1
    have he : Tendsto (fun s : ℝ ↦ -c * (s - a)⁻¹) atTop (𝓝 0) := by
      simpa using (hinv a).const_mul (-c)
    refine (tendsto_mul_add_of_tendsto_one_of_tendsto_zero h hr he).congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop a] with s hs hsa
    have := sub_ne_zero.2 hsa.ne'
    congr 1
    field_simp
    ring

/-- The recession constant of `r ↦ r log r` is `⊤`: its slopes `log s` are unbounded. -/
theorem recessionConstant_mul_log : recessionConstant (fun r ↦ r * Real.log r) = ⊤ := by
  refine recessionConstant_eq_of_tendsto <|
    (EReal.tendsto_coe_atTop.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  simp [mul_div_cancel_left₀ _ hs.ne']

end TauCeti

open TauCeti

/-- For `U` convex on a half-line `[a, ∞)`, `U(s) / s` tends to the recession constant of `U` as
`s → ∞`. -/
theorem ConvexOn.tendsto_div_recessionConstant {U : ℝ → ℝ} {a : ℝ} (hU : ConvexOn ℝ (Ici a) U) :
    Tendsto (fun s : ℝ ↦ ((U s / s : ℝ) : EReal)) atTop (𝓝 (recessionConstant U)) := by
  -- The secant slope from `a`, read off at times `≥ a + 1` so that it is monotone on all of `ℝ`.
  set g : ℝ → EReal := fun s ↦ (((U (max s (a + 1)) - U a) / (max s (a + 1) - a) : ℝ) : EReal)
    with hg_def
  have hg_mono : Monotone g := fun s t hst ↦ by
    have h₁ (r : ℝ) : a < max r (a + 1) := lt_max_of_lt_right (lt_add_one a)
    exact EReal.coe_le_coe_iff.2 <| hU.secant_mono self_mem_Ici (mem_Ici.2 (h₁ s).le)
      (mem_Ici.2 (h₁ t).le) (h₁ s).ne' (h₁ t).ne' (max_le_max_right (a + 1) hst)
  have hlim : Tendsto (fun s : ℝ ↦ ((U s / s : ℝ) : EReal)) atTop (𝓝 (⨆ s, g s)) := by
    refine (tendsto_sub_div_sub_atTop_iff (c := U a) (a := a)).1
      ((tendsto_atTop_iSup hg_mono).congr' ?_)
    filter_upwards [eventually_ge_atTop (a + 1)] with s hs
    simp only [hg_def, max_eq_left hs]
  rwa [recessionConstant_eq_of_tendsto hlim]

/-- For `U` convex on a half-line, the right derivative of `U` tends to the recession constant. -/
theorem ConvexOn.tendsto_rightDeriv_recessionConstant {U : ℝ → ℝ} {a : ℝ}
    (hU : ConvexOn ℝ (Ici a) U) :
    Tendsto (fun s : ℝ ↦ ((derivWithin U (Ioi s) s : ℝ) : EReal)) atTop
      (𝓝 (recessionConstant U)) := by
  have hslope (c b : ℝ) := tendsto_sub_div_sub_atTop_iff (c := c) (a := b).2
    hU.tendsto_div_recessionConstant
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hslope (U a) a) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop a] with s hs
    have h := hU.add_rightDeriv_mul_sub_le (by simpa using hs) (self_mem_Ici (a := a))
    rw [EReal.coe_le_coe_iff, div_le_iff₀ (sub_pos.2 hs)]
    linarith
  · filter_upwards [eventually_gt_atTop a] with s hs
    refine ge_of_tendsto (hslope (U s) s) ?_
    filter_upwards [eventually_gt_atTop s] with t ht
    have h := hU.add_rightDeriv_mul_sub_le (by simpa using hs) (mem_Ici.2 (hs.trans ht).le)
    rw [EReal.coe_le_coe_iff, le_div_iff₀ (sub_pos.2 ht)]
    linarith

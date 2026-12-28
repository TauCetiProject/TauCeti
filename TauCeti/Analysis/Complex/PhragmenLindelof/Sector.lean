/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.PhragmenLindelof
import TauCeti.Analysis.Complex.HorizontalStrip
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The Phragmén–Lindelöf principle in a sector without its vertex

Let `0 < b ≤ π`. A function holomorphic on the open sector `{z ≠ 0 | |arg z| < b}` and continuous
on the closed sector with the vertex removed is bounded by its supremum on the two boundary rays,
as soon as it grows more slowly than `exp (B * ‖z‖ ^ c)` at infinity and than
`exp (B * ‖z‖ ^ (-c))` at the vertex, for some `c < π / (2 * b)`. No limit at the vertex is
required, so the principle applies to bounded functions such as `z ↦ exp (I * log z)`, which has no
limit at zero along the positive ray.

Mathlib treats the quadrants and the right half-plane, for functions continuous at the vertex.
Here the exponential map carries the horizontal strip `|im w| < b` onto the open sector and its
two boundary lines onto the boundary rays, and the principle in a strip,
`PhragmenLindelof.horizontal_strip`, applies.

## Main results

* `TauCeti.PhragmenLindelof.sector`: the Phragmén–Lindelöf principle in a sector.
* `Complex.setOf_abs_arg_le_subset_closure`: the closed sector without its vertex consists of
  limit points of the open sector, so a function continuous on it is determined there by its values
  on the open sector.
-/

public section

open Asymptotics Bornology Complex Filter Set
open scoped Real Topology

namespace Complex

/-- For `0 < b ≤ π`, every point of the closed sector `{z ≠ 0 | |arg z| ≤ b}` without the vertex is
a limit of points of the open sector `{z ≠ 0 | |arg z| < b}`. -/
theorem setOf_abs_arg_le_subset_closure {b : ℝ} (hb₀ : 0 < b) (hb : b ≤ π) :
    {z : ℂ | z ≠ 0 ∧ |arg z| ≤ b} ⊆ closure {z : ℂ | z ≠ 0 ∧ |arg z| < b} := by
  rintro z ⟨hz₀, hz⟩
  -- Shrink the argument of `z` by a factor `s < 1` and let `s` tend to one.
  have hcont : Continuous fun s : ℝ ↦ (‖z‖ : ℂ) * exp ((s * arg z : ℝ) * I) := by fun_prop
  have hone : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
    rw [closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  have h := map_mem_closure hcont hone (t := {z : ℂ | z ≠ 0 ∧ |arg z| < b}) fun s hs ↦ ?_
  · simpa only [one_mul, norm_mul_exp_arg_mul_I] using h
  have hlt : |s * arg z| < b := by
    rw [abs_mul, abs_of_nonneg hs.1]
    nlinarith [hs.1, hs.2, abs_nonneg (arg z)]
  refine ⟨by simp [hz₀], ?_⟩
  rwa [abs_arg_ofReal_mul_exp_mul_I (norm_pos_iff.2 hz₀) (hlt.le.trans hb)]

end Complex

namespace TauCeti.PhragmenLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b C : ℝ} {f : ℂ → E} {z : ℂ}

omit [NormedSpace ℂ E] in
/-- Growth at the two ends of a strip from growth at infinity and at zero: if `f` is bounded on `s`
by multiples of `exp (B * ‖z‖ ^ c)` near infinity and of `exp (B * ‖z‖ ^ (-c))` near zero, for some
`c < d`, and the exponential maps `t` into `s`, then `f ∘ exp` is bounded on `t` by a multiple of
`exp (B * exp (c * |re w|))` for large `|re w|`, for some `c < d`. -/
private theorem exists_isBigO_comp_exp {s t : Set ℂ} (hst : MapsTo exp t s) {d : ℝ}
    (htop : ∃ c < d, ∃ B,
      f =O[cobounded ℂ ⊓ 𝓟 s] fun z ↦ Real.exp (B * ‖z‖ ^ c))
    (hzero : ∃ c < d, ∃ B, f =O[𝓝 0 ⊓ 𝓟 s] fun z ↦ Real.exp (B * ‖z‖ ^ (-c))) :
    ∃ c < d, ∃ B, (fun w ↦ f (exp w)) =O[comap (_root_.abs ∘ re) atTop ⊓ 𝓟 t]
      fun w ↦ Real.exp (B * Real.exp (c * |w.re|)) := by
  obtain ⟨c₁, hc₁, B₁, h₁⟩ := htop
  obtain ⟨c₂, hc₂, B₂, h₂⟩ := hzero
  have hgrowth {B x y : ℝ} (hB : B ≤ max 0 (max B₁ B₂)) (hxy : x ≤ y) :
      Real.exp (B * Real.exp x) ≤ Real.exp (max 0 (max B₁ B₂) * Real.exp y) :=
    Real.exp_le_exp.2
      (mul_le_mul hB (Real.exp_le_exp.2 hxy) (Real.exp_pos _).le (le_max_left _ _))
  refine ⟨max c₁ c₂, max_lt hc₁ hc₂, max 0 (max B₁ B₂), ?_⟩
  rw [← comap_comap, comap_abs_atTop, comap_sup, inf_sup_right]
  refine IsBigO.sup ?_ ?_
  · refine (h₂.comp_tendsto (tendsto_exp_comap_re_atBot.inf hst.tendsto)).trans
      (IsBigO.of_norm_eventuallyLE ?_)
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Iic_mem_atBot (0 : ℝ)))]
      with w (hw : w.re ≤ 0)
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp, ← Real.exp_mul]
    refine hgrowth ((le_max_right _ _).trans (le_max_right _ _)) ?_
    rw [abs_of_nonpos hw]
    nlinarith [mul_nonneg (sub_nonneg.2 (le_max_right c₁ c₂)) (neg_nonneg.2 hw)]
  · refine (h₁.comp_tendsto (tendsto_exp_comap_re_atTop.inf hst.tendsto)).trans
      (IsBigO.of_norm_eventuallyLE ?_)
    filter_upwards [mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop (0 : ℝ)))]
      with w (hw : 0 ≤ w.re)
    rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le, norm_exp, ← Real.exp_mul]
    refine hgrowth ((le_max_left _ _).trans (le_max_right _ _)) ?_
    rw [abs_of_nonneg hw]
    nlinarith [mul_nonneg (sub_nonneg.2 (le_max_left c₁ c₂)) hw]

/-- **Phragmén–Lindelöf principle** in a sector without its vertex. Let `b ≤ π` and let
`f : ℂ → E` be a function such that

* `f` is differentiable on the open sector `{z ≠ 0 | |arg z| < b}` and continuous on the closed
  sector `{z ≠ 0 | |arg z| ≤ b}` without the vertex;
* on the open sector, `‖f z‖` is bounded by a multiple of `exp (B * ‖z‖ ^ c)` near infinity and
  by a multiple of `exp (B * ‖z‖ ^ (-c))` near zero, for some `c < π / (2 * b)`, where `B` and `c`
  may differ at the two ends;
* `‖f z‖` is bounded by a constant `C` on the two rays `{z ≠ 0 | |arg z| = b}`.

Then `‖f z‖` is bounded by the same constant on the closed sector without the vertex. The growth
conditions hold in particular when `f` is bounded on the open sector. -/
theorem sector (hb : b ≤ π) (hd : DifferentiableOn ℂ f {z | z ≠ 0 ∧ |arg z| < b})
    (hc : ContinuousOn f {z | z ≠ 0 ∧ |arg z| ≤ b})
    (htop : ∃ c < π / (2 * b), ∃ B,
      f =O[cobounded ℂ ⊓ 𝓟 {z | z ≠ 0 ∧ |arg z| < b}] fun z ↦ Real.exp (B * ‖z‖ ^ c))
    (hzero : ∃ c < π / (2 * b), ∃ B,
      f =O[𝓝 0 ⊓ 𝓟 {z | z ≠ 0 ∧ |arg z| < b}] fun z ↦ Real.exp (B * ‖z‖ ^ (-c)))
    (hle : ∀ z, z ≠ 0 → |arg z| = b → ‖f z‖ ≤ C) (hz₀ : z ≠ 0) (hz : |arg z| ≤ b) :
    ‖f z‖ ≤ C := by
  rcases hz.eq_or_lt with h | h
  · exact hle z hz₀ h
  have hb₀ : 0 < b := (abs_nonneg _).trans_lt h
  -- The exponential maps the open strip, its closure and its boundary lines to the open sector,
  -- the closed sector without the vertex and the two rays.
  have hopen : MapsTo exp (im ⁻¹' Ioo (-b) b) {z | z ≠ 0 ∧ |arg z| < b} := fun w hw ↦
    ⟨exp_ne_zero w, by rw [abs_arg_exp_of_abs_im_le ((abs_lt.2 hw).le.trans hb)]; exact abs_lt.2 hw⟩
  have hclosed : MapsTo exp (im ⁻¹' Icc (-b) b) {z | z ≠ 0 ∧ |arg z| ≤ b} := fun w hw ↦
    ⟨exp_ne_zero w, by rw [abs_arg_exp_of_abs_im_le ((abs_le.2 hw).trans hb)]; exact abs_le.2 hw⟩
  have hline {w : ℂ} (hw : |w.im| = b) : ‖f (exp w)‖ ≤ C :=
    hle _ (exp_ne_zero w) (by rw [abs_arg_exp_of_abs_im_le (hw.trans_le hb), hw])
  have hlog : -b ≤ (log z).im ∧ (log z).im ≤ b := by rwa [log_im, ← abs_le]
  rw [← exp_log hz₀]
  refine _root_.PhragmenLindelof.horizontal_strip (a := -b) (b := b) (f := fun w ↦ f (exp w))
    (z := log z) ⟨hd.comp differentiable_exp.differentiableOn hopen, ?_⟩ ?_
    (fun w hw ↦ hline (by rw [hw, abs_neg, abs_of_pos hb₀]))
    (fun w hw ↦ hline (by rw [hw, abs_of_pos hb₀])) hlog.1 hlog.2
  · rw [closure_preimage_im, closure_Ioo (neg_lt_self hb₀).ne]
    exact hc.comp continuous_exp.continuousOn hclosed
  · simpa only [sub_neg_eq_add, ← two_mul] using exists_isBigO_comp_exp hopen htop hzero

end TauCeti.PhragmenLindelof

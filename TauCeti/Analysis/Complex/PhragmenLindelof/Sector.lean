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
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Limits

/-!
# The Phragmén–Lindelöf principle in a sector without its vertex

Let `0 < b ≤ π`. A function holomorphic on the open sector `{z ≠ 0 | |arg z| < b}` and continuous
on the closed sector with the vertex removed is bounded by its supremum on the two boundary rays,
as soon as it grows more slowly than `exp (B * ‖z‖ ^ c)` at infinity and than
`exp (B * ‖z‖ ^ (-c))` at the vertex, for some `c < π / (2 * b)`. No limit at the vertex is
required. For `0 < b < π`, for instance, the principle applies to the bounded function
`z ↦ exp (I * log z)`, which has no limit at zero along the positive ray.

Mathlib treats the quadrants and the right half-plane, for functions continuous at the vertex. The
proof here follows that of Mathlib's `PhragmenLindelof.quadrant_I`: the exponential map carries the
horizontal strip `|im w| < b` onto the open sector and its two boundary lines onto the boundary
rays, and the principle in a strip, `PhragmenLindelof.horizontal_strip`, applies. In `quadrant_I`
continuity at the vertex bounds the composite with the exponential at the left end of the strip.
Here the second growth condition, at the vertex, takes its place
(`TauCeti.exists_isBigO_comp_exp`).

## Main results

* `TauCeti.PhragmenLindelof.sector`: the Phragmén–Lindelöf principle in a sector.
-/

public section

open Asymptotics Bornology Complex Filter Set
open scoped Real Topology

namespace TauCeti.PhragmenLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {b C : ℝ} {f : ℂ → E} {z : ℂ}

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

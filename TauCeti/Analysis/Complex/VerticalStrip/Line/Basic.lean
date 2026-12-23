/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Vertical lines and closed vertical strips

Facts about the points `σ + iy` of a vertical line `Re z = σ`, and about the closed vertical strip
`d ≤ Re z ≤ e` (in either order of `d` and `e`), used for contour integrals along vertical lines.

## Main results

* `Complex.continuous_comp_ofReal_add_mul_I`: a function continuous at every point of the line
  `Re z = σ` is continuous along it.
* `Complex.tendsto_add_mul_I_cocompact_prod`: the points `x + iT` with `x` between `d` and `e`
  tend to infinity in the closed strip as `|T| → ∞`, uniformly in `x`.
* `Complex.tendsto_ofReal_add_mul_I_cocompact`: along the line `Re z = σ` with `c ≤ σ`, `σ + iy`
  tends to infinity in the half-plane `c ≤ Re z` as `|y| → ∞`.
* `Complex.norm_exp_ofReal_mul_le_of_re_mem_uIcc`: on the closed strip, `‖e^{tz}‖` is at most
  `e^{|t| (|d| + |e|)}`.
* `Complex.norm_mul_le_mul_div_one_add_abs_im_pow`: at a point of the strip `a ≤ Re s ≤ b` where
  `‖F s‖ ≤ A`, if `(1 + |Im s|)ⁿ ‖G s‖ ≤ C` on the strip, then
  `‖F s * G s‖ ≤ A (C / (1 + |Im s|)ⁿ)`.
* `Complex.norm_add_I_mul_le_mul_norm_sub_I_mul`: if `Re z ≠ 0`, then
  `‖w + it‖ ≤ (1 + ‖w + z‖ / |Re z|) ‖z − it‖` for all real `t`.

## References

Adapted from B. Braams, `lean-DLMF`, `DLMFMathlib/Analysis/Complex/LaplaceInversion.lean`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter Set
open scoped Interval Topology

namespace Complex

/-- A function continuous at every point `σ + iy` of the vertical line `Re z = σ` is continuous
along that line. -/
theorem continuous_comp_ofReal_add_mul_I {E : Type*} [TopologicalSpace E] {F : ℂ → E} {σ : ℝ}
    (hF : ∀ y : ℝ, ContinuousAt F (σ + y * I)) : Continuous fun y : ℝ => F (σ + y * I) :=
  continuous_iff_continuousAt.mpr fun y => ContinuousAt.comp (g := F)
    (f := fun y : ℝ => (σ : ℂ) + y * I) (hF y) (by fun_prop)

/-- The points `x + iT` with `x` between `d` and `e` tend to infinity in the closed strip between
`Re z = d` and `Re z = e` as `|T| → ∞`, uniformly in `x`. -/
theorem tendsto_add_mul_I_cocompact_prod (d e : ℝ) :
    Tendsto (fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * I) (cocompact ℝ ×ˢ 𝓟 [[d, e]])
      (Bornology.cobounded ℂ ⊓ 𝓟 (re ⁻¹' [[d, e]])) := by
  refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_, tendsto_principal.mpr ?_⟩
  · refine tendsto_atTop_mono (fun q => ?_)
      ((tendsto_norm_cocompact_atTop (E := ℝ)).comp tendsto_fst)
    simpa using abs_im_le_norm ((q.2 : ℂ) + q.1 * I)
  · have h : {q : ℝ × ℝ | q.2 ∈ [[d, e]]} ∈ cocompact ℝ ×ˢ 𝓟 [[d, e]] :=
      mem_prod_principal.mpr (univ_mem' fun _ _ hb => hb)
    filter_upwards [h] with q hq
    simpa using hq

/-- Along a vertical line `Re z = σ` with `c ≤ σ`, the point `σ + iy` tends to infinity in the
half-plane `c ≤ Re z` as `|y| → ∞`. -/
theorem tendsto_ofReal_add_mul_I_cocompact {c σ : ℝ} (hσ : c ≤ σ) :
    Tendsto (fun y : ℝ => (σ : ℂ) + y * I) (cocompact ℝ)
      (Bornology.cobounded ℂ ⊓ 𝓟 {z | c ≤ z.re}) := by
  have h := (tendsto_add_mul_I_cocompact_prod σ σ).comp
    (tendsto_id.prodMk (tendsto_principal.mpr (.of_forall fun _ => left_mem_uIcc)) :
      Tendsto (fun y : ℝ => (y, σ)) (cocompact ℝ) (cocompact ℝ ×ˢ 𝓟 [[σ, σ]]))
  refine h.mono_right (inf_le_inf_left _ (principal_mono.mpr fun z hz => ?_))
  rw [mem_preimage, uIcc_self, mem_singleton_iff] at hz
  simpa [hz] using hσ

/-- On the closed vertical strip between `Re z = d` and `Re z = e`, the kernel `e^{tz}` is bounded
by `e^{|t| (|d| + |e|)}`. -/
theorem norm_exp_ofReal_mul_le_of_re_mem_uIcc {d e t : ℝ} {z : ℂ} (hz : z.re ∈ [[d, e]]) :
    ‖exp (t * z)‖ ≤ Real.exp (|t| * (|d| + |e|)) := by
  rw [norm_exp, re_ofReal_mul, Real.exp_le_exp]
  have hx : |z.re| ≤ |d| + |e| := by
    rcases mem_uIcc.mp hz with h | h <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self d, le_abs_self e, neg_abs_le d, neg_abs_le e]
  calc t * z.re ≤ |t| * |z.re| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (abs_nonneg t)

/-- If `(1 + |Im s|)ⁿ ‖G s‖ ≤ C` on the closed vertical strip `a ≤ Re s ≤ b`, then at every point
`s` of the strip where `‖F s‖ ≤ A` the product `F s * G s` has norm at most
`A (C / (1 + |Im s|)ⁿ)`.
This bounds the horizontal edges of a contour integral of `F * G`, at heights where `F` is
controlled. -/
theorem norm_mul_le_mul_div_one_add_abs_im_pow {R : Type*} [NonUnitalSeminormedRing R]
    {F G : ℂ → R} {a b A C : ℝ} {n : ℕ}
    (hG : ∀ s : ℂ, s.re ∈ Icc a b → (1 + |s.im|) ^ n * ‖G s‖ ≤ C) {s : ℂ} (hs : s.re ∈ Icc a b)
    (hF : ‖F s‖ ≤ A) : ‖F s * G s‖ ≤ A * (C / (1 + |s.im|) ^ n) := by
  have hGs : ‖G s‖ ≤ C / (1 + |s.im|) ^ n := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hG s hs
  exact norm_mul_le_of_le hF hGs

/-- Every point on the vertical line through `z` has norm at least `|Re z|`. -/
theorem abs_re_le_norm_sub_I_mul (z : ℂ) (t : ℝ) : |z.re| ≤ ‖z - I * t‖ := by
  simpa using abs_re_le_norm (z - I * t)

/-- The norm stays positive along a vertical line off the imaginary axis. -/
theorem norm_sub_I_mul_pos (z : ℂ) (hz : z.re ≠ 0) (t : ℝ) : 0 < ‖z - I * t‖ :=
  (abs_pos.mpr hz).trans_le (abs_re_le_norm_sub_I_mul z t)

variable {z : ℂ}

/-- For `Re z ≠ 0` and real `t`, `‖w + it‖ ≤ (1 + ‖w + z‖ / |Re z|) ‖z − it‖`: the two points add up
to `w + z`, and `‖z − it‖ ≥ |Re z|`. -/
theorem norm_add_I_mul_le_mul_norm_sub_I_mul (w : ℂ) (hz : z.re ≠ 0) (t : ℝ) :
    ‖w + I * t‖ ≤ (1 + ‖w + z‖ / |z.re|) * ‖z - I * t‖ := by
  have hsum : w + z - (z - I * t) = w + I * t := by ring
  have h₁ : ‖w + I * t‖ ≤ ‖w + z‖ + ‖z - I * t‖ := hsum ▸ norm_sub_le (w + z) (z - I * t)
  have h₂ := abs_re_le_norm_sub_I_mul z t
  have h₃ : ‖w + z‖ ≤ ‖w + z‖ / |z.re| * ‖z - I * t‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hz)]
    gcongr
  linarith

end Complex

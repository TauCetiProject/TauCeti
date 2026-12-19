/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Vertical lines and closed vertical strips

Facts about the points `σ + iy` of a vertical line `Re z = σ`, and about the closed vertical strip
`d ≤ Re z ≤ e` (in either order of `d` and `e`), used for contour integrals along vertical lines.

## Main results

* `Complex.continuous_comp_ofReal_add_mul_I`: a function continuous at every point of the line
  `Re z = σ` is continuous along it.
* `Complex.iteratedDeriv_comp_ofReal_add_mul_I`: the derivatives of `y ↦ G(σ + iy)` are
  `iʲ G⁽ʲ⁾(σ + iy)` if `G` is holomorphic at every point of the line.
* `Complex.tendsto_add_mul_I_cocompact_prod`: the points `x + iT` with `x` between `d` and `e`
  tend to infinity in the closed strip as `|T| → ∞`, uniformly in `x`.
* `Complex.tendsto_ofReal_add_mul_I_cocompact`: along the line `Re z = σ` with `c ≤ σ`, `σ + iy`
  tends to infinity in the half-plane `c ≤ Re z` as `|y| → ∞`.
* `Complex.norm_exp_ofReal_mul_le_of_re_mem_uIcc`: on the closed strip, `‖e^{tz}‖` is at most
  `e^{|t| (|d| + |e|)}`.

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

/-- If `G` is holomorphic at every point `σ + iy` of the vertical line `Re z = σ`, then the `j`-th
derivative of `y ↦ G(σ + iy)` is `iʲ G⁽ʲ⁾(σ + iy)`. -/
theorem iteratedDeriv_comp_ofReal_add_mul_I {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {G : ℂ → E} {σ : ℝ} (hG : ∀ y : ℝ, AnalyticAt ℂ G (σ + y * I)) (j : ℕ) :
    iteratedDeriv j (fun y : ℝ => G (σ + y * I)) =
      fun y : ℝ => I ^ j • iteratedDeriv j G (σ + y * I) := by
  induction j with
  | zero => simp
  | succ j ih =>
    funext y
    have hGj : AnalyticAt ℂ (iteratedDeriv j G) (σ + y * I) := by
      rw [iteratedDeriv_eq_iterate]
      exact (hG y).iterated_deriv j
    have hl : HasDerivAt (fun y : ℝ => (σ : ℂ) + y * I) I y := by
      simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (σ : ℂ)
    have hd := (HasDerivAt.scomp (h := fun y : ℝ => (σ : ℂ) + y * I) y
      hGj.differentiableAt.hasDerivAt hl).const_smul (I ^ j)
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ, pow_succ, mul_smul]
    exact hd.deriv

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

end Complex

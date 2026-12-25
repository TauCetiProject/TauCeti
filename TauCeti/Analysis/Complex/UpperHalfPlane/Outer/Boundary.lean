/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Outer.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Boundary.Function
import TauCeti.Analysis.Complex.UpperHalfPlane.Nontangential.Limit

/-!
# Boundary values of outer functions on the upper half-plane

For `h` integrable for the Poisson measure `Π = dx / (1 + x ^ 2)`, the outer function `O_h` has a
nontangential limit at almost every `x ∈ ℝ`, namely its boundary function, of modulus `e^{h(x)}`
(`TauCeti.ae_tendsto_nontangentialFilter_upperHalfPlaneOuter`). The modulus is
`TauCeti.ae_tendsto_nontangentialFilter_norm_upperHalfPlaneOuter`; the point here is that the
argument of `O_h` converges too.

With `h = min h 0 - min (-h) 0`, `O_h` is a quotient of two outer functions bounded by `1`
(`TauCeti.norm_upperHalfPlaneOuter_le`), and these have nontangential limits almost everywhere
(`TauCeti.ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun`), not `0`.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter II, §4.
-/

public section

open Filter MeasureTheory Topology
open UpperHalfPlane (upperHalfPlaneSet)

namespace TauCeti

variable {h : ℝ → ℝ}

/-- An outer function whose boundary log-modulus is nonpositive has nontangential limits almost
everywhere, namely its boundary function, and they have modulus `e^h`. -/
private theorem ae_tendsto_upperHalfPlaneOuter_of_nonpos
    (hh : Integrable h upperHalfPlanePoissonMeasure) (h0 : ∀ x, h x ≤ 0) :
    ∀ᵐ x, (∀ α : ℝ, Tendsto (upperHalfPlaneOuter h) (nontangentialFilter α x)
      (𝓝 (upperHalfPlaneBoundaryFun (upperHalfPlaneOuter h) x))) ∧
      ‖upperHalfPlaneBoundaryFun (upperHalfPlaneOuter h) x‖ = Real.exp (h x) := by
  filter_upwards [ae_tendsto_nontangentialFilter_upperHalfPlaneBoundaryFun
    (differentiableOn_upperHalfPlaneOuter hh)
    fun z hz ↦ norm_upperHalfPlaneOuter_le hh (.of_forall h0) hz,
    ae_tendsto_nontangentialFilter_norm_upperHalfPlaneOuter hh] with x hx hnorm
  have := nontangentialFilter_neBot one_pos x
  exact ⟨hx, tendsto_nhds_unique (hx 1).norm (hnorm 1)⟩

/-- **Boundary values of outer functions.** If `h` is integrable for the Poisson measure, then at
almost every `x` the outer function `O_h` tends to its boundary function nontangentially, through
cones of every aperture, and the limit has modulus `e^{h(x)}`. -/
theorem ae_tendsto_nontangentialFilter_upperHalfPlaneOuter
    (hh : Integrable h upperHalfPlanePoissonMeasure) :
    ∀ᵐ x, (∀ α : ℝ, Tendsto (upperHalfPlaneOuter h) (nontangentialFilter α x)
      (𝓝 (upperHalfPlaneBoundaryFun (upperHalfPlaneOuter h) x))) ∧
      ‖upperHalfPlaneBoundaryFun (upperHalfPlaneOuter h) x‖ = Real.exp (h x) := by
  set a : ℝ → ℝ := fun x ↦ min (h x) 0
  set b : ℝ → ℝ := fun x ↦ min (-h x) 0
  have ha : Integrable a upperHalfPlanePoissonMeasure := hh.inf (integrable_zero _ _ _)
  have hb : Integrable b upperHalfPlanePoissonMeasure := hh.neg.inf (integrable_zero _ _ _)
  have hab : h + b = a := funext fun x ↦ by
    simp only [a, b, Pi.add_apply]
    rcases le_total (h x) 0 with hx | hx <;> simp [hx]
  filter_upwards [ae_tendsto_upperHalfPlaneOuter_of_nonpos ha fun _ ↦ min_le_right _ _,
    ae_tendsto_upperHalfPlaneOuter_of_nonpos hb fun _ ↦ min_le_right _ _] with x hax hbx
  have hlim (α : ℝ) : Tendsto (upperHalfPlaneOuter h) (nontangentialFilter α x)
      (𝓝 (upperHalfPlaneBoundaryFun (upperHalfPlaneOuter a) x /
        upperHalfPlaneBoundaryFun (upperHalfPlaneOuter b) x)) := by
    refine ((hax.1 α).div (hbx.1 α) ?_).congr'
      ((eventually_im_pos_nontangentialFilter α x).mono fun z hz ↦ ?_)
    · rw [← norm_pos_iff, hbx.2]
      exact Real.exp_pos _
    · rw [Pi.div_apply, ← hab, upperHalfPlaneOuter_add hh hb hz.ne',
        mul_div_cancel_right₀ _ (upperHalfPlaneOuter_ne_zero b z)]
  rw [upperHalfPlaneBoundaryFun_eq_of_tendsto le_rfl (hlim 1)]
  refine ⟨hlim, ?_⟩
  rw [norm_div, hax.2, hbx.2, ← Real.exp_sub, ← hab, Pi.add_apply, add_sub_cancel_right]

end TauCeti

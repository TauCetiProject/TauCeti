/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Mean
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Topology.Compactness.Normed

/-!
# The averaged vector field

For a time-dependent field `f : ℝ → X → F`, `PeriodicAveraging.averagedField P f` is the field
`x ↦ mean P (fun t => f t x)` obtained by averaging `f` in time over one period. First-order
averaging compares solutions of the fast equation `x′ = f (t / ε) x` with solutions of the
autonomous averaged equation `z′ = averagedField P f z`.

This file proves the properties that make the averaged equation well posed and comparable with the
original one:

* `PeriodicAveraging.averagedField_add`: averaging is additive on integrable fields, and
  `PeriodicAveraging.averagedField_add_const` is the case of a time-independent summand, which is
  added unchanged to the averaged field;
* `PeriodicAveraging.norm_averagedField_le`: a uniform bound `‖f t x‖ ≤ M` bounds the averaged
  field by `M`;
* `PeriodicAveraging.lipschitzWith_averagedField`: if every `f t` is `K`-Lipschitz, so is the
  averaged field, and `PeriodicAveraging.lipschitzWith_averagedField_of_hasFDerivAt` derives the
  same conclusion from a bound `‖Df t x‖ ≤ L` on the state derivative;
* `PeriodicAveraging.hasFDerivAt_averagedField`: differentiation under the mean, so the state
  derivative of the averaged field is the averaged state derivative `averagedField P Df`, and
  `PeriodicAveraging.hasFDerivAt_averagedField_of_continuous` is the version for a jointly
  continuous state derivative;
* `PeriodicAveraging.continuous_averagedField`: averaging preserves joint continuity, which
  applied to `Df` gives continuity of the averaged state derivative, and
  `PeriodicAveraging.contDiff_averagedField` concludes that the averaged field is `C¹` when the
  state derivative is jointly continuous.

The Lipschitz bound is what `TauCeti.flowOfLipschitz` needs to build the global flow of the
averaged field. None of these results uses periodicity of `f`. For a time-periodic field, the
averaged field is also unchanged by a phase shift (`Function.Periodic.averagedField_comp_add_left`).

## References

* J. A. Sanders, F. Verhulst and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  second edition, Springer, 2007, §2.8.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology Interval

namespace TauCeti.PeriodicAveraging

variable {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The averaged field of a time-dependent field `f`: its value at `x` is the mean over one
period `P` of `t ↦ f t x`. Neither periodicity of `f` nor positivity of `P` is required. -/
noncomputable def averagedField (P : ℝ) (f : ℝ → X → F) (x : X) : F :=
  mean P fun t => f t x

/-- The averaged field at `x` is the period mean of `t ↦ f t x`. -/
theorem averagedField_def (P : ℝ) (f : ℝ → X → F) (x : X) :
    averagedField P f x = mean P fun t => f t x := by
  rfl

/-- The averaged field at `x` is the oriented integral of `t ↦ f t x` over one period, scaled by
`P⁻¹`. -/
theorem averagedField_eq_smul_integral (P : ℝ) (f : ℝ → X → F) (x : X) :
    averagedField P f x = P⁻¹ • ∫ t in 0..P, f t x := by
  rw [averagedField_def, mean_eq_smul_integral]

/-- Averaging a time-independent field over a nonzero period returns the field. -/
@[simp]
theorem averagedField_const [CompleteSpace F] {P : ℝ} (hP : P ≠ 0) (g : X → F) :
    averagedField P (fun _ => g) = g := by
  funext x
  rw [averagedField_def, mean_const hP]

/-- The averaged field is additive for fields integrable over the period interval at every state. -/
theorem averagedField_add {P : ℝ} {f g : ℝ → X → F}
    (hf : ∀ x, IntervalIntegrable (fun t => f t x) volume 0 P)
    (hg : ∀ x, IntervalIntegrable (fun t => g t x) volume 0 P) :
    averagedField P (fun t x => f t x + g t x) =
      fun x => averagedField P f x + averagedField P g x := by
  funext x
  simp only [averagedField_def]
  exact mean_add (hf x) (hg x)

/-- Adding a time-independent field `g` to a field integrable over a nonzero period adds `g` to the
averaged field. -/
theorem averagedField_add_const [CompleteSpace F] {P : ℝ} (hP : P ≠ 0) {f : ℝ → X → F}
    (hint : ∀ x, IntervalIntegrable (fun t => f t x) volume 0 P) (g : X → F) :
    averagedField P (fun t x => f t x + g x) = fun x => averagedField P f x + g x := by
  rw [averagedField_add (g := fun _ => g) hint fun _ => intervalIntegrable_const,
    averagedField_const hP]

/-- Changing the initial phase of a time-periodic field preserves its averaged field. -/
theorem _root_.Function.Periodic.averagedField_comp_add_left {P : ℝ} {f : ℝ → X → F}
    (hf : Function.Periodic f P) (α : ℝ) :
    averagedField P (fun t => f (α + t)) = averagedField P f :=
  funext fun x => (hf.comp (· x)).mean_comp_add_left α

/-- A uniform bound `M` on `‖f t x‖` over time bounds the averaged field at `x` by `M`. -/
theorem norm_averagedField_le {P M : ℝ} {f : ℝ → X → F} {x : X} (hM : ∀ t, ‖f t x‖ ≤ M) :
    ‖averagedField P f x‖ ≤ M := by
  rw [averagedField_def]
  exact norm_mean_le_of_forall_norm_le hM

/-- If `f t` is `K`-Lipschitz for every time `t` and each `t ↦ f t x` is integrable over the
period interval, then the averaged field is `K`-Lipschitz. -/
theorem lipschitzWith_averagedField [PseudoMetricSpace X] {P : ℝ} {K : ℝ≥0} {f : ℝ → X → F}
    (hf : ∀ t, LipschitzWith K (f t))
    (hint : ∀ x, IntervalIntegrable (fun t => f t x) volume 0 P) :
    LipschitzWith K (averagedField P f) :=
  lipschitzWith_mean hf hint

/-- If each `f t` has state derivative `Df t x` everywhere with `‖Df t x‖ ≤ L`, and each
`t ↦ f t x` is integrable over the period interval, then the averaged field is `L`-Lipschitz. -/
theorem lipschitzWith_averagedField_of_hasFDerivAt {P : ℝ} {L : ℝ≥0} {f : ℝ → E → F}
    {Df : ℝ → E → E →L[ℝ] F} (hint : ∀ x, IntervalIntegrable (fun t => f t x) volume 0 P)
    (hderiv : ∀ t x, HasFDerivAt (f t) (Df t x) x) (hbound : ∀ t x, ‖Df t x‖ ≤ L) :
    LipschitzWith L (averagedField P f) := by
  refine lipschitzWith_averagedField (fun t => ?_) hint
  rw [← lipschitzOnWith_univ]
  exact convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ => (hderiv t x).hasFDerivWithinAt) fun x _ => mod_cast hbound t x

/-- Differentiation under the period mean. Suppose that `t ↦ f t y` is a.e. strongly measurable
on the period interval for `y` near `x` and integrable over it for `y = x`, that `t ↦ Df t x` is
a.e. strongly measurable there, and that on a neighbourhood `s` of `x`, for times `t` in the period
interval, `f t` has state derivative `Df t y` at `y` with `‖Df t y‖ ≤ C`. Then the averaged field
has derivative `averagedField P Df x` at `x`: the state derivative of the averaged field is the
averaged state derivative. -/
theorem hasFDerivAt_averagedField {P C : ℝ} {f : ℝ → E → F} {Df : ℝ → E → E →L[ℝ] F} {x : E}
    {s : Set E} (hs : s ∈ 𝓝 x)
    (hmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t => f t y) (volume.restrict (Ι 0 P)))
    (hint : IntervalIntegrable (fun t => f t x) volume 0 P)
    (hDf : AEStronglyMeasurable (fun t => Df t x) (volume.restrict (Ι 0 P)))
    (hderiv : ∀ t ∈ Ι 0 P, ∀ y ∈ s, HasFDerivAt (f t) (Df t y) y)
    (hbound : ∀ t ∈ Ι 0 P, ∀ y ∈ s, ‖Df t y‖ ≤ C) :
    HasFDerivAt (averagedField P f) (averagedField P Df x) x := by
  have h := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => f t y) (F' := fun y t => Df t y) (bound := fun _ => C) hs hmeas hint hDf
    (Eventually.of_forall hbound)
    intervalIntegrable_const (Eventually.of_forall hderiv)
  rw [averagedField_eq_smul_integral]
  convert h.const_smul P⁻¹ using 1
  exact funext fun y => averagedField_eq_smul_integral P f y

/-- Averaging preserves joint continuity: if `f` is jointly continuous in time and state, then
the averaged field is continuous. Applied to a jointly continuous state derivative `Df`, this is
the continuity of the averaged state derivative `averagedField P Df`. -/
theorem continuous_averagedField [TopologicalSpace X] {P : ℝ} {f : ℝ → X → F}
    (hf : Continuous (Function.uncurry f)) : Continuous (averagedField P f) := by
  have h : Continuous fun x => ∫ t in 0..P, f t x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => f t x) (hf.comp continuous_swap) 0 P
  convert h.const_smul P⁻¹ using 1
  exact funext fun x => averagedField_eq_smul_integral P f x

/-- Differentiation under the period mean, for a jointly continuous state derivative. If each
`t ↦ f t x` is integrable over the period interval and `f t` has state derivative `Df t x`
everywhere, with `Df` jointly continuous in time and state, then the averaged field has derivative
`averagedField P Df x` at `x`. No bound on `Df` is required. -/
theorem hasFDerivAt_averagedField_of_continuous {P : ℝ} {f : ℝ → E → F} {Df : ℝ → E → E →L[ℝ] F}
    (hint : ∀ x, IntervalIntegrable (fun t => f t x) volume 0 P)
    (hderiv : ∀ t x, HasFDerivAt (f t) (Df t x) x) (hDf : Continuous (Function.uncurry Df))
    (x : E) : HasFDerivAt (averagedField P f) (averagedField P Df x) x := by
  -- `Df` is bounded on `[[0, P]] × {x}` by compactness, hence on `[[0, P]] × s` for a
  -- neighbourhood `s` of `x`, by the tube lemma.
  obtain ⟨C, hs⟩ := isCompact_uIcc.exists_eventually_norm_le (W := univ)
    (F := fun z : E × ℝ => Df z.2 z.1) isOpen_univ
    (fun t _ => (hDf.comp continuous_swap).continuousAt) (fun _ _ => mem_univ _)
  exact hasFDerivAt_averagedField hs
    (Eventually.of_forall fun y => (hint y).aestronglyMeasurable_restrict_uIoc) (hint x)
    (hDf.uncurry_right x).aestronglyMeasurable
    (fun t _ y _ => hderiv t y) fun t ht y hy => (hy t (uIoc_subset_uIcc ht)).2

/-- If each `t ↦ f t x` is integrable over the period interval and `f t` has state derivative
`Df t x` everywhere, with `Df` jointly continuous in time and state, then the averaged field is
continuously differentiable, with derivative `averagedField P Df` by
`PeriodicAveraging.hasFDerivAt_averagedField_of_continuous`. No bound on `Df` is required. -/
theorem contDiff_averagedField {P : ℝ} {f : ℝ → E → F} {Df : ℝ → E → E →L[ℝ] F}
    (hint : ∀ x, IntervalIntegrable (fun t => f t x) volume 0 P)
    (hderiv : ∀ t x, HasFDerivAt (f t) (Df t x) x) (hDf : Continuous (Function.uncurry Df)) :
    ContDiff ℝ 1 (averagedField P f) :=
  contDiff_one_iff_hasFDerivAt.2
    ⟨averagedField P Df, continuous_averagedField hDf,
      hasFDerivAt_averagedField_of_continuous hint hderiv hDf⟩

end TauCeti.PeriodicAveraging

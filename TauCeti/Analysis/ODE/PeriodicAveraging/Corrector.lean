/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Uncurry
public import TauCeti.Analysis.ODE.PeriodicAveraging.AveragedField
public import TauCeti.Analysis.ODE.PeriodicAveraging.Primitive
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Topology.Algebra.Monoid

/-!
# The periodic corrector

For a time-dependent field `f : ℝ → X → F`, `PeriodicAveraging.corrector P f` is the primitive in
time, vanishing at time zero, of the oscillatory part `f τ x - averagedField P f x`. It solves the
homological equation of first-order averaging, and `z + ε • corrector P f (t / ε) z` is the
near-identity change of position that turns a solution of the averaged equation into an approximate
solution of the fast equation `x′ = f (t / ε) x`.

## Main results

* `PeriodicAveraging.hasDerivAt_corrector`: the time derivative is `f τ x - averagedField P f x`.
* `PeriodicAveraging.hasFDerivAt_corrector`: the state derivative is `corrector P Df τ x`, the
  corrector of the state derivative `Df` of `f`. Facts about correctors therefore apply to state
  derivatives of correctors as well.
* `PeriodicAveraging.corrector_periodic` and `PeriodicAveraging.norm_corrector_le`: the corrector of
  a `P`-periodic field bounded by `M` is `P`-periodic and bounded by `2 * P * M`.
* `PeriodicAveraging.norm_corrector_le_of_hasFDerivAt`: the state derivative `corrector P Df` of the
  corrector is bounded by `2 * P * L` if `Df` is bounded by `L`.
* `Function.Periodic.hasDerivAt_corrector_comp_add_left`,
  `PeriodicAveraging.hasFDerivAt_corrector_comp_add_left`,
  `PeriodicAveraging.norm_corrector_comp_add_left_le` and
  `PeriodicAveraging.norm_corrector_comp_add_left_le_of_hasFDerivAt`: the same derivatives and
  bounds for the corrector of the field `s ↦ f (α + s)` started at a phase `α`. No factor is lost in
  the bounds, and the time derivative still subtracts the averaged field of `f` itself.
* `PeriodicAveraging.continuous_corrector`: the corrector of a jointly continuous field is jointly
  continuous.
* `PeriodicAveraging.hasStrictFDerivAt_corrector`: joint strict differentiability in time and state.

## References

* J. A. Sanders, F. Verhulst and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  second edition, Springer, 2007, §2.8 (Lemma 2.8.4).
-/

public section

open MeasureTheory

namespace TauCeti.PeriodicAveraging

variable {X E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The corrector of a time-dependent field `f`: at a fixed state `x`, it is the oriented integral
from `0` to `τ` of the oscillatory part `s ↦ f s x - averagedField P f x`. Neither periodicity of
`f` nor positivity of `P` is required. -/
noncomputable def corrector (P : ℝ) (f : ℝ → X → F) (τ : ℝ) (x : X) : F :=
  primitive P (fun s => f s x) τ

/-- The corrector at state `x` is the mean-subtracted primitive of `s ↦ f s x`. -/
theorem corrector_def (P : ℝ) (f : ℝ → X → F) (τ : ℝ) (x : X) :
    corrector P f τ x = primitive P (fun s => f s x) τ := by
  rfl

/-- The corrector is the oriented integral of the oscillatory part of the field. -/
theorem corrector_eq_integral (P : ℝ) (f : ℝ → X → F) (τ : ℝ) (x : X) :
    corrector P f τ x = ∫ s in 0..τ, f s x - averagedField P f x := by
  rw [corrector_def, primitive_def, averagedField_def]

/-- The corrector vanishes at time zero. -/
@[simp]
theorem corrector_zero (P : ℝ) (f : ℝ → X → F) (x : X) : corrector P f 0 x = 0 := by
  rw [corrector_def, primitive_zero]

/-- The corrector of a time-independent field vanishes: there is no oscillatory part. -/
@[simp]
theorem corrector_const [CompleteSpace F] {P : ℝ} (hP : P ≠ 0) (g : X → F) :
    corrector P (fun _ => g) = 0 := by
  funext τ x
  simp [corrector_eq_integral, averagedField_const hP]

/-- The corrector of a `P`-periodic field that is integrable in time over one period is
`P`-periodic. -/
theorem corrector_periodic {P : ℝ} {f : ℝ → X → F} (hp : Function.Periodic f P)
    (hint : ∀ x, IntervalIntegrable (fun s => f s x) volume 0 P) :
    Function.Periodic (corrector P f) P := fun τ => funext fun x => by
  simp only [corrector_def]
  exact primitive_periodic (hp.comp (· x)) (hint x) τ

/-- If `f` is `P`-periodic in time and, at the state `x`, integrable over a positive period and
bounded by `M`, then the corrector at `x` is bounded by `2 * P * M` at every time. -/
theorem norm_corrector_le {P M : ℝ} (hP : 0 < P) {f : ℝ → X → F} (hp : Function.Periodic f P)
    {x : X} (hint : IntervalIntegrable (fun s => f s x) volume 0 P) (hM : ∀ s, ‖f s x‖ ≤ M)
    (τ : ℝ) : ‖corrector P f τ x‖ ≤ 2 * P * M := by
  rw [corrector_def]
  exact norm_primitive_le hP (hp.comp (· x)) hint hM τ

/-- If `f` is `P`-periodic in time with state derivative `Df`, and at the state `x` the derivative
`Df` is integrable over a positive period and bounded by `L`, then `corrector P Df`, the state
derivative of the corrector of `f`, is bounded at `x` by `2 * P * L` at every time. -/
theorem norm_corrector_le_of_hasFDerivAt {P L : ℝ} (hP : 0 < P) {f : ℝ → E → F}
    {Df : ℝ → E → E →L[ℝ] F} (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) {x : E}
    (hint : IntervalIntegrable (fun s => Df s x) volume 0 P) (hL : ∀ s, ‖Df s x‖ ≤ L) (τ : ℝ) :
    ‖corrector P Df τ x‖ ≤ 2 * P * L :=
  norm_corrector_le hP (hp.of_hasFDerivAt hderiv) hint hL τ

/-- If `f` is `P`-periodic in time and, at the state `x`, integrable over a positive period and
bounded by `M`, then the corrector at `x` of the field started at any phase `α` is bounded by
`2 * P * M` at every time. -/
theorem norm_corrector_comp_add_left_le {P M : ℝ} (hP : 0 < P) {f : ℝ → X → F}
    (hp : Function.Periodic f P) {x : X} (hint : IntervalIntegrable (fun s => f s x) volume 0 P)
    (hM : ∀ s, ‖f s x‖ ≤ M) (α τ : ℝ) : ‖corrector P (fun s => f (α + s)) τ x‖ ≤ 2 * P * M := by
  have h := ((hp.comp (· x)).intervalIntegrable₀ hP.ne' hint α (α + P)).comp_add_left α
  rw [sub_self, add_sub_cancel_left] at h
  exact norm_corrector_le hP (hp.const_add α) h (fun s => hM (α + s)) τ

/-- If `f` is `P`-periodic in time with state derivative `Df`, and at the state `x` the derivative
`Df` is integrable over a positive period and bounded by `L`, then the state derivative of the
corrector of the field started at any phase `α` is bounded at `x` by `2 * P * L` at every time. -/
theorem norm_corrector_comp_add_left_le_of_hasFDerivAt {P L : ℝ} (hP : 0 < P) {f : ℝ → E → F}
    {Df : ℝ → E → E →L[ℝ] F} (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) {x : E}
    (hint : IntervalIntegrable (fun s => Df s x) volume 0 P) (hL : ∀ s, ‖Df s x‖ ≤ L) (α τ : ℝ) :
    ‖corrector P (fun s => Df (α + s)) τ x‖ ≤ 2 * P * L :=
  norm_corrector_comp_add_left_le hP (hp.of_hasFDerivAt hderiv) hint hL α τ

/-- If `f` is continuous in time at the state `x`, the corrector there has time derivative
`f τ x - averagedField P f x`. -/
theorem hasDerivAt_corrector [CompleteSpace F] (P : ℝ) {f : ℝ → X → F} {x : X}
    (hf : Continuous fun s => f s x) (τ : ℝ) :
    HasDerivAt (corrector P f · x) (f τ x - averagedField P f x) τ := by
  simpa only [corrector_def, averagedField_def] using hasDerivAt_primitive P hf τ

/-- A phase shift does not change the average of a periodic field, so the corrector of the field
`s ↦ f (α + s)` started at the phase `α` has time derivative `f (α + τ) x - averagedField P f x`
at every state `x` where `f` is continuous in time. -/
theorem _root_.Function.Periodic.hasDerivAt_corrector_comp_add_left [CompleteSpace F] {P : ℝ}
    {f : ℝ → X → F} (hp : Function.Periodic f P) {x : X} (hf : Continuous fun s => f s x)
    (α τ : ℝ) :
    HasDerivAt (corrector P (fun s => f (α + s)) · x) (f (α + τ) x - averagedField P f x) τ := by
  rw [← hp.averagedField_comp_add_left α]
  exact hasDerivAt_corrector P (hf.comp (continuous_const.add continuous_id)) τ

/-- The corrector at time `τ` compares the averages of the field over `τ` and over `P`. -/
private theorem corrector_eq_smul_averagedField_sub {P τ : ℝ} {f : ℝ → X → F} {x : X}
    (hint : IntervalIntegrable (fun s => f s x) volume 0 τ) :
    corrector P f τ x = τ • (averagedField τ f x - averagedField P f x) := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · simp
  by_cases hF : CompleteSpace F
  swap
  · simp [corrector_eq_integral, averagedField_def, mean_of_not_completeSpace hF,
      intervalIntegral.intervalIntegral_eq_integral_uIoc, integral_of_not_completeSpace hF]
  rw [corrector_eq_integral, intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, integral_eq_smul_mean hτ, ← averagedField_def,
    smul_sub]

/-- If `f` is integrable in time on bounded intervals from `0` and has a jointly continuous state
derivative `Df`, the state derivative of its corrector is the corrector of `Df`. -/
theorem hasFDerivAt_corrector (P : ℝ) {f : ℝ → E → F} {Df : ℝ → E → E →L[ℝ] F}
    (hint : ∀ x τ, IntervalIntegrable (fun s => f s x) volume 0 τ)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (τ : ℝ) (x : E) : HasFDerivAt (corrector P f τ) (corrector P Df τ x) x := by
  rw [corrector_eq_smul_averagedField_sub ((hDf.uncurry_right x).intervalIntegrable 0 τ)]
  have h (Q : ℝ) := hasFDerivAt_averagedField_of_continuous (fun y => hint y Q) hderiv hDf x
  exact (((h τ).sub (h P)).const_smul τ).congr_of_eventuallyEq <|
    .of_forall fun y => corrector_eq_smul_averagedField_sub (hint y τ)

/-- If `f` is integrable in time on bounded intervals from the phase `α` and has a jointly
continuous state derivative `Df`, the state derivative of the corrector of the field
`s ↦ f (α + s)` is the corrector of `s ↦ Df (α + s)`. -/
theorem hasFDerivAt_corrector_comp_add_left (P : ℝ) {f : ℝ → E → F} {Df : ℝ → E → E →L[ℝ] F}
    {α : ℝ} (hint : ∀ x τ, IntervalIntegrable (fun s => f s x) volume α τ)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (τ : ℝ) (x : E) :
    HasFDerivAt (corrector P (fun s => f (α + s)) τ) (corrector P (fun s => Df (α + s)) τ x) x := by
  refine hasFDerivAt_corrector P (fun y s => ?_) (fun s => hderiv (α + s))
    (hDf.uncurry_comp_add_left α) τ x
  have h := (hint y (α + s)).comp_add_left α
  rwa [sub_self, add_sub_cancel_left] at h

/-- The corrector of a jointly continuous field is jointly continuous. -/
theorem continuous_corrector [TopologicalSpace X] (P : ℝ) {f : ℝ → X → F}
    (hf : Continuous (Function.uncurry f)) : Continuous (Function.uncurry (corrector P f)) := by
  have hg : Continuous fun p : (ℝ × X) × ℝ => f p.2 p.1.2 - averagedField P f p.1.2 :=
    (hf.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).sub
      ((continuous_averagedField hf).comp (continuous_snd.comp continuous_fst))
  have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
    (a₀ := 0) (f := fun (p : ℝ × X) s => f s p.2 - averagedField P f p.2) hg continuous_fst
  exact h.congr fun p => (corrector_eq_integral P f p.1 p.2).symm

/-- Joint strict differentiability of the corrector of a jointly continuous field `f` with jointly
continuous state derivative `Df`: at `(τ, x)`, the derivative is
`(s, v) ↦ s • (f τ x - averagedField P f x) + corrector P Df τ x v`. -/
theorem hasStrictFDerivAt_corrector [CompleteSpace F] (P : ℝ) {f : ℝ → E → F}
    {Df : ℝ → E → E →L[ℝ] F} (hf : Continuous (Function.uncurry f))
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (p : ℝ × E) :
    HasStrictFDerivAt (Function.uncurry (corrector P f))
      ((ContinuousLinearMap.toSpanSingleton ℝ (f p.1 p.2 - averagedField P f p.2)).coprod
        (corrector P Df p.1 p.2)) p :=
  hasStrictFDerivAt_uncurry_of_hasDerivAt_of_hasFDerivAt
    (g := fun τ x => f τ x - averagedField P f x)
    (.of_forall fun q => hasDerivAt_corrector P (hf.uncurry_right q.2) q.1)
    (.of_forall fun q => hasFDerivAt_corrector P
      (fun x τ => (hf.uncurry_right x).intervalIntegrable 0 τ) hderiv hDf q.1 q.2)
    (hf.sub ((continuous_averagedField hf).comp continuous_snd)).continuousAt
    (continuous_corrector P hDf).continuousAt

end TauCeti.PeriodicAveraging

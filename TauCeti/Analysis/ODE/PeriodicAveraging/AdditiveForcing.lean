/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.PeriodicAveraging.Comparison
import TauCeti.Analysis.Calculus.Deriv.AffineProfile

/-!
# Averaging with large periodic additive forcing

Consider the equation `θ′ = f (α + ω * t) θ + ω • g (α + ω * t)` on a real Banach space, where `f`
is `P`-periodic in time and `g` is a `P`-periodic function of time alone. The forcing is as large
as the frequency `ω`, so the averaging theorem for bounded fields does not apply to it directly.
If `g` has mean zero it has a periodic primitive `G`, and the substitution
`φ t = θ t - G (α + ω * t)` removes the forcing exactly: `φ` solves `φ′ = F (α + ω * t) φ` for the
*transformed field* `F τ x = f τ (x + G τ)`. This field has the same period as `f` and the same
bounds on itself and on its state derivative, so first-order averaging applies to it with
`ε = ω⁻¹`. Hence `θ t` stays within `O(ω⁻¹)` of `z t + G (α + ω * t)`, where `z` solves the averaged
equation `z′ = averagedField P F z`. The displacement `G` is not small. It enters the averaged
equation, whose field is in general different from `averagedField P f`.

## Main definitions

* `PeriodicAveraging.transformedField f G`: the field `τ, x ↦ f τ (x + G τ)`.

## Main results

* `PeriodicAveraging.isIntegralCurveOn_transformedField_iff`: the substitution. For every real `ω`,
  a curve `θ` solves the forced equation if and only if `t ↦ θ t - G (α + ω * t)` solves the
  equation of the transformed field.
* `PeriodicAveraging.norm_sub_add_le_mul_add_gronwallBound_of_transformedField` and
  `PeriodicAveraging.norm_sub_add_le_mul_exp_add_mul_of_transformedField`: the comparison of `θ t`
  with `z t + G (α + ω * t)` when `z 0` is within `δ` of `θ 0 - G α`, with a Grönwall bound and
  with an explicit bound.
* `PeriodicAveraging.norm_sub_add_le_mul_of_transformedField`: the bound
  `ω⁻¹ * (2 * P * M + 4 * P * L * M * H * exp (L * H))` for `z 0 = θ 0 - G α` and `|t| ≤ H`.
* `PeriodicAveraging.norm_sub_add_centeredPrimitive_le_mul`: **averaging with large additive
  forcing**, the same bound for a continuous periodic `g` of mean zero and its centered primitive.
* `PeriodicAveraging.norm_sub_add_le_mul_of_transformedField_add_const`: a constant drift `d` added
  to `f` is added to the averaged field, and replaces `M` by `M + ‖d‖` in the bound. By
  `PeriodicAveraging.isIntegralCurveOn_smul_add_inv_smul_iff`, such a drift arises from the forcing
  `ω • (g + ω⁻¹ • d)`.
* `PeriodicAveraging.isBigO_sub_add_of_transformedField`: the resulting `O(ω⁻¹)` statement as
  `ω → ∞`, uniform over families of phases, initial values and bounded drifts.

## References

* J. A. Sanders, F. Verhulst and J. Murdock, *Averaging Methods in Nonlinear Dynamical Systems*,
  second edition, Springer, 2007, §2.8, for the averaging theorem applied to the transformed field.
* B. J. Walker, K. Ishimoto, E. A. Gaffney, C. Moreau and M. P. Dalwadi, *Effects of rapid yawing on
  simple swimmer models and planar Jeffery's orbits*, Physical Review Fluids 7, 023101 (2022), for
  swimmers with rapidly oscillating orientation, a motivating application.
-/

public section

open Asymptotics Filter MeasureTheory Set Real
open scoped NNReal Topology

namespace TauCeti.PeriodicAveraging

/-! ### The transformed field -/

section TransformedField

variable {X Y : Type*}

/-- The transformed field of a time-dependent field `f` along a displacement `G`: its value at time
`τ` and state `x` is `f τ (x + G τ)`. -/
def transformedField [Add X] (f : ℝ → X → Y) (G : ℝ → X) (τ : ℝ) (x : X) : Y :=
  f τ (x + G τ)

/-- The transformed field at `τ` and `x` is `f τ (x + G τ)`. -/
@[simp]
theorem transformedField_apply [Add X] (f : ℝ → X → Y) (G : ℝ → X) (τ : ℝ) (x : X) :
    transformedField f G τ x = f τ (x + G τ) := by
  rfl

/-- A zero displacement does not change the field. -/
@[simp]
theorem transformedField_zero [AddZeroClass X] (f : ℝ → X → Y) : transformedField f 0 = f := by
  funext τ x
  rw [transformedField_apply, Pi.zero_apply, add_zero]

/-- A `P`-periodic displacement of a `P`-periodic field gives a `P`-periodic field. -/
theorem _root_.Function.Periodic.transformedField [Add X] {P : ℝ} {f : ℝ → X → Y} {G : ℝ → X}
    (hf : Function.Periodic f P) (hG : Function.Periodic G P) :
    Function.Periodic (transformedField f G) P := fun τ => by
  funext x
  rw [transformedField_apply, transformedField_apply, hf τ, hG τ]

/-- A continuous displacement of a jointly continuous field gives a jointly continuous field. -/
theorem _root_.Continuous.uncurry_transformedField [Add X] [TopologicalSpace X] [ContinuousAdd X]
    [TopologicalSpace Y] {f : ℝ → X → Y} {G : ℝ → X} (hf : Continuous (Function.uncurry f))
    (hG : Continuous G) : Continuous (Function.uncurry (transformedField f G)) := by
  simpa only [Function.comp_def, Function.uncurry_def, transformedField_apply] using
    hf.comp (continuous_fst.prodMk (continuous_snd.fun_add (hG.comp continuous_fst)))

/-- The transformed field has the same Lipschitz constant in the state as the field. -/
theorem lipschitzWith_transformedField [SeminormedAddCommGroup X] [PseudoMetricSpace Y] {L : ℝ≥0}
    {f : ℝ → X → Y} {τ : ℝ} (hf : LipschitzWith L (f τ)) (G : ℝ → X) :
    LipschitzWith L (transformedField f G τ) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [transformedField_apply, dist_add_right] using hf.dist_le_mul (x + G τ) (y + G τ)

/-- The state derivative of the transformed field is the transformed state derivative. -/
theorem hasFDerivAt_transformedField {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F}
    {Df : ℝ → E → E →L[ℝ] F} {G : ℝ → E} {τ : ℝ} {x : E}
    (hf : HasFDerivAt (f τ) (Df τ (x + G τ)) (x + G τ)) :
    HasFDerivAt (transformedField f G τ) (transformedField Df G τ x) x := by
  rw [transformedField_apply, funext (transformedField_apply f G τ)]
  exact (hasFDerivAt_comp_add_right (G τ)).2 hf

end TransformedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {g G : ℝ → E}

/-! ### Removing the forcing -/

/-- **Removal of additive forcing.** Let `G` be a primitive of `g`. For every real `ω` and every
phase `α`, a curve `θ` solves the forced equation `θ′ = f (α + ω * t) θ + ω • g (α + ω * t)` on `s`
if and only if `t ↦ θ t - G (α + ω * t)` solves the equation of the transformed field on `s`. -/
theorem isIntegralCurveOn_transformedField_iff (hG : ∀ τ, HasDerivAt G (g τ) τ) (α ω : ℝ)
    {θ : ℝ → E} {s : Set ℝ} :
    IsIntegralCurveOn (fun t => θ t - G (α + ω * t))
        (fun t => transformedField f G (α + ω * t)) s ↔
      IsIntegralCurveOn θ (fun t x => f (α + ω * t) x + ω • g (α + ω * t)) s := by
  have hGω (t : ℝ) : HasDerivWithinAt (fun t => G (α + ω * t)) (ω • g (α + ω * t)) s t :=
    (hG _).comp_const_add_mul.hasDerivWithinAt
  refine forall₂_congr fun t _ => ?_
  simp only [transformedField_apply, sub_add_cancel]
  exact ⟨fun h => by simpa using h.fun_add (hGω t), fun h => by simpa using h.fun_sub (hGω t)⟩

/-- For `ω ≠ 0`, the forcing `ω • (g + ω⁻¹ • d)` is the forcing `ω • g` together with the constant
drift `d`. -/
theorem isIntegralCurveOn_smul_add_inv_smul_iff {ω : ℝ} (hω : ω ≠ 0) (α : ℝ) (d : E)
    {θ : ℝ → E} {s : Set ℝ} :
    IsIntegralCurveOn θ
        (fun t x => f (α + ω * t) x + ω • (g (α + ω * t) + ω⁻¹ • d)) s ↔
      IsIntegralCurveOn θ (fun t x => f (α + ω * t) x + d + ω • g (α + ω * t)) s := by
  simp only [smul_add, smul_inv_smul₀ hω, add_right_comm, ← add_assoc]

/-! ### Reconstruction bounds -/

variable [CompleteSpace E] {P M : ℝ} {L : ℝ≥0} {Df : ℝ → E → E →L[ℝ] E}

/-- **Comparison for large additive forcing.** Let `f` be jointly continuous and `P`-periodic in
time, with `‖f‖ ≤ M` and a jointly continuous state derivative `Df` with `‖Df‖ ≤ L`, and let `G` be
a `P`-periodic primitive of `g`. On an interval `[a, b]` containing `0`, let `θ` solve
`θ′ = f (α + ω * t) θ + ω • g (α + ω * t)` and let `z` solve the averaged equation of the
transformed field, with `z 0` within `δ` of `θ 0 - G α`. Then `θ t` is within
`2 * ω⁻¹ * P * M + gronwallBound δ L (4 * ω⁻¹ * P * L * M) |t|` of `z t + G (α + ω * t)` on
`[a, b]`, for every `ω > 0` and every phase `α`. -/
theorem norm_sub_add_le_mul_add_gronwallBound_of_transformedField (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L)
    (hG : ∀ τ, HasDerivAt G (g τ) τ) (hGp : Function.Periodic G P) {α ω a b δ : ℝ} (hω : 0 < ω)
    (h₀ : 0 ∈ Icc a b) {θ z : ℝ → E}
    (hθ : IsIntegralCurveOn θ (fun t x => f (α + ω * t) x + ω • g (α + ω * t)) (Icc a b))
    (hz : IsIntegralCurveOn z (fun _ => averagedField P (transformedField f G)) (Icc a b))
    (hδ : ‖θ 0 - G α - z 0‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖θ t - (z t + G (α + ω * t))‖ ≤
      2 * ω⁻¹ * P * M + gronwallBound δ L (4 * ω⁻¹ * P * L * M) |t| := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun τ => (hG τ).continuousAt
  have hφ := (isIntegralCurveOn_transformedField_iff hG α ω).2 hθ
  rw [add_comm (z t), ← sub_sub]
  exact norm_sub_le_mul_add_gronwallBound_of_averagedField
    (x := fun t => θ t - G (α + ω * t)) hP (hf.uncurry_transformedField hGc)
    (hp.transformedField hGp) (fun τ x => hasFDerivAt_transformedField (hderiv τ (x + G τ)))
    (hDf.uncurry_transformedField hGc)
    (fun τ x => by simpa only [transformedField_apply] using hM τ (x + G τ))
    (fun τ x => by simpa only [transformedField_apply] using hL τ (x + G τ))
    (inv_pos.2 hω) h₀ (by simpa only [div_inv_eq_mul, mul_comm _ ω] using hφ) hz
    (by simpa using hδ) ht

/-- **Explicit reconstruction bound with initial mismatch.** Under the hypotheses of
`PeriodicAveraging.norm_sub_add_le_mul_add_gronwallBound_of_transformedField`, for `|t| ≤ H`, the
distance from `θ t` to `z t + G (α + ω * t)` is at most
`δ * exp (L * H) + ω⁻¹ * (2 * P * M + 4 * P * L * M * H * exp (L * H))`. -/
theorem norm_sub_add_le_mul_exp_add_mul_of_transformedField (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L)
    (hG : ∀ τ, HasDerivAt G (g τ) τ) (hGp : Function.Periodic G P) {α ω a b δ H : ℝ} (hω : 0 < ω)
    (h₀ : 0 ∈ Icc a b) {θ z : ℝ → E}
    (hθ : IsIntegralCurveOn θ (fun t x => f (α + ω * t) x + ω • g (α + ω * t)) (Icc a b))
    (hz : IsIntegralCurveOn z (fun _ => averagedField P (transformedField f G)) (Icc a b))
    (hδ : ‖θ 0 - G α - z 0‖ ≤ δ) {t : ℝ} (ht : t ∈ Icc a b) (htH : |t| ≤ H) :
    ‖θ t - (z t + G (α + ω * t))‖ ≤
      δ * exp (L * H) + ω⁻¹ * (2 * P * M + 4 * P * L * M * H * exp (L * H)) := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hg := gronwallBound_le_mul_exp_add_mul_exp (ε := 4 * ω⁻¹ * P * L * M)
    ((norm_nonneg _).trans hδ) L.coe_nonneg (by positivity) htH
  have h := norm_sub_add_le_mul_add_gronwallBound_of_transformedField hP hf hp hderiv hDf hM hL hG
    hGp hω h₀ hθ hz hδ ht
  linarith

/-- **Reconstruction bound.** Let `f` be jointly continuous and `P`-periodic in time, with
`‖f‖ ≤ M` and a jointly continuous state derivative `Df` with `‖Df‖ ≤ L`, and let `G` be a
`P`-periodic primitive of `g`. On an interval `[a, b]` containing `0`, let `θ` solve
`θ′ = f (α + ω * t) θ + ω • g (α + ω * t)` and let `z` solve the averaged equation of the
transformed field with `z 0 = θ 0 - G α`. Then `θ t` is within
`ω⁻¹ * (2 * P * M + 4 * P * L * M * H * exp (L * H))` of `z t + G (α + ω * t)` for `t ∈ [a, b]` with
`|t| ≤ H`. The constant is independent of `ω > 0`, of the forcing, of the phase `α` and of the
initial value. -/
theorem norm_sub_add_le_mul_of_transformedField (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L)
    (hG : ∀ τ, HasDerivAt G (g τ) τ) (hGp : Function.Periodic G P) {α ω a b H : ℝ} (hω : 0 < ω)
    (h₀ : 0 ∈ Icc a b) {θ z : ℝ → E}
    (hθ : IsIntegralCurveOn θ (fun t x => f (α + ω * t) x + ω • g (α + ω * t)) (Icc a b))
    (hz : IsIntegralCurveOn z (fun _ => averagedField P (transformedField f G)) (Icc a b))
    (hz₀ : z 0 = θ 0 - G α) {t : ℝ} (ht : t ∈ Icc a b) (htH : |t| ≤ H) :
    ‖θ t - (z t + G (α + ω * t))‖ ≤
      ω⁻¹ * (2 * P * M + 4 * P * L * M * H * exp (L * H)) := by
  simpa using norm_sub_add_le_mul_exp_add_mul_of_transformedField hP hf hp hderiv hDf hM hL hG hGp
    hω h₀ hθ hz (δ := 0) (by rw [hz₀, sub_self, norm_zero]) ht htH

/-- **Averaging with large periodic additive forcing.** Let `f` be jointly continuous and
`P`-periodic in time, with `‖f‖ ≤ M` and a jointly continuous state derivative `Df` with
`‖Df‖ ≤ L`, and let `g` be continuous and `P`-periodic with mean zero and centered primitive `G`. On
an interval `[a, b]` containing `0`, let `θ` solve
`θ′ = f (α + ω * t) θ + ω • g (α + ω * t)` and let `z` solve the averaged equation of
`τ, x ↦ f τ (x + G τ)` with `z 0 = θ 0 - G α`. Then `θ t` is within
`ω⁻¹ * (2 * P * M + 4 * P * L * M * H * exp (L * H))` of `z t + G (α + ω * t)` for `t ∈ [a, b]` with
`|t| ≤ H`. -/
theorem norm_sub_add_centeredPrimitive_le_mul (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L)
    (hg : Continuous g) (hgp : Function.Periodic g P) (hg₀ : mean P g = 0) {α ω a b H : ℝ}
    (hω : 0 < ω) (h₀ : 0 ∈ Icc a b) {θ z : ℝ → E}
    (hθ : IsIntegralCurveOn θ (fun t x => f (α + ω * t) x + ω • g (α + ω * t)) (Icc a b))
    (hz : IsIntegralCurveOn z
      (fun _ => averagedField P (transformedField f (centeredPrimitive P g))) (Icc a b))
    (hz₀ : z 0 = θ 0 - centeredPrimitive P g α) {t : ℝ} (ht : t ∈ Icc a b) (htH : |t| ≤ H) :
    ‖θ t - (z t + centeredPrimitive P g (α + ω * t))‖ ≤
      ω⁻¹ * (2 * P * M + 4 * P * L * M * H * exp (L * H)) :=
  norm_sub_add_le_mul_of_transformedField hP hf hp hderiv hDf hM hL
    (fun τ => by simpa [hg₀] using hasDerivAt_centeredPrimitive P hg τ)
    (centeredPrimitive_periodic hgp (hg.intervalIntegrable 0 P)) hω h₀ hθ hz hz₀ ht htH

/-- **Reconstruction bound with constant drift.** Under the hypotheses of
`PeriodicAveraging.norm_sub_add_le_mul_of_transformedField` on `f` and `G`, let `θ` solve
`θ′ = f (α + ω * t) θ + d + ω • g (α + ω * t)` with a constant drift `d`, and let `z` solve the
averaged equation of the transformed field with the same drift, with `z 0 = θ 0 - G α`. Then the
bound holds with `M + ‖d‖` in place of `M`. -/
theorem norm_sub_add_le_mul_of_transformedField_add_const (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L)
    (hG : ∀ τ, HasDerivAt G (g τ) τ) (hGp : Function.Periodic G P) (d : E) {α ω a b H : ℝ}
    (hω : 0 < ω) (h₀ : 0 ∈ Icc a b) {θ z : ℝ → E}
    (hθ : IsIntegralCurveOn θ (fun t x => f (α + ω * t) x + d + ω • g (α + ω * t)) (Icc a b))
    (hz : IsIntegralCurveOn z
      (fun _ x => averagedField P (transformedField f G) x + d) (Icc a b))
    (hz₀ : z 0 = θ 0 - G α) {t : ℝ} (ht : t ∈ Icc a b) (htH : |t| ≤ H) :
    ‖θ t - (z t + G (α + ω * t))‖ ≤
      ω⁻¹ * (2 * P * (M + ‖d‖) + 4 * P * L * (M + ‖d‖) * H * exp (L * H)) := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun τ => (hG τ).continuousAt
  have hint (x : E) : IntervalIntegrable (fun τ => transformedField f G τ x) volume 0 P :=
    ((hf.uncurry_transformedField hGc).uncurry_right x).intervalIntegrable 0 P
  have hadd : transformedField (fun τ x => f τ x + d) G =
      fun τ x => transformedField f G τ x + d := by
    funext τ x
    simp only [transformedField_apply]
  have havg : averagedField P (transformedField (fun τ x => f τ x + d) G) =
      fun x => averagedField P (transformedField f G) x + d := by
    rw [hadd]
    exact averagedField_add_const hP.ne' hint fun _ => d
  exact norm_sub_add_le_mul_of_transformedField (f := fun τ x => f τ x + d) hP
    (hf.add continuous_const) (fun τ => by simp only [hp τ])
    (fun τ x => (hderiv τ x).add_const d) hDf
    (fun τ x => (norm_add_le _ _).trans (add_le_add_left (hM τ x) _)) hL hG hGp hω h₀ hθ
    (by rwa [havg]) hz₀ ht htH

/-- **Uniform `O(ω⁻¹)` reconstruction.** Let `f` be jointly continuous and `P`-periodic in time,
bounded, with a bounded jointly continuous state derivative, and let `G` be a `P`-periodic primitive
of `g`. For large `ω` and every index `i`, let `θ ω i` solve
`θ′ = f (α ω i + ω * t) θ + d ω i + ω • g (α ω i + ω * t)` on `[a, b]`, which contains `0`, with
drifts `‖d ω i‖ ≤ D`, and let `z ω i` solve the averaged equation of the transformed field with the
same drift and with `z ω i 0 = θ ω i 0 - G (α ω i)`. Then
`θ ω i t - (z ω i t + G (α ω i + ω * t)) = O(ω⁻¹)` as `ω → ∞`, uniformly in `i` and in
`t ∈ [a, b]`. Indexing by phases, initial values and drifts gives uniformity in all three. -/
theorem isBigO_sub_add_of_transformedField {ι : Type*} (hP : 0 < P)
    (hf : Continuous (Function.uncurry f)) (hp : Function.Periodic f P)
    (hderiv : ∀ τ x, HasFDerivAt (f τ) (Df τ x) x) (hDf : Continuous (Function.uncurry Df))
    (hM : ∀ τ x, ‖f τ x‖ ≤ M) (hL : ∀ τ x, ‖Df τ x‖ ≤ L)
    (hG : ∀ τ, HasDerivAt G (g τ) τ) (hGp : Function.Periodic G P) {α : ℝ → ι → ℝ}
    {d : ℝ → ι → E} {D a b : ℝ} (hd : ∀ᶠ ω in atTop, ∀ i, ‖d ω i‖ ≤ D) (h₀ : 0 ∈ Icc a b)
    {θ z : ℝ → ι → ℝ → E}
    (hθ : ∀ᶠ ω in atTop, ∀ i, IsIntegralCurveOn (θ ω i)
      (fun t x => f (α ω i + ω * t) x + d ω i + ω • g (α ω i + ω * t)) (Icc a b))
    (hz : ∀ᶠ ω in atTop, ∀ i, IsIntegralCurveOn (z ω i)
      (fun _ x => averagedField P (transformedField f G) x + d ω i) (Icc a b))
    (hz₀ : ∀ᶠ ω in atTop, ∀ i, z ω i 0 = θ ω i 0 - G (α ω i)) :
    (fun p : ℝ × ι × ℝ => θ p.1 p.2.1 p.2.2 -
        (z p.1 p.2.1 p.2.2 + G (α p.1 p.2.1 + p.1 * p.2.2)))
      =O[atTop ×ˢ (⊤ ×ˢ 𝓟 (Icc a b))] fun p => p.1⁻¹ := by
  set H := max |a| |b|
  have : 0 ≤ H := (abs_nonneg a).trans (le_max_left _ _)
  refine .of_bound (2 * P * (M + D) + 4 * P * L * (M + D) * H * exp (L * H)) ?_
  have hev := hd.and (hθ.and (hz.and (hz₀.and (eventually_gt_atTop 0))))
  filter_upwards [hev.prod_mk (tendsto_snd.eventually (mem_principal_self (Icc a b)) :
    ∀ᶠ q : ι × ℝ in ⊤ ×ˢ 𝓟 (Icc a b), q.2 ∈ Icc a b)]
    with ⟨ω, i, t⟩ ⟨⟨hd, hθ, hz, hz₀, hω⟩, ht⟩
  rw [Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hω))]
  refine (norm_sub_add_le_mul_of_transformedField_add_const hP hf hp hderiv hDf hM hL hG hGp
    (d ω i) hω h₀ (hθ i) (hz i) (hz₀ i) ht (abs_le_max_abs_abs ht.1 ht.2)).trans ?_
  have := hd i
  rw [mul_comm ω⁻¹]
  gcongr

end TauCeti.PeriodicAveraging

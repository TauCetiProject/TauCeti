/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.OfLipschitz
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Dynamics.Flow.SecondOrderExpansion

/-!
# Splitting methods for the flow of a sum of Lipschitz vector fields

For two globally Lipschitz vector fields `f₁`, `f₂` on a Banach space, with flows `φ^{[1]}` and
`φ^{[2]}` (`TauCeti.flowOfLipschitz`), the flow of `f₁ + f₂` is approximated by composing the two
flows. The Lie–Trotter splitting `φ^{[2]}_t ∘ φ^{[1]}_t` has local error `O(t²)`. The Strang
splitting `φ^{[1]}_{t/2} ∘ φ^{[2]}_t ∘ φ^{[1]}_{t/2}` is symmetric: its step of length `-t`
undoes its step of length `t`. Its local error is `O(t³)` for fields that are `C²` at the point.

The local error of Lie–Trotter needs no smoothness: both sides are `y + t (f₁ + f₂) y + O(t²)`,
by the first-order expansion `TauCeti.flowOfLipschitz_sub_sub_smul_isBigO` of each flow, and the
error made by evaluating `φ^{[2]}_t - id` at `φ^{[1]}_t y` instead of at `y` is
`(exp (K₂ |t|) - 1) ‖φ^{[1]}_t y - y‖ = O(t²)`, by
`TauCeti.norm_flowOfLipschitz_sub_sub_le`.

For Strang, the expansion `TauCeti.flowOfLipschitz_sub_isBigO_norm_pow_three` of each flow, which
is uniform in the initial value, is applied along the intermediate points of the step. The `t²`
terms of the three expansions add up to `(t² / 2) (f₁ + f₂)' (f₁ + f₂)` at `y`, the `t²` term of
the flow of `f₁ + f₂`.

## Main declarations

* `TauCeti.strangStep`: the Strang splitting step `φ^{[1]}_{t/2} ∘ φ^{[2]}_t ∘ φ^{[1]}_{t/2}`.
* `TauCeti.strangStep_neg_strangStep`: the Strang splitting is symmetric.
* `TauCeti.lieTrotter_sub_flow_isBigO`: the Lie–Trotter splitting of globally Lipschitz fields
  has local error `O(t²)`.
* `TauCeti.strangStep_sub_flow_isBigO`: the Strang splitting of globally Lipschitz fields has local
  error `O(t³)` at every point where the fields are `C²`.

## References

* E. Hairer, C. Lubich, G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer Series
  in Computational Mathematics 31, Springer, 2006, Section II.5, (5.2) and (5.3), pp. 47–48.
* S. Blanes, F. Casas, A. Murua, *Splitting methods for differential equations*, Acta Numerica 33
  (2024), arXiv:2401.01722, Section 1.2, Algorithms 1.1 and 1.2.
-/

public section

open Asymptotics Filter Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f₁ f₂ : E → E} {K₁ K₂ : ℝ≥0}

/-- The Strang splitting step `φ^{[1]}_{t/2} ∘ φ^{[2]}_t ∘ φ^{[1]}_{t/2}` for the flows of two
globally Lipschitz vector fields `f₁` and `f₂`, an approximation of the flow of `f₁ + f₂`. -/
noncomputable def strangStep (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂) (t : ℝ)
    (y : E) : E :=
  flowOfLipschitz f₁ h₁ (t / 2) (flowOfLipschitz f₂ h₂ t (flowOfLipschitz f₁ h₁ (t / 2) y))

/-- The defining composition of the Strang step. -/
theorem strangStep_def (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂) (t : ℝ) (y : E) :
    strangStep h₁ h₂ t y =
      flowOfLipschitz f₁ h₁ (t / 2) (flowOfLipschitz f₂ h₂ t (flowOfLipschitz f₁ h₁ (t / 2) y)) :=
  (rfl)

/-- The Strang step of length `0` is the identity. -/
@[simp]
theorem strangStep_zero (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂) (y : E) :
    strangStep h₁ h₂ 0 y = y := by
  simp [strangStep]

/-- **The Strang splitting is symmetric**: its step of length `-t` undoes its step of length
`t`. -/
theorem strangStep_neg_strangStep (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂)
    (t : ℝ) (y : E) : strangStep h₁ h₂ (-t) (strangStep h₁ h₂ t y) = y := by
  simp only [strangStep, neg_div, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- **The local error of the Lie–Trotter splitting.** For globally Lipschitz vector fields `f₁`
and `f₂`, the Lie–Trotter splitting `φ^{[2]}_t ∘ φ^{[1]}_t` differs from the flow of `f₁ + f₂`
by `O(t²)` as `t → 0`; no smoothness is needed. -/
theorem lieTrotter_sub_flow_isBigO (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂)
    (y : E) :
    (fun t ↦ flowOfLipschitz f₂ h₂ t (flowOfLipschitz f₁ h₁ t y) -
        flowOfLipschitz (fun x ↦ f₁ x + f₂ x) (h₁.add h₂) t y) =O[𝓝 0]
      fun t ↦ t ^ 2 := by
  set a := fun t ↦ flowOfLipschitz f₁ h₁ t y
  -- `exp (K₂ |t|) - 1 = O(t)` and `a t - y = O(t)`.
  have hexp : (fun t : ℝ ↦ Real.exp (K₂ * |t|) - 1) =O[𝓝 0] fun t ↦ t := by
    have hc : Tendsto (fun t : ℝ ↦ (K₂ : ℝ) * |t|) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ ↦ (K₂ : ℝ) * |t| := by fun_prop
      simpa using h.tendsto 0
    exact Real.isBigO_exp_comp_sub_one hc
      (isBigO_of_le' (c := K₂) (g := fun t ↦ t) (𝓝 0) fun t ↦ by simp)
  have ha : (fun t ↦ a t - y) =O[𝓝 0] fun t ↦ t := by
    simpa [a] using (hasDerivAt_flowOfLipschitz h₁ y 0).isBigO_sub
  -- The error of evaluating `φ^{[2]}_t - id` at `a t` instead of `y`.
  have hmove : (fun t ↦ (flowOfLipschitz f₂ h₂ t (a t) - a t) -
      (flowOfLipschitz f₂ h₂ t y - y)) =O[𝓝 0] fun t ↦ t ^ 2 := by
    refine (isBigO_of_le' (c := 1) (𝓝 0) fun t ↦ ?_).trans
      ((hexp.mul ha.norm_left).congr_right fun t ↦ (sq t).symm)
    simpa only [one_mul, Real.norm_eq_abs] using
      (norm_flowOfLipschitz_sub_sub_le h₂ t (a t) y).trans (le_abs_self _)
  have h := ((hmove.add (flowOfLipschitz_sub_sub_smul_isBigO h₂ y)).add
    (flowOfLipschitz_sub_sub_smul_isBigO h₁ y)).sub
      (flowOfLipschitz_sub_sub_smul_isBigO (h₁.add h₂) y)
  refine h.congr_left fun t ↦ ?_
  simp only [a, smul_add]
  abel

/-- The second-order expansion of the flow for time `c t` along a curve `g t` with
`g t = y + t • w + O(t²)`. -/
private theorem flowOfLipschitz_mul_comp_sub_isBigO {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    {y w : E} (hc : ContDiffAt ℝ 2 v y) {g : ℝ → E}
    (hg : (fun t ↦ g t - y - t • w) =O[𝓝 0] fun t ↦ t ^ 2) (c : ℝ) :
    (fun t ↦ flowOfLipschitz v hv (c * t) (g t) - (g t + (c * t) • v y +
        (c * t ^ 2) • fderiv ℝ v y w + (c ^ 2 * t ^ 2 / 2) • fderiv ℝ v y (v y))) =O[𝓝 0]
      fun t ↦ t ^ 3 := by
  have hv' : (fun x ↦ v x - v y - fderiv ℝ v y (x - y)) =O[𝓝 y] fun x ↦ ‖x - y‖ ^ 2 := by
    have h := ContDiffAt.isBigO_sub_sum_iteratedFDeriv (n := 1) (hc.of_le (by norm_num))
    simpa [Finset.sum_range_succ, sub_sub] using h
  have hg1 : (fun t ↦ g t - y) =O[𝓝 0] fun t ↦ t := by
    refine ((hg.trans (isLittleO_pow_id one_lt_two).isBigO).add
      (isBigO_of_le' (c := ‖w‖) (f := fun t : ℝ ↦ t • w) _ fun t ↦ by
      simp [norm_smul, mul_comm])).congr_left fun t ↦ by abel
  have hct : (fun t : ℝ ↦ c * t) =O[𝓝 0] fun t ↦ t := isBigO_const_mul_self c _ _
  have hg0 : Tendsto g (𝓝 0) (𝓝 y) := by
    simpa using (hg1.trans_tendsto tendsto_id).add_const y
  have hp : Tendsto (fun t ↦ (c * t, g t)) (𝓝 0) (𝓝 (0, y)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).prodMk_nhds hg0
  have hpO : (fun t ↦ (c * t, g t) - (0, y)) =O[𝓝 0] fun t ↦ t := by
    simpa using hct.prod_left hg1
  have h1 := ((flowOfLipschitz_sub_isBigO_norm_pow_three hv hv').comp_tendsto hp).trans
    (hpO.norm_left.pow 3)
  have h2 : (fun t ↦ (c * t) • fderiv ℝ v y (g t - y - t • w)) =O[𝓝 0] fun t ↦ t ^ 3 :=
    (hct.smul (((fderiv ℝ v y).isBigO_comp _ _).trans hg)).congr_right fun t ↦ by
      simp only [smul_eq_mul]; ring
  refine (h1.add h2).congr_left fun t ↦ ?_
  simp only [Function.comp_apply, map_sub, map_smul]
  module

/-- **The local error of the Strang splitting.** For globally Lipschitz vector fields `f₁` and `f₂`
that are `C²` at `y`, the Strang splitting `φ^{[1]}_{t/2} ∘ φ^{[2]}_t ∘ φ^{[1]}_{t/2}` differs
at `y` from the flow of `f₁ + f₂` by `O(t³)` as `t → 0`. -/
theorem strangStep_sub_flow_isBigO (h₁ : LipschitzWith K₁ f₁) (h₂ : LipschitzWith K₂ f₂) {y : E}
    (hc₁ : ContDiffAt ℝ 2 f₁ y) (hc₂ : ContDiffAt ℝ 2 f₂ y) :
    (fun t ↦ strangStep h₁ h₂ t y -
        flowOfLipschitz (fun x ↦ f₁ x + f₂ x) (h₁.add h₂) t y) =O[𝓝 0] fun t ↦ t ^ 3 := by
  have h32 : (fun t : ℝ ↦ t ^ 3) =O[𝓝 0] fun t ↦ t ^ 2 :=
    (isLittleO_pow_pow (by norm_num)).isBigO
  have hsm (c : ℝ) (z : E) : (fun t : ℝ ↦ (c * t ^ 2) • z) =O[𝓝 0] fun t ↦ t ^ 2 :=
    isBigO_of_le' (c := |c| * ‖z‖) _ fun t ↦ by
      rw [norm_smul, norm_mul, Real.norm_eq_abs c]; exact (by ring : _ = _).le
  have h0 : (fun t : ℝ ↦ y - y - t • (0 : E)) =O[𝓝 0] fun t ↦ t ^ 2 := by
    simpa using isBigO_zero _ _
  set A := fderiv ℝ f₁ y
  set B := fderiv ℝ f₂ y
  -- The first half step.
  have ha := flowOfLipschitz_mul_comp_sub_isBigO h₁ hc₁ h0 2⁻¹
  set a := fun t : ℝ ↦ flowOfLipschitz f₁ h₁ (2⁻¹ * t) y
  have ha' : (fun t ↦ a t - y - t • ((2⁻¹ : ℝ) • f₁ y)) =O[𝓝 0] fun t ↦ t ^ 2 := by
    refine ((ha.trans h32).add (hsm 8⁻¹ (A (f₁ y)))).congr_left fun t ↦ ?_
    simp only [map_zero, a]
    module
  -- The full step of the other flow.
  have hb := flowOfLipschitz_mul_comp_sub_isBigO h₂ hc₂ ha' 1
  set b := fun t : ℝ ↦ flowOfLipschitz f₂ h₂ (1 * t) (a t)
  have hb' : (fun t ↦ b t - y - t • ((2⁻¹ : ℝ) • f₁ y + f₂ y)) =O[𝓝 0] fun t ↦ t ^ 2 := by
    refine (((hb.trans h32).add ha').add ((hsm 2⁻¹ (B (f₁ y))).add
      (hsm 2⁻¹ (B (f₂ y))))).congr_left fun t ↦ ?_
    simp only [map_smul, b]
    module
  -- The second half step and the flow of the sum.
  have hc := flowOfLipschitz_mul_comp_sub_isBigO h₁ hc₁ hb' 2⁻¹
  have hs := flowOfLipschitz_mul_comp_sub_isBigO (h₁.add h₂) (hc₁.add hc₂) h0 1
  refine (((ha.add hb).add hc).sub hs).congr_left fun t ↦ ?_
  have hd : fderiv ℝ (fun x ↦ f₁ x + f₂ x) y = A + B :=
    fderiv_fun_add (hc₁.differentiableAt (by norm_num)) (hc₂.differentiableAt (by norm_num))
  simp only [strangStep, a, b, hd, map_add, map_smul, map_zero, one_mul, div_eq_inv_mul,
    _root_.add_apply]
  module

end TauCeti

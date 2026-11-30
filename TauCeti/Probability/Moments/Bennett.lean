/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Moments.Basic

/-!
# Bennett's inequality

Let `X₁, …, Xₙ` be independent square-integrable real random variables satisfying `Xᵢ ≤ b` almost
surely for some `b : ℝ`, and let `∑ᵢ E Xᵢ² ≤ v`. Bennett's inequality bounds the moment-generating
function of the centred sum `S = ∑ᵢ (Xᵢ - E Xᵢ)` at `t ≥ 0` by
`exp (v / b² * (exp (b * t) - b * t - 1))`, and its upper tail at `ε ≥ 0` by
`exp (-(v / b² * bennettH (b * ε / v)))`, where `bennettH u = (1 + u) * log (1 + u) - u`.

## Main results

* `TauCeti.bennettH`: Bennett's rate function `h (u) = (1 + u) * log (1 + u) - u`;
* `TauCeti.bennettH_nonneg` and `TauCeti.sq_div_le_bennettH`: nonnegativity on `[-1, ∞)` and the
  Bernstein lower bound `u² / (2 * (1 + u / 3)) ≤ bennettH u` for `u ≥ 0`;
* `TauCeti.mgf_sum_sub_le_bennett`: Bennett's MGF bound;
* `TauCeti.measureReal_sum_sub_ge_le_bennett`: Bennett's tail inequality.

## References

* G. Bennett, *Probability inequalities for the sum of independent random variables*,
  J. Amer. Statist. Assoc. 57 (1962), 33–45.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press (2013), §2.7.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped Nat

namespace TauCeti

section Bennett

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bennett's function `h (u) = (1 + u) * log (1 + u) - u`, the Legendre transform of
`φ (λ) = exp λ - λ - 1` on `[-1, ∞)`. -/
@[expose] def bennettH (u : ℝ) : ℝ := (1 + u) * Real.log (1 + u) - u

/-- `bennettH` vanishes at `0`. -/
@[simp]
theorem bennettH_zero : bennettH 0 = 0 := by simp [bennettH]

/-- `bennettH` takes the value `1` at `-1`. -/
@[simp]
theorem bennettH_neg_one : bennettH (-1) = 1 := by simp [bennettH]

/-- Bennett's function is nonnegative on `[-1, ∞)`. -/
theorem bennettH_nonneg {u : ℝ} (hu : -1 ≤ u) : 0 ≤ bennettH u := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  have h1u : 0 < 1 + u := by linarith
  have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h1u) h1u.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ h1u.ne'] at h
  unfold bennettH
  linarith

private theorem hasDerivAt_bennettGap {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x ↦ bennettH x - x ^ 2 / (2 * (1 + x / 3)))
      (Real.log (1 + u) - (3 * u ^ 2 + 18 * u) / (2 * (u + 3) ^ 2)) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hu3 : u + 3 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x) - x) (Real.log (1 + u)) u := by
    have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hb : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 * (1 + u)⁻¹) u := ha.log h1u
    have hmul := (ha.mul hb).sub (hasDerivAt_id u)
    convert hmul using 1
    · ext x; simp
    · field_simp; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * (1 + x / 3)))
      ((3 * u ^ 2 + 18 * u) / (2 * (u + 3) ^ 2)) u := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * u) u := by
      convert (hasDerivAt_pow 2 u).const_mul 3 using 1; ring
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * (x + 3)) 2 u := by
      simpa using ((hasDerivAt_id u).add_const 3).const_mul 2
    have hq := hnum.div hden (by positivity)
    have heq : (fun x : ℝ ↦ x ^ 2 / (2 * (1 + x / 3))) = fun x : ℝ ↦ 3 * x ^ 2 / (2 * (x + 3)) := by
      ext x; field_simp; ring
    rw [heq]
    convert hq using 1
    field_simp
    ring
  exact h1.sub h2

private theorem hasDerivAt_bennettGapDeriv {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x ↦ Real.log (1 + x) - (3 * x ^ 2 + 18 * x) / (2 * (x + 3) ^ 2))
      ((u ^ 3 + 9 * u ^ 2) / ((1 + u) * (u + 3) ^ 3)) u := by
  have h1u : 1 + u ≠ 0 := by linarith
  have hu3 : u + 3 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 + u)⁻¹ u := by
    simpa using ((hasDerivAt_id u).const_add 1).log h1u
  have h2 : HasDerivAt (fun x : ℝ ↦ (3 * x ^ 2 + 18 * x) / (2 * (x + 3) ^ 2))
      (27 / (u + 3) ^ 3) u := by
    have hnum : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 + 18 * x) (6 * u + 18) u := by
      have ha : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (6 * u) u := by
        convert (hasDerivAt_pow 2 u).const_mul 3 using 1; ring
      have hb : HasDerivAt (fun x : ℝ ↦ 18 * x) 18 u := by
        simpa using (hasDerivAt_id u).const_mul 18
      exact ha.add hb
    have hden : HasDerivAt (fun x : ℝ ↦ 2 * (x + 3) ^ 2) (4 * (u + 3)) u := by
      have hlin : HasDerivAt (fun x : ℝ ↦ x + 3) 1 u := by simpa using (hasDerivAt_id u).add_const 3
      have hsq : HasDerivAt (fun x : ℝ ↦ (x + 3) ^ 2) (2 * (u + 3)) u := by
        convert (hasDerivAt_pow 2 (u + 3)).comp u hlin using 1
        · ext x; simp
        · norm_num
      convert hsq.const_mul 2 using 1
      ring
    convert hnum.div hden (by positivity) using 1
    field_simp
    ring
  convert h1.sub h2 using 1
  field_simp
  ring

/-- The Bernstein comparison `u² / (2 * (1 + u / 3)) ≤ bennettH u` for `0 ≤ u`. -/
theorem sq_div_le_bennettH {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / (2 * (1 + u / 3)) ≤ bennettH u := by
  let f : ℝ → ℝ := fun x ↦ bennettH x - x ^ 2 / (2 * (1 + x / 3))
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (3 * x ^ 2 + 18 * x) / (2 * (x + 3) ^ 2)
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hasDerivAt_bennettGapDeriv hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_bennettGapDeriv (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ ?_
    have hx0 : 0 ≤ x := interior_subset hx
    positivity
  have hg_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ g x := by
    simpa [g] using hg_mono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  have hf_mono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx ↦ (hasDerivAt_bennettGap hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hasDerivAt_bennettGap (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hg_nonneg x (interior_subset hx))
  have hf0 : 0 ≤ f u := by
    simpa [f] using hf_mono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
  linarith

private theorem bennett_cubic_nonpos {x : ℝ} (hx : x ≤ 0) :
    (x - 2) * Real.exp x + x + 2 ≤ 0 := by
  let h : ℝ → ℝ := fun y ↦ (y - 2) * Real.exp y + y + 2
  let h' : ℝ → ℝ := fun y ↦ (y - 1) * Real.exp y + 1
  have hh' (y : ℝ) : HasDerivAt h' (y * Real.exp y) y := by
    have ha : HasDerivAt (fun z : ℝ ↦ (z - 1) * Real.exp z)
        (1 * Real.exp y + (y - 1) * Real.exp y) y :=
      ((hasDerivAt_id y).sub_const 1).mul (Real.hasDerivAt_exp y)
    convert ha.add_const 1 using 1
    ring
  have hh'_anti : AntitoneOn h' (Iic 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
      (fun y _ ↦ (hh' y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hh' y).hasDerivWithinAt)
      (fun y hy ↦ mul_nonpos_of_nonpos_of_nonneg (interior_subset hy) (exp_pos y).le)
  have hh (y : ℝ) : HasDerivAt h (h' y) y := by
    have ha : HasDerivAt (fun z : ℝ ↦ (z - 2) * Real.exp z)
        (1 * Real.exp y + (y - 2) * Real.exp y) y :=
      ((hasDerivAt_id y).sub_const 2).mul (Real.hasDerivAt_exp y)
    convert (ha.add (hasDerivAt_id y)).add_const 2 using 1
    · ext z; dsimp [h]
    · dsimp [h']; ring
  have hh_mono : MonotoneOn h (Iic 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (fun y _ ↦ (hh y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hh y).hasDerivWithinAt) (fun y hy ↦ ?_)
    have hy0 : y ≤ 0 := interior_subset hy
    have h0 : h' 0 = 0 := by simp [h']
    change 0 ≤ h' y
    rw [← h0]
    exact hh'_anti hy0 (by simp : (0 : ℝ) ∈ Iic 0) hy0
  simpa [h] using hh_mono hx (by simp : (0 : ℝ) ∈ Iic 0) hx

private theorem exp_sub_sub_one_div_sq_mono_neg :
    MonotoneOn (fun x : ℝ ↦ (Real.exp x - x - 1) / x ^ 2) (Iio 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iio 0)
    (f' := fun x ↦ ((x - 2) * Real.exp x + x + 2) / x ^ 3) ?_ ?_ ?_
  · intro x hx
    exact (((Real.continuous_exp.continuousAt.sub continuousAt_id).sub continuousAt_const).div
      (continuous_pow 2).continuousAt (pow_ne_zero 2 (Set.mem_Iio.1 hx).ne)).continuousWithinAt
  · intro x hx
    have hx0 : x < 0 := interior_subset hx
    have hnum : HasDerivAt (fun y : ℝ ↦ Real.exp y - y - 1) (Real.exp x - 1) x :=
      ((Real.hasDerivAt_exp x).sub (hasDerivAt_id x)).sub_const 1
    have hden : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert (hnum.div hden (pow_ne_zero 2 hx0.ne)).hasDerivWithinAt using 1
    field_simp
    ring
  · intro x hx
    have hx0 : x < 0 := interior_subset hx
    exact div_nonneg_of_nonpos (bennett_cubic_nonpos hx0.le) ((by decide : Odd 3).pow_neg hx0).le

private theorem exp_sub_sub_one_le_div_sq_mul {x b : ℝ} (hxb : x ≤ b) (hb : b ≠ 0) :
    Real.exp x - x - 1 ≤ (x / b) ^ 2 * (Real.exp b - b - 1) := by
  rcases hb.lt_or_gt with hbneg | hbpos
  · have hx0 : x < 0 := hxb.trans_lt hbneg
    have hmono := exp_sub_sub_one_div_sq_mono_neg hx0 hbneg hxb
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have := mul_le_mul_of_nonneg_right hmono hx2
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hx0.ne)] at this
    refine this.trans_eq (by ring)
  rcases le_or_gt x 0 with hx0 | hx0
  · have h1 := Real.exp_le_one_add_add_sq_div_two_of_nonpos hx0
    have h2 := Real.quadratic_le_exp_of_nonneg hbpos.le
    have hb2 : b ^ 2 / 2 ≤ Real.exp b - b - 1 := by linarith
    have h3 : (x / b) ^ 2 * (b ^ 2 / 2) ≤ (x / b) ^ 2 * (Real.exp b - b - 1) :=
      mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
    have hxb2 : (x / b) ^ 2 * (b ^ 2 / 2) = x ^ 2 / 2 := by field_simp
    linarith
  have hs (y : ℝ) : HasSum (fun n : ℕ ↦ y ^ (n + 2) / (n + 2)!) (Real.exp y - 1 - y) := by
    have hexp : HasSum (fun n : ℕ ↦ y ^ n / n !) (Real.exp y) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
    simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hexp
  have hterm (n : ℕ) :
      x ^ (n + 2) / (n + 2)! ≤ (x / b) ^ 2 * (b ^ (n + 2) / (n + 2)!) := by
    have hn : x ^ n ≤ b ^ n := pow_le_pow_left₀ hx0.le hxb n
    calc x ^ (n + 2) / (n + 2)!
        = x ^ 2 * (x ^ n / (n + 2)!) := by rw [pow_add]; ring
      _ ≤ x ^ 2 * (b ^ n / (n + 2)!) := by gcongr
      _ = (x / b) ^ 2 * (b ^ (n + 2) / (n + 2)!) := by
          rw [pow_add]; field_simp
  have hsum := hasSum_le hterm (hs x) ((hs b).mul_left ((x / b) ^ 2))
  linarith

private theorem mgf_sub_integral_le_bennett_single {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} {b t : ℝ} (hb : b ≠ 0) (ht : 0 < t) (hY : MemLp Y 2 μ) (hle : ∀ᵐ ω ∂μ, Y ω ≤ b) :
    mgf (fun ω ↦ Y ω - ∫ ω', Y ω' ∂μ) μ t ≤
      Real.exp ((∫ ω, Y ω ^ 2 ∂μ) / b ^ 2 * (Real.exp (b * t) - b * t - 1)) := by
  have hYi : Integrable Y μ := hY.integrable one_le_two
  have hYi2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hexp : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ :=
    integrable_exp_mul_of_le t b ht.le hYi.aemeasurable hle
  have hpt : ∀ᵐ ω ∂μ, Real.exp (t * Y ω) - t * Y ω - 1 ≤
      (Y ω ^ 2 / b ^ 2) * (Real.exp (b * t) - b * t - 1) := by
    filter_upwards [hle] with ω hω
    have h := exp_sub_sub_one_le_div_sq_mul (mul_le_mul_of_nonneg_left hω ht.le)
      (mul_ne_zero ht.ne' hb)
    have hdiv : (t * Y ω / (t * b)) ^ 2 = Y ω ^ 2 / b ^ 2 := by
      rw [mul_div_mul_left _ _ ht.ne', div_pow]
    rwa [hdiv, mul_comm t b] at h
  have hint1 : Integrable (fun ω ↦ Real.exp (t * Y ω) - t * Y ω - 1) μ :=
    (hexp.sub (hYi.const_mul t)).sub (integrable_const 1)
  have hint2 : Integrable (fun ω ↦ (Y ω ^ 2 / b ^ 2) * (Real.exp (b * t) - b * t - 1)) μ :=
    (hYi2.div_const _).mul_const _
  have hint_le : ∫ ω, (Real.exp (t * Y ω) - t * Y ω - 1) ∂μ ≤
      (∫ ω, Y ω ^ 2 ∂μ) / b ^ 2 * (Real.exp (b * t) - b * t - 1) := by
    have h0 := integral_mono_ae hint1 hint2 hpt
    have hR : ∫ ω, (Y ω ^ 2 / b ^ 2) * (Real.exp (b * t) - b * t - 1) ∂μ =
        (∫ ω, Y ω ^ 2 ∂μ) / b ^ 2 * (Real.exp (b * t) - b * t - 1) := by
      rw [integral_mul_const, integral_div]
    linarith
  have hL : ∫ ω, (Real.exp (t * Y ω) - t * Y ω - 1) ∂μ =
      mgf Y μ t - t * ∫ ω, Y ω ∂μ - 1 := by
    rw [integral_sub (f := fun ω ↦ Real.exp (t * Y ω) - t * Y ω) (g := fun _ ↦ (1 : ℝ))
        (hexp.sub (hYi.const_mul t)) (integrable_const 1),
      integral_sub (f := fun ω ↦ Real.exp (t * Y ω)) (g := fun ω ↦ t * Y ω)
        hexp (hYi.const_mul t),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, mul_one, mgf]
  rw [hL] at hint_le
  set m := ∫ ω', Y ω' ∂μ
  set a := (∫ ω, Y ω ^ 2 ∂μ) / b ^ 2 * (Real.exp (b * t) - b * t - 1)
  have hmgf_m : mgf (fun ω ↦ Y ω - m) μ t = Real.exp (-(t * m)) * mgf Y μ t := by
    have hsub : (fun ω ↦ Y ω - m) = fun ω ↦ Y ω + -m := funext fun ω ↦ sub_eq_add_neg _ _
    rw [hsub, mgf_add_const (-m), mul_comm, mul_neg]
  have h1 : mgf Y μ t ≤ Real.exp (t * m + a) := by linarith [Real.add_one_le_exp (t * m + a)]
  rw [hmgf_m]
  calc Real.exp (-(t * m)) * mgf Y μ t
      ≤ Real.exp (-(t * m)) * Real.exp (t * m + a) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = Real.exp a := by rw [← Real.exp_add]; ring_nf

/-- Bennett's inequality at the level of the moment-generating function. -/
theorem mgf_sum_sub_le_bennett {ι : Type*} {X : ι → Ω → ℝ} {μ : Measure Ω}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b v : ℝ} (hb : b ≠ 0)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hle : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {t : ℝ} (ht : 0 ≤ t) :
    mgf (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) μ t ≤
      Real.exp (v / b ^ 2 * (Real.exp (b * t) - b * t - 1)) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  have hφ : 0 ≤ Real.exp (b * t) - b * t - 1 := by linarith [Real.add_one_le_exp (b * t)]
  have hcent : iIndepFun (fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ :=
    h_indep.comp (fun i y ↦ y - ∫ ω', X i ω' ∂μ) fun _ ↦ measurable_id.sub_const _
  have hmeas : ∀ i ∈ s, AEMeasurable (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ :=
    fun i hi ↦ (hX i hi).aestronglyMeasurable.aemeasurable.sub_const _
  have hcoord (i : ι) (hi : i ∈ s) :
      mgf (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ t ≤
        Real.exp ((∫ ω, X i ω ^ 2 ∂μ) / b ^ 2 * (Real.exp (b * t) - b * t - 1)) :=
    mgf_sub_integral_le_bennett_single hb htpos (hX i hi) (hle i hi)
  refine (hcent.mgf_sum_le_exp_sum hmeas hcoord).trans (Real.exp_le_exp.2 ?_)
  rw [← Finset.sum_mul, ← Finset.sum_div]
  gcongr

private theorem measureReal_sum_sub_ge_le_bennett_of_pos {ι : Type*} {X : ι → Ω → ℝ}
    {μ : Measure Ω} (h_indep : iIndepFun X μ) {s : Finset ι} {b v : ℝ} (hb : b ≠ 0)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hle : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {ε : ℝ} (hε : 0 < ε) (hvpos : 0 < v)
    (h1u : 0 < 1 + b * ε / v) :
    μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)} ≤
      Real.exp (-(v / b ^ 2 * bennettH (b * ε / v))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  set t : ℝ := Real.log (1 + b * ε / v) / b
  have ht : 0 ≤ t := by
    rcases hb.lt_or_gt with hbneg | hbpos
    · have hle1 : 1 + b * ε / v ≤ 1 := by
        have hbn : b * ε ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hbneg.le hε.le
        have hdn : b * ε / v ≤ 0 := div_nonpos_of_nonpos_of_nonneg hbn hvpos.le
        linarith
      exact div_nonneg_of_nonpos (Real.log_nonpos h1u.le hle1) hbneg.le
    · have hlog : 0 ≤ Real.log (1 + b * ε / v) := Real.log_nonneg (by
        have : 0 ≤ b * ε / v := by positivity
        linarith)
      exact div_nonneg hlog hbpos.le
  have hS_le : ∀ᵐ ω ∂μ, ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ) ≤
      ∑ i ∈ s, (b - ∫ ω', X i ω' ∂μ) := by
    filter_upwards [(Filter.eventually_all_finset s).2 hle] with ω hω
    exact Finset.sum_le_sum fun i hi ↦ sub_le_sub_right (hω i hi) _
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) μ :=
    Finset.aemeasurable_fun_sum s fun i hi ↦
      (hX i hi).aestronglyMeasurable.aemeasurable.sub_const _
  calc μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)}
      ≤ Real.exp (-t * ε) * mgf (fun ω ↦ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)) μ t :=
        measure_ge_le_exp_mul_mgf ε ht (integrable_exp_mul_of_le t _ ht hS_meas hS_le)
    _ ≤ Real.exp (-t * ε) * Real.exp (v / b ^ 2 * (Real.exp (b * t) - b * t - 1)) :=
        mul_le_mul_of_nonneg_left (mgf_sum_sub_le_bennett h_indep hb hX hle hv ht) (exp_pos _).le
    _ = Real.exp (-(v / b ^ 2 * bennettH (b * ε / v))) := by
        rw [← Real.exp_add]; congr 1
        have hbt : b * t = Real.log (1 + b * ε / v) := mul_div_cancel₀ _ hb
        rw [hbt, Real.exp_log h1u]
        simp only [bennettH]
        have ht_mul : t = Real.log (1 + b * ε / v) / b := rfl
        rw [ht_mul]
        field_simp
        ring

private theorem ae_sum_sub_lt_of_nonpos {ι : Type*} {X : ι → Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Finset ι} {b v : ℝ} (hbneg : b < 0)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hle : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b)
    (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {ε : ℝ} (hε : 0 < ε) (hvpos : 0 < v)
    (h1u : 1 + b * ε / v ≤ 0) :
    ∀ᵐ ω ∂μ, ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ) < ε := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ae_of_all _ fun _ ↦ by simpa using hε
  have hterm (i : ι) (hi : i ∈ s) :
      ∀ᵐ ω ∂μ, X i ω - ∫ ω', X i ω' ∂μ < (∫ ω, X i ω ^ 2 ∂μ) / (-b) := by
    have hXi : Integrable (X i) μ := (hX i hi).integrable one_le_two
    have hXi2 : Integrable (fun ω ↦ X i ω ^ 2) μ := (hX i hi).integrable_sq
    have hle_sq : ∀ᵐ ω ∂μ, (-b) * (-X i ω) ≤ X i ω ^ 2 := by
      filter_upwards [hle i hi] with ω hω
      nlinarith
    have hint_le : (-b) * (-∫ ω, X i ω ∂μ) ≤ ∫ ω, X i ω ^ 2 ∂μ := by
      simpa [integral_const_mul, integral_neg] using
        integral_mono_ae ((hXi.neg).const_mul (-b)) hXi2 hle_sq
    have hm_le : -∫ ω, X i ω ∂μ ≤ (∫ ω, X i ω ^ 2 ∂μ) / (-b) :=
      (le_div_iff₀' (neg_pos.2 hbneg)).2 hint_le
    filter_upwards [hle i hi] with ω hω
    linarith
  filter_upwards [(Filter.eventually_all_finset s).2 hterm] with ω hω
  have hsum_lt : ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ) < ∑ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ) / (-b) :=
    Finset.sum_lt_sum_of_nonempty hsne hω
  have hv_le : ∑ i ∈ s, (∫ ω, X i ω ^ 2 ∂μ) / (-b) ≤ v / (-b) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hv (neg_pos.2 hbneg).le
  have hve : v / (-b) ≤ ε := by
    rw [div_le_iff₀ (neg_pos.2 hbneg)]
    have := mul_le_mul_of_nonneg_left h1u hvpos.le
    nlinarith [div_mul_cancel₀ (b * ε) hvpos.ne']
  linarith

/-- Bennett's tail inequality. -/
theorem measureReal_sum_sub_ge_le_bennett {ι : Type*} {X : ι → Ω → ℝ} {μ : Measure Ω}
    (h_indep : iIndepFun X μ) {s : Finset ι} {b v : ℝ} (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hle : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ≤ b) (hv : ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ ≤ v) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)} ≤
      Real.exp (-(v / b ^ 2 * bennettH (b * ε / v))) := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  rcases hε.eq_or_lt with rfl | hεpos
  · simp [measureReal_le_one]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [measureReal_le_one]
  have hv0 : 0 ≤ ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hvnonneg : 0 ≤ v := hv0.trans hv
  rcases hvnonneg.eq_or_lt with rfl | hvpos
  · simp [measureReal_le_one]
  by_cases h1u : 0 < 1 + b * ε / v
  · exact measureReal_sum_sub_ge_le_bennett_of_pos h_indep hb hX hle hv hεpos hvpos h1u
  have hbneg : b < 0 := by
    by_contra hbn
    have : 0 ≤ b * ε / v := div_nonneg (mul_nonneg (not_lt.1 hbn) hεpos.le) hvpos.le
    exact h1u (by linarith)
  have hS_lt := ae_sum_sub_lt_of_nonpos hbneg hX hle hv hεpos hvpos (not_lt.1 h1u)
  have hnull : μ {ω | ε ≤ ∑ i ∈ s, (X i ω - ∫ ω', X i ω' ∂μ)} = 0 :=
    measure_mono_null (fun _ (hω : _ ≤ _) ↦ not_lt.2 hω) (ae_iff.1 hS_lt)
  rw [Measure.real, hnull, ENNReal.toReal_zero]
  positivity

end Bennett

end TauCeti

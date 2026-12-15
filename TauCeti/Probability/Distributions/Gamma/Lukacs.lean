/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Beta
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Convex.Integral
import TauCeti.Analysis.ODE.Riccati
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Moments.Convex
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Lukacs' characterization of the gamma law

For independent, almost surely positive random variables `X` and `Y`, with `X` not almost surely
constant, the ratio `X / (X + Y)` is independent of the sum `X + Y` if and only if `X` and `Y` are
gamma distributed with a common rate (`TauCeti.Probability.indepFun_div_add_add_iff`). The
backward direction is the gamma–beta factorization
`TauCeti.Probability.indepFun_div_add_of_hasLaw_gammaMeasure`; this file proves the forward
direction, `TauCeti.Probability.exists_hasLaw_gammaMeasure_of_indepFun_div_add`.

Only `X` is assumed non-degenerate. If both variables are constant the ratio is constant, hence
independent of everything; if `X` is not constant, neither is the ratio, and this is all the proof
uses.

## Proof

Write `U = X + Y`, `V = X / U`, `c = E V` and `d = E V²`. For `t < 0` all exponential moments
`E[Zⁿ exp (t Z)]` of `Z ∈ {X, Y, U}` are finite. Since `Xⁿ exp (t U) = Vⁿ · Uⁿ exp (t U)`, the
independence of `V` and `U` and of `X` and `Y` give
`E[Xⁿ exp (t X)] · E[exp (t Y)] = E[Vⁿ] · E[Uⁿ exp (t U)]`.
Dividing by the moment-generating function `E[exp (t U)] = E[exp (t X)] E[exp (t Y)]`, the cases
`n = 1, 2` express the first two derivatives of the cumulant-generating functions
`x = cgf X` and `w = cgf U` on `(-∞, 0)`:
`x' = c w'` and `x'' + x'² = d (w'' + w'²)`. Differentiating the first, `x'' = c w''`, so
`(c - d) w'' = (d - c²) w'²`. Here `c - d = E[V (1 - V)] > 0`, and `d - c² = Var V > 0` because a
constant ratio would make `X` a multiple of the independent `Y`, hence constant. So
`w'' = κ w'²` with `κ > 0`, and `1 / w'` is affine: `1 / w'(t) = α - κ t`. The case `α = 0` would
make `w` unbounded above near `0`, against `w ≤ 0`; so `α > 0`, and with `w(0⁻) = 0` this gives
`w(t) = -κ⁻¹ log (1 - t / r)` for `r = α / κ` (`TauCeti.exists_eq_neg_mul_log_of_deriv_deriv_eq`).
Then `cgf X = c w` and `cgf Y = (1 - c) w` are the cumulant-generating functions of gamma laws of
rate `r`, and a finite measure on `[0, ∞)` is determined by its moment-generating function on
`(-∞, 0)` (`TauCeti.Probability.hasLaw_gammaMeasure_of_cgf_eq`).

## References

* E. Lukacs, *A characterization of the gamma distribution*, Ann. Math. Statist. 26 (1955),
  319–324.
* R. Ger, J. Misiewicz, J. Wesołowski, *The Lukacs theorem and the Olkin–Baker equation*,
  arXiv:1112.1226 (2012), §1.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace TauCeti.Probability

/-! ### Lukacs' theorem -/

section Lukacs

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- **The moment identity behind Lukacs' theorem.** If `X ⟂ Y`, `X / (X + Y) ⟂ X + Y` and
`X + Y ≠ 0` almost surely, then
`E[Xⁿ exp (t X)] · E[exp (t Y)] = E[(X / (X + Y))ⁿ] · E[(X + Y)ⁿ exp (t (X + Y))]`. No
integrability is needed: both sides are Bochner integrals of products of independent factors. -/
private lemma integral_pow_mul_exp_mul_mgf_eq (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P)
    (hU : ∀ᵐ ω ∂P, X ω + Y ω ≠ 0) (n : ℕ) (t : ℝ) :
    (∫ ω, X ω ^ n * exp (t * X ω) ∂P) * mgf Y P t =
      (∫ ω, (X ω / (X ω + Y ω)) ^ n ∂P) *
        ∫ ω, (X ω + Y ω) ^ n * exp (t * (X ω + Y ω)) ∂P := by
  have h1 := hXY.integral_fun_comp_mul_comp hX hY (f := fun x ↦ x ^ n * exp (t * x))
    (g := fun y ↦ exp (t * y)) (by fun_prop) (by fun_prop)
  have h2 := hind.integral_fun_comp_mul_comp (hX.div (hX.add hY)) (hX.add hY)
    (f := fun v ↦ v ^ n) (g := fun u ↦ u ^ n * exp (t * u)) (by fun_prop) (by fun_prop)
  rw [mgf, ← h1, ← h2]
  refine integral_congr_ae ?_
  filter_upwards [hU] with ω hω
  simp only [mul_add, exp_add, div_pow]
  field_simp

/-- After division by the moment-generating functions, the moment identity reads
`E[Xⁿ exp (t X)] / E[exp (t X)] = E[(X / (X + Y))ⁿ] · E[Uⁿ exp (t U)] / E[exp (t U)]` for
`U = X + Y` and `t < 0`. -/
private lemma integral_pow_mul_exp_div_mgf_eq (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P)
    (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (n : ℕ) {t : ℝ} (ht : t < 0) :
    (∫ ω, X ω ^ n * exp (t * X ω) ∂P) / mgf X P t =
      (∫ ω, (X ω / (X ω + Y ω)) ^ n ∂P) *
        ((∫ ω, (X ω + Y ω) ^ n * exp (t * (X ω + Y ω)) ∂P) / mgf (X + Y) P t) := by
  have hU : ∀ᵐ ω ∂P, X ω + Y ω ≠ 0 := by
    filter_upwards [hXpos, hYpos] with ω h1 h2
    positivity
  have hmX : 0 < mgf X P t :=
    mgf_pos (integrable_exp_mul_of_ge t 0 ht.le hX (hXpos.mono fun _ h ↦ h.le))
  have hmY : 0 < mgf Y P t :=
    mgf_pos (integrable_exp_mul_of_ge t 0 ht.le hY (hYpos.mono fun _ h ↦ h.le))
  have key := integral_pow_mul_exp_mul_mgf_eq hX hY hXY hind hU n t
  rw [hXY.mgf_add' hX.aestronglyMeasurable hY.aestronglyMeasurable, div_eq_iff hmX.ne',
    ← mul_div_assoc, div_mul_eq_mul_div, eq_div_iff (mul_pos hmX hmY).ne', ← key]
  ring

/-- The first two moments `c = E V` and `d = E V²` of the ratio `V = X / (X + Y)` of independent
positive variables, `X` not almost surely constant, satisfy `0 < c < 1` and `c² < d < c`. The
strict inequality `c² < d` says that `V` is not almost surely constant. -/
private lemma moments_div_add (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hXc : ∀ c, ¬X =ᵐ[P] fun _ ↦ c) :
    0 < ∫ ω, X ω / (X ω + Y ω) ∂P ∧ ∫ ω, X ω / (X ω + Y ω) ∂P < 1 ∧
      ∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P < ∫ ω, X ω / (X ω + Y ω) ∂P ∧
      (∫ ω, X ω / (X ω + Y ω) ∂P) ^ 2 < ∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P := by
  set V : Ω → ℝ := fun ω ↦ X ω / (X ω + Y ω) with hVdef
  set c := ∫ ω, V ω ∂P with hc
  have hV : AEMeasurable V P := hX.div (hX.add hY)
  have hV01 : ∀ᵐ ω ∂P, V ω ∈ Ioo 0 1 := by
    filter_upwards [hXpos, hYpos] with ω h1 h2
    exact ⟨div_pos h1 (add_pos h1 h2), (div_lt_one (add_pos h1 h2)).2 (lt_add_of_pos_right _ h2)⟩
  have hVL : MemLp V 2 P := MemLp.of_bound hV.aestronglyMeasurable 1 (hV01.mono fun _ h ↦ by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2])
  have hVi : Integrable V P := hVL.integrable one_le_two
  have hV2i : Integrable (fun ω ↦ V ω ^ 2) P := hVL.integrable_sq
  have hc01 : c ∈ Ioo 0 1 := (convex_Ioo (0 : ℝ) 1).integral_mem_of_isOpen isOpen_Ioo hV01 hVi
  refine ⟨hc01.1, hc01.2, ?_, ?_⟩
  · have := (convex_Ioi (0 : ℝ)).integral_mem_of_isOpen isOpen_Ioi (f := fun ω ↦ V ω - V ω ^ 2)
      (hV01.mono fun _ h ↦ by simp only [mem_Ioi]; nlinarith [h.1, h.2]) (hVi.sub hV2i)
    rw [mem_Ioi, integral_sub hVi hV2i] at this
    linarith
  · have hvar : variance V P = ∫ ω, V ω ^ 2 ∂P - c ^ 2 := by
      rw [variance_eq_sub hVL]
      simp only [Pi.pow_apply, hc]
    refine lt_of_le_of_ne (by linarith [variance_nonneg V P]) fun h ↦ ?_
    have hV0 : variance V P = 0 := by rw [hvar, h, sub_self]
    -- A constant ratio `V = c` makes `X = c / (1 - c) · Y`, independent of `X` itself.
    have hXY' : X =ᵐ[P] fun ω ↦ c / (1 - c) * Y ω := by
      filter_upwards [ae_eq_integral_of_variance_eq_zero hVL hV0, hXpos, hYpos] with ω hω h1 h2
      have hs : X ω + Y ω ≠ 0 := by positivity
      have h1c : 1 - c ≠ 0 := by linarith [hc01.2]
      simp only [hVdef] at hω
      rw [div_eq_iff hs] at hω
      field_simp
      linarith
    have hself : IndepFun X X P :=
      (hXY.comp measurable_id (measurable_const_mul (c / (1 - c)))).congr
        EventuallyEq.rfl hXY'.symm
    obtain ⟨a, ha⟩ := hself.exists_ae_eq_const
    exact hXc a ha

/-- **The first-order equation.** Under the hypotheses of Lukacs' theorem, on `(-∞, 0)` the
derivative of `cgf X` is `E[X / (X + Y)]` times that of `cgf (X + Y)`. -/
private lemma deriv_cgf_eq_mul (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P)
    (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) {t : ℝ} (ht : t < 0) :
    deriv (cgf X P) t = (∫ ω, X ω / (X ω + Y ω) ∂P) * deriv (cgf (X + Y) P) t := by
  have h := integral_pow_mul_exp_div_mgf_eq hX hY hXY hind hXpos hYpos 1 ht
  simp only [pow_one] at h
  rw [deriv_cgf (Iio_subset_interior_integrableExpSet 0 hX (hXpos.mono fun _ h ↦ h.le) ht),
    deriv_cgf (Iio_subset_interior_integrableExpSet 0 (hX.add hY)
      ((hXpos.and hYpos).mono fun _ h ↦ (add_pos h.1 h.2).le) ht), h]
  simp only [Pi.add_apply]

/-- **The Riccati equation for `cgf (X + Y)`.** Under the hypotheses of Lukacs' theorem, with
`c = E V` and `d = E V²` for `V = X / (X + Y)`, the function `w = cgf (X + Y)` satisfies
`(c - d) w'' = (d - c²) w'²` on `(-∞, 0)`. -/
private lemma deriv_deriv_cgf_add_eq (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P)
    (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) {t : ℝ} (ht : t < 0) :
    ((∫ ω, X ω / (X ω + Y ω) ∂P) - ∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P) *
        deriv (deriv (cgf (X + Y) P)) t =
      ((∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P) - (∫ ω, X ω / (X ω + Y ω) ∂P) ^ 2) *
        deriv (cgf (X + Y) P) t ^ 2 := by
  have hdd (f : ℝ → ℝ) : deriv (deriv f) = iteratedDeriv 2 f := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω := hXpos.mono fun _ h ↦ h.le
  have hU0 : ∀ᵐ ω ∂P, 0 ≤ (X + Y) ω := (hXpos.and hYpos).mono fun _ h ↦ (add_pos h.1 h.2).le
  -- With `x = cgf X` and `w = cgf (X + Y)`: `x' = c w'`, `x'' + x'² = d (w'' + w'²)`, and,
  -- differentiating the first identity on the open half-line, `x'' = c w''`.
  have h1 := deriv_cgf_eq_mul hX hY hXY hind hXpos hYpos ht
  have h2 := integral_pow_mul_exp_div_mgf_eq hX hY hXY hind hXpos hYpos 2 ht
  have ex := iteratedDeriv_two_cgf (Iio_subset_interior_integrableExpSet 0 hX hX0 ht)
  have eu := iteratedDeriv_two_cgf (Iio_subset_interior_integrableExpSet 0 (hX.add hY) hU0 ht)
  simp only [Pi.add_apply] at eu
  have heq : deriv (cgf X P) =ᶠ[𝓝 t]
      fun s ↦ (∫ ω, X ω / (X ω + Y ω) ∂P) * deriv (cgf (X + Y) P) s :=
    eventually_of_mem (isOpen_Iio.mem_nhds ht) fun s hs ↦
      deriv_cgf_eq_mul hX hY hXY hind hXpos hYpos hs
  have hx2 : iteratedDeriv 2 (cgf X P) t =
      (∫ ω, X ω / (X ω + Y ω) ∂P) * iteratedDeriv 2 (cgf (X + Y) P) t := by
    rw [← hdd, ← hdd, heq.deriv_eq, deriv_const_mul_field']
  rw [hdd]
  generalize (∫ ω, X ω / (X ω + Y ω) ∂P) = c at h1 hx2 ⊢
  generalize (∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P) = d at h2 ⊢
  linear_combination (-1) * hx2 + ex + h2 - d * eu -
    (deriv (cgf X P) t + c * deriv (cgf (X + Y) P) t) * h1

/-- **Lukacs' characterization of the gamma law, forward direction.** Let `X` and `Y` be
independent and almost surely positive, with `X` not almost surely constant. If `X / (X + Y)` is
independent of `X + Y`, then `X` and `Y` are gamma distributed with a common rate. -/
theorem exists_hasLaw_gammaMeasure_of_indepFun_div_add (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hXY : IndepFun X Y P) (hXpos : ∀ᵐ ω ∂P, 0 < X ω)
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hXc : ∀ c, ¬X =ᵐ[P] fun _ ↦ c)
    (hind : IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P) :
    ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧ 0 < r ∧
      HasLaw X (gammaMeasure a r) P ∧ HasLaw Y (gammaMeasure b r) P := by
  obtain ⟨hc, hc1, hdc, hcd⟩ := moments_div_add hX hY hXY hXpos hYpos hXc
  set c := ∫ ω, X ω / (X ω + Y ω) ∂P
  set d := ∫ ω, (X ω / (X ω + Y ω)) ^ 2 ∂P
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω := hXpos.mono fun _ h ↦ h.le
  have hY0 : ∀ᵐ ω ∂P, 0 ≤ Y ω := hYpos.mono fun _ h ↦ h.le
  have hU : AEMeasurable (X + Y) P := hX.add hY
  have hU0 : ∀ᵐ ω ∂P, 0 ≤ (X + Y) ω := by
    filter_upwards [hX0, hY0] with ω h1 h2
    exact add_nonneg h1 h2
  have hUlim : Tendsto (cgf (X + Y) P) (𝓝[<] 0) (𝓝 0) :=
    tendsto_cgf_nhdsLT_zero (by norm_num) (integrable_exp_mul_of_ge (-1) 0 (by norm_num) hU hU0)
  -- `w = cgf (X + Y)` solves `w'' = κ w'²` with `κ = (d - c²) / (c - d) > 0`.
  set k := (d - c ^ 2) / (c - d) with hk
  have hk0 : 0 < k := div_pos (by linarith) (by linarith)
  have han : AnalyticOnNhd ℝ (cgf (X + Y) P) (Iio 0) :=
    analyticOnNhd_cgf.mono fun t ht ↦ Iio_subset_interior_integrableExpSet 0 hU hU0 ht
  obtain ⟨r, hr, hwr⟩ := exists_eq_neg_mul_log_of_deriv_deriv_eq hk0 han.differentiableOn
    han.deriv.differentiableOn
    (fun t ht ↦ deriv_cgf_pos ((hXpos.and hYpos).mono fun _ h ↦ add_pos h.1 h.2)
      (Iio_subset_interior_integrableExpSet 0 hU hU0 ht)) hUlim fun t ht ↦ by
      have h := deriv_deriv_cgf_add_eq hX hY hXY hind hXpos hYpos ht
      have : c - d ≠ 0 := by linarith
      rw [hk]
      field_simp
      linear_combination h
  -- `cgf X = c · cgf (X + Y)` and `cgf Y = (1 - c) · cgf (X + Y)` on `(-∞, 0)`.
  have hx : ∀ t < 0, cgf X P t = c * cgf (X + Y) P t := fun t ht ↦ by
    have hanX : AnalyticOnNhd ℝ (cgf X P) (Iio 0) :=
      analyticOnNhd_cgf.mono fun t ht ↦ Iio_subset_interior_integrableExpSet 0 hX hX0 ht
    refine eqOn_Iio_of_deriv_eq (g := fun s ↦ c * cgf (X + Y) P s) hanX.differentiableOn
      (han.differentiableOn.const_mul c) (fun s hs ↦ ?_)
      (tendsto_cgf_nhdsLT_zero (by norm_num) (integrable_exp_mul_of_ge (-1) 0 (by norm_num) hX hX0))
      (by simpa using hUlim.const_mul c) ht
    rw [deriv_cgf_eq_mul hX hY hXY hind hXpos hYpos hs, deriv_const_mul_field']
  have hy : ∀ t < 0, cgf Y P t = (1 - c) * cgf (X + Y) P t := fun t ht ↦ by
    have h := hXY.cgf_add (integrable_exp_mul_of_ge t 0 ht.le hX hX0)
      (integrable_exp_mul_of_ge t 0 ht.le hY hY0)
    rw [hx t ht] at h
    linear_combination -1 * h
  have hb : 0 < (1 - c) * k⁻¹ := mul_pos (by linarith) (inv_pos.2 hk0)
  refine ⟨c * k⁻¹, (1 - c) * k⁻¹, r, by positivity, hb, hr,
    hasLaw_gammaMeasure_of_cgf_eq hX hX0 (by positivity) hr fun t ht ↦ ?_,
    hasLaw_gammaMeasure_of_cgf_eq hY hY0 hb hr fun t ht ↦ ?_⟩
  · rw [hx t ht, hwr t ht]
    ring
  · rw [hy t ht, hwr t ht]
    ring

/-- **Lukacs' characterization of the gamma law** (E. Lukacs, 1955). Let `X` and `Y` be
independent and almost surely positive, with `X` not almost surely constant. Then `X / (X + Y)`
is independent of `X + Y` if and only if `X` and `Y` are gamma distributed with a common rate. -/
theorem indepFun_div_add_add_iff (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXY : IndepFun X Y P) (hXpos : ∀ᵐ ω ∂P, 0 < X ω) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hXc : ∀ c, ¬X =ᵐ[P] fun _ ↦ c) :
    IndepFun (fun ω ↦ X ω / (X ω + Y ω)) (fun ω ↦ X ω + Y ω) P ↔
      ∃ a b r : ℝ, 0 < a ∧ 0 < b ∧ 0 < r ∧
        HasLaw X (gammaMeasure a r) P ∧ HasLaw Y (gammaMeasure b r) P := by
  refine ⟨exists_hasLaw_gammaMeasure_of_indepFun_div_add hX hY hXY hXpos hYpos hXc, ?_⟩
  rintro ⟨a, b, r, ha, hb, hr, hXa, hYb⟩
  exact indepFun_div_add_of_hasLaw_gammaMeasure ha hb hr hXY hXa hYb

end Lukacs

end TauCeti.Probability

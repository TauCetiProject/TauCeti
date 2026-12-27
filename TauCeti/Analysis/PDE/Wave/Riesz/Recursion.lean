/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Riesz.Holomorphy
public import TauCeti.Analysis.PDE.Wave.Operator
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Prod
import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod
import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
import TauCeti.MeasureTheory.Measure.Prod

/-!
# The recursion `□R(α + 2) = R(α)` for Riesz functions

On Minkowski space `ℝ × E`, `n = dim E ≥ 1`, with `γ(t, x) = t² - ‖x‖²` and the wave operator
`□ = ∂ₜ² - Δ` (`TauCeti.waveOp`), the Riesz functions `R(α)` of
`TauCeti.Minkowski.rieszFunction` satisfy `□R(α + 2) = R(α)`. This file proves the identity in
the weak form, against compactly supported `C²` functions, on the whole half-plane `Re α > n - 1`
where `R(α)` is locally integrable, for both the future and the past Riesz functions. It is the
recursion by which Riesz's method continues `α ↦ ∫ R(α) φ` to an entire function, through
`∫ R(α) φ = ∫ R(α + 2k) □ᵏφ`. The file also records the pointwise derivative recursion
`2 (α - 2) ∂R(α) = R(α - 2) ∂γ` inside the cones.

## Main results

All declarations are in the namespace `TauCeti.Minkowski`.

* `integral_rieszFunction_add_two_mul_waveOp`: `∫ R(α + 2) □φ = ∫ R(α) φ` for `Re α > n - 1`.
* `integral_rieszFunction_add_two_neg_fst_mul_waveOp`: the same for the past Riesz functions
  `R₋(α)(t, x) = R(α)(-t, x)`.
* `two_mul_sub_two_mul_fderiv_rieszFunction`,
  `two_mul_sub_two_mul_fderiv_rieszFunction_neg_fst`: `2 (α - 2) ∂ᵥR(α) = R(α - 2) ∂ᵥγ` inside
  the future cone, and its past analogue, for every `α ∈ ℂ`, where `γ` is
  `TauCeti.minkowskiNormSq`.

## Implementation notes

Write `R(α + 2) = C(α + 2, n) γ^a` on the future cone with `a = (α - n + 1)/2`. For `Re a > 1`
the cone power `γ^a`, extended by zero, is differentiable everywhere, since `|γ^a| ≤ |γ|^{Re a}`
vanishes to order greater than one on the light cone. For `Re a > 3` it is therefore `C²`, which
allows two integrations by parts along each coordinate direction
(`TauCeti.integral_bilinear_fderiv_fderiv_apply_eq_integral_fderiv_fderiv_apply`), and the
classical computation `□γ^a = 2a(2a + n - 1) γ^{a-1}` together with
`C(α, n) = α (α - n + 1) C(α + 2, n)` gives the identity for `Re α > n + 5`. Both sides are
holomorphic in `α` on the half-plane `Re α > n - 1`
(`TauCeti.Minkowski.analyticOnNhd_integral_rieszFunction_mul`), so the identity theorem extends
it there. The past case follows by the time reversal `(t, x) ↦ (-t, x)`, which commutes with `□`.

## References

* C. Bär, N. Ginoux and F. Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*,
  EMS, 2007, Lemma 1.2.2 and Proposition 1.2.4.
* M. Riesz, *L'intégrale de Riemann–Liouville et le problème de Cauchy*, Acta Math. **81**
  (1949), 1–223.
-/

public section

noncomputable section

open Asymptotics Complex Filter MeasureTheory Module Set
open scoped InnerProductSpace Laplacian Topology

namespace TauCeti.Minkowski

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The power `γ^b` of `γ(t, x) = t² - ‖x‖²` on the interior of the future cone, extended by `0`. -/
private def conePow (b : ℂ) (p : ℝ × E) : ℂ :=
  if ‖p.2‖ < p.1 then ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ^ b else 0

omit [InnerProductSpace ℝ E] in
private theorem conePow_of_norm_lt {b : ℂ} {p : ℝ × E} (hp : ‖p.2‖ < p.1) :
    conePow b p = ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ^ b :=
  ite_eq_left hp

omit [InnerProductSpace ℝ E] in
private theorem conePow_of_le {b : ℂ} {p : ℝ × E} (hp : p.1 ≤ ‖p.2‖) : conePow b p = 0 :=
  ite_eq_right hp.not_gt

/-- Inside the future cone the cone power `γ^b` is differentiable for every `b`, with derivative
`v ↦ -2 b γ^{b-1} η(p, v)`. -/
private theorem hasFDerivAt_conePow_of_norm_lt (b : ℂ) {p : ℝ × E} (hp : ‖p.2‖ < p.1) :
    HasFDerivAt (conePow b) ((-2 • lorentzForm p).smulRight (b * conePow (b - 1) p)) p := by
  have hd := (hasStrictDerivAt_cpow_const (c := b)
    (ofReal_mem_slitPlane.mpr ((minkowskiNormSq_def p).symm ▸ sq_sub_sq_norm_pos hp))
    ).hasDerivAt.comp_ofReal.hasFDerivAt.comp p (hasFDerivAt_minkowskiNormSq p)
  refine (hd.congr_of_eventuallyEq ?_).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  · filter_upwards [(isOpen_lt continuous_snd.norm continuous_fst).mem_nhds hp] with q hq
    simp [conePow_of_norm_lt hq, minkowskiNormSq_def]
  · simp [conePow_of_norm_lt hp, minkowskiNormSq_def]
    ring

/-- For `Re b > 1`, the cone power `γ^b` is differentiable everywhere, with derivative
`v ↦ -2 b γ^{b-1} η(p, v)`; across the light cone both sides vanish. -/
private theorem hasFDerivAt_conePow {b : ℂ} (hb : 1 < b.re) (p : ℝ × E) :
    HasFDerivAt (conePow b) ((-2 • lorentzForm p).smulRight (b * conePow (b - 1) p)) p := by
  rcases lt_trichotomy ‖p.2‖ p.1 with hp | hp | hp
  · exact hasFDerivAt_conePow_of_norm_lt b hp
  · -- On the light cone `γ(p) = 0`, and `‖γ^b‖ ≤ |γ|^{Re b - 1} |γ| = o(‖q - p‖)`.
    rw [conePow_of_le hp.ge, mul_zero, ContinuousLinearMap.smulRight_zero]
    have hγp : p.1 ^ 2 - ‖p.2‖ ^ 2 = 0 := by rw [hp]; ring
    have hbound (q : ℝ × E) : ‖conePow b q‖ ≤
        ‖|q.1 ^ 2 - ‖q.2‖ ^ 2| ^ (b.re - 1) * |q.1 ^ 2 - ‖q.2‖ ^ 2|‖ := by
      rcases lt_or_ge ‖q.2‖ q.1 with hq | hq
      · have hpos := sq_sub_sq_norm_pos hq
        rw [conePow_of_norm_lt hq, norm_cpow_eq_rpow_re_of_pos hpos, abs_of_pos hpos,
          ← Real.rpow_add_one hpos.ne', sub_add_cancel, Real.norm_of_nonneg (by positivity)]
      · rw [conePow_of_le hq, norm_zero]
        exact norm_nonneg _
    have hO : (fun q : ℝ × E ↦ |q.1 ^ 2 - ‖q.2‖ ^ 2|) =O[𝓝 p] fun q ↦ ‖q - p‖ := by
      simpa [hγp, minkowskiNormSq_def] using
        (hasFDerivAt_minkowskiNormSq p).isBigO_sub.norm_left.norm_right
    have hT : Tendsto (fun q : ℝ × E ↦ |q.1 ^ 2 - ‖q.2‖ ^ 2| ^ (b.re - 1)) (𝓝 p) (𝓝 0) := by
      have hc : Continuous fun q : ℝ × E ↦ |q.1 ^ 2 - ‖q.2‖ ^ 2| ^ (b.re - 1) :=
        (by fun_prop : Continuous fun q : ℝ × E ↦ |q.1 ^ 2 - ‖q.2‖ ^ 2|).rpow_const
          fun _ ↦ Or.inr (by linarith)
      simpa [hγp, Real.zero_rpow (by linarith : b.re - 1 ≠ 0)] using hc.tendsto p
    have ho : (fun q : ℝ × E ↦ |q.1 ^ 2 - ‖q.2‖ ^ 2| ^ (b.re - 1) * |q.1 ^ 2 - ‖q.2‖ ^ 2|)
        =o[𝓝 p] fun q ↦ q - p :=
      isLittleO_norm_right.mp (by simpa using ((isLittleO_one_iff ℝ).mpr hT).mul_isBigO hO)
    refine HasFDerivAt.of_isLittleO ?_
    simpa [conePow_of_le hp.ge] using (isBigO_of_le _ hbound).trans_isLittleO ho
  · have h0 : conePow (b - 1) p = 0 := conePow_of_le hp.le
    rw [h0, mul_zero, ContinuousLinearMap.smulRight_zero]
    refine (hasFDerivAt_const (0 : ℂ) p).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_snd.norm).mem_nhds hp] with q hq
    exact conePow_of_le hq.le

/-- The Riesz function is the Riesz constant times the cone power `γ^{(α-n-1)/2}`. -/
private theorem rieszFunction_eq_mul_conePow (α : ℂ) (p : ℝ × E) :
    rieszFunction α p = rieszConst (finrank ℝ E) α * conePow ((α - finrank ℝ E - 1) / 2) p := by
  rcases lt_or_ge ‖p.2‖ p.1 with hp | hp
  · rw [rieszFunction_of_norm_lt hp, conePow_of_norm_lt hp]
  · rw [rieszFunction_of_le hp, conePow_of_le hp, mul_zero]

/-- **The derivative recursion of the Riesz functions.** Inside the future cone,
`2 (α - 2) ∂ᵥR(α) = R(α - 2) ∂ᵥγ` for every `α ∈ ℂ` and every direction `v`, where
`γ(t, x) = t² - ‖x‖²` is `TauCeti.minkowskiNormSq`. -/
theorem two_mul_sub_two_mul_fderiv_rieszFunction (α : ℂ) {p : ℝ × E} (hp : ‖p.2‖ < p.1)
    (v : ℝ × E) :
    2 * (α - 2) * fderiv ℝ (rieszFunction α) p v =
      rieszFunction (α - 2) p * fderiv ℝ minkowskiNormSq p v := by
  have hR : rieszFunction (E := E) α = fun q ↦
      rieszConst (finrank ℝ E) α * conePow ((α - finrank ℝ E - 1) / 2) q :=
    funext (rieszFunction_eq_mul_conePow α)
  rw [hR, ((hasFDerivAt_conePow_of_norm_lt _ hp).const_mul _).fderiv,
    (hasFDerivAt_minkowskiNormSq p).fderiv, rieszFunction_eq_mul_conePow,
    rieszConst_eq_mul_rieszConst_add_two _ (α - 2), sub_add_cancel,
    show (α - 2 - finrank ℝ E - 1) / 2 = (α - finrank ℝ E - 1) / 2 - 1 by ring]
  simp
  ring

/-- The derivative recursion for the past Riesz functions `R₋(α)(t, x) = R(α)(-t, x)`: inside
the past cone, `2 (α - 2) ∂ᵥR₋(α) = R₋(α - 2) ∂ᵥγ`. -/
theorem two_mul_sub_two_mul_fderiv_rieszFunction_neg_fst (α : ℂ) {p : ℝ × E}
    (hp : ‖p.2‖ < -p.1) (v : ℝ × E) :
    2 * (α - 2) * fderiv ℝ (fun q : ℝ × E ↦ rieszFunction α (-q.1, q.2)) p v =
      rieszFunction (α - 2) (-p.1, p.2) * fderiv ℝ minkowskiNormSq p v := by
  have h := two_mul_sub_two_mul_fderiv_rieszFunction α (p := (-p.1, p.2)) hp (-v.1, v.2)
  rw [fderiv_comp_neg_fst, (hasFDerivAt_minkowskiNormSq p).fderiv]
  rw [(hasFDerivAt_minkowskiNormSq _).fderiv] at h
  simpa using h

private theorem continuous_conePow {b : ℂ} (hb : 1 < b.re) : Continuous (conePow (E := E) b) :=
  continuous_iff_continuousAt.mpr fun p ↦ (hasFDerivAt_conePow hb p).continuousAt

/-- The second derivative of the cone power `γ^b` twice along `v`:
`b (-2 η(v, v) γ^{b-1} + 4 (b - 1) η(p, v)² γ^{b-2})`. -/
private def conePowSecond (b : ℂ) (v p : ℝ × E) : ℂ :=
  b * (-2 * lorentzForm v v * conePow (b - 1) p +
    4 * (b - 1) * (lorentzForm p v : ℂ) ^ 2 * conePow (b - 2) p)

private theorem continuous_conePowSecond {b : ℂ} (hb : 3 < b.re) (v : ℝ × E) :
    Continuous (conePowSecond b v) := by
  have := continuous_conePow (E := E) (b := b - 1) (by simp; linarith)
  have := continuous_conePow (E := E) (b := b - 2) (by simp; linarith)
  unfold conePowSecond
  fun_prop

/-- For `Re b > n + 1`, the cone power `γ^b` is `Cⁿ`. -/
private theorem contDiff_conePow {n : ℕ} {b : ℂ} (hb : n + 1 < b.re) :
    ContDiff ℝ n (conePow (E := E) b) := by
  induction n generalizing b with
  | zero => exact contDiff_zero.mpr (continuous_conePow (by simpa using hb))
  | succ n ih =>
    push_cast at hb
    refine contDiff_succ_iff_hasFDerivAt.mpr ⟨_, ?_, hasFDerivAt_conePow (by linarith)⟩
    exact (by fun_prop : ContDiff ℝ n fun p : ℝ × E ↦ -2 • lorentzForm p).smulRight
      (contDiff_const.mul (ih (b := b - 1) (by simp; linarith)))

/-- The derivative along `v` of `∂ᵥγ^b = -2 η(·, v) b γ^{b-1}`, for `Re b > 2`, is
`conePowSecond b v`. -/
private theorem hasLineDerivAt_conePowSecond {b : ℂ} (hb : 2 < b.re) (p v : ℝ × E) :
    HasLineDerivAt ℝ (fun q ↦ ((-2 * lorentzForm q v : ℝ) : ℂ) * (b * conePow (b - 1) q))
      (conePowSecond b v p) p v := by
  have hL : HasFDerivAt (fun q : ℝ × E ↦ ((-2 * lorentzForm q v : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (-2 • lorentzForm.flip v)) p :=
    (Complex.ofRealCLM.comp (-2 • lorentzForm.flip v)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ by simp)
  have h := (hL.mul ((hasFDerivAt_conePow (b := b - 1) (by simp; linarith) p).const_mul b)
    ).hasLineDerivAt v
  convert h using 1
  simp only [conePowSecond, show b - 1 - 1 = b - 2 by ring]
  simp
  ring

/-- For `Re b > 3`, the second derivative of `γ^b` twice along `v` is `conePowSecond b v`. -/
private theorem fderiv_fderiv_conePow {b : ℂ} (hb : 3 < b.re) (p v : ℝ × E) :
    fderiv ℝ (fderiv ℝ (conePow b)) p v v = conePowSecond b v p := by
  have hF : (fun q ↦ fderiv ℝ (conePow b) q v) =
      fun q ↦ ((-2 * lorentzForm q v : ℝ) : ℂ) * (b * conePow (b - 1) q) := by
    funext q
    simp [(hasFDerivAt_conePow (by linarith) q).fderiv]
  have h := (((contDiff_conePow (n := 2) (by norm_num; linarith)).contDiffAt
    (x := p)).hasFDerivAt_fderiv_apply le_rfl v).hasLineDerivAt v
  rw [hF] at h
  simpa using h.unique (hasLineDerivAt_conePowSecond (by linarith) p v)

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The wave operator of a `C²` function on `ℝ × E` in terms of its second derivatives:
`□φ = ∂²φ((1, 0), (1, 0)) - ∑ᵢ ∂²φ((0, eᵢ), (0, eᵢ))` for an orthonormal basis `e` of `E`. -/
private theorem waveOp_eq_iteratedFDeriv {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {φ : ℝ × E → ℂ} (hφ : ContDiff ℝ 2 φ) (p : ℝ × E) :
    waveOp (fun t x ↦ φ (t, x)) p.1 p.2 = iteratedFDeriv ℝ 2 φ p ![(1, 0), (1, 0)] -
      ∑ i, iteratedFDeriv ℝ 2 φ p ![(0, e i), (0, e i)] := by
  have ht := (hφ.contDiffAt (x := (0, p.2) + p.1 • (1, 0))).deriv_deriv_comp_add_smul
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, zero_add,
    add_zero] at ht
  rw [waveOp_def, ht, hφ.contDiffAt.laplacian_comp_prodMk_eq_sum e]
  simp [iteratedFDeriv_two_apply]

/-- Reversing time commutes with the wave operator: for `ψ(t, x) = φ(-t, x)`,
`□ψ(t, x) = □φ(-t, x)`. -/
private theorem waveOp_comp_neg_fst (φ : ℝ × E → ℂ) (t : ℝ) (x : E) :
    waveOp (fun t x ↦ φ (-t, x)) t x = waveOp (fun t x ↦ φ (t, x)) (-t) x := by
  have h := iteratedDeriv_comp_neg 2 (fun s ↦ φ (s, x)) t
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h
  rw [waveOp_def, waveOp_def, h]
  simp

/-- Summing the second derivatives of `γ^b` with the signs of `□`:
`□γ^b = 2b(2b + n - 1) γ^{b-1}` on the interior of the future cone, `0` elsewhere. -/
private theorem conePowSecond_sub_sum (b : ℂ) (p : ℝ × E) :
    conePowSecond b (1, 0) p - ∑ i, conePowSecond b (0, stdOrthonormalBasis ℝ E i) p =
      2 * b * (2 * b + finrank ℝ E - 1) * conePow (b - 1) p := by
  have hγ : ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) * conePow (b - 2) p = conePow (b - 1) p := by
    rcases lt_or_ge ‖p.2‖ p.1 with hp | hp
    · have hne : ((p.1 ^ 2 - ‖p.2‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.mpr (sq_sub_sq_norm_pos hp).ne'
      rw [conePow_of_norm_lt hp, conePow_of_norm_lt hp,
        show b - 1 = b - 2 + 1 by ring, cpow_add _ _ hne, cpow_one, mul_comm]
    · rw [conePow_of_le hp, conePow_of_le hp, mul_zero]
  have hsum : ∑ i, (⟪p.2, stdOrthonormalBasis ℝ E i⟫_ℝ : ℂ) ^ 2 = (‖p.2‖ ^ 2 : ℝ) := by
    rw [← (stdOrthonormalBasis ℝ E).sum_sq_inner_left p.2]
    push_cast
    rfl
  have hterm (i : Fin (finrank ℝ E)) : conePowSecond b (0, stdOrthonormalBasis ℝ E i) p =
      -2 * b * conePow (b - 1) p +
        4 * b * (b - 1) * conePow (b - 2) p * (⟪p.2, stdOrthonormalBasis ℝ E i⟫_ℝ : ℂ) ^ 2 := by
    simp [conePowSecond]
    ring
  simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [conePowSecond, lorentzForm_apply]
  push_cast at hγ ⊢
  simp only [inner_zero_right, ofReal_zero]
  linear_combination (4 * b * (b - 1)) * hγ

variable [MeasurableSpace E] [BorelSpace E]

/-- Integration by parts twice along a direction `v`: for `Re b > 3` and a compactly supported
`C²` function `φ`, `∫ γ^b ∂_v²φ = ∫ (∂_v² γ^b) φ`. -/
private theorem integral_conePow_mul_iteratedFDeriv {ν : Measure (ℝ × E)} [ν.IsAddHaarMeasure]
    {b : ℂ} (hb : 3 < b.re) {φ : ℝ × E → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (v : ℝ × E) :
    ∫ p, conePow b p * iteratedFDeriv ℝ 2 φ p ![v, v] ∂ν = ∫ p, conePowSecond b v p * φ p ∂ν := by
  have h := integral_bilinear_fderiv_fderiv_apply_eq_integral_fderiv_fderiv_apply (μ := ν)
    (ContinuousLinearMap.mul ℝ ℂ)
    (fun p _ ↦ (contDiff_conePow (n := 2) (b := b) (by norm_num; linarith)).contDiffAt) hφ hc v v
  simpa [iteratedFDeriv_two_apply, fderiv_fderiv_conePow hb] using h

/-- For `Re b > 3`, `∫ γ^b □φ = ∫ 2b(2b + n - 1) γ^{b-1} φ`. -/
private theorem integral_conePow_mul_waveOp {ν : Measure (ℝ × E)} [ν.IsAddHaarMeasure]
    {b : ℂ} (hb : 3 < b.re) {φ : ℝ × E → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ p, conePow b p * waveOp (fun t x ↦ φ (t, x)) p.1 p.2 ∂ν =
      ∫ p, 2 * b * (2 * b + finrank ℝ E - 1) * conePow (b - 1) p * φ p ∂ν := by
  set e := stdOrthonormalBasis ℝ E
  set D : ℝ × E → ℝ × E → ℂ := fun v p ↦ iteratedFDeriv ℝ 2 φ p ![v, v]
  have cG := continuous_conePow (E := E) (b := b) (by linarith)
  have hD (v : ℝ × E) : Integrable (fun p ↦ conePow b p * D v p) ν :=
    (cG.mul (hφ.continuous_iteratedFDeriv_apply le_rfl ![v, v])).integrable_of_hasCompactSupport
      (hc.iteratedFDeriv_apply (𝕜 := ℝ) ![v, v]).mul_left
  have hS (v : ℝ × E) : Integrable (fun p ↦ conePowSecond b v p * φ p) ν :=
    ((continuous_conePowSecond hb v).mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left
  calc ∫ p, conePow b p * waveOp (fun t x ↦ φ (t, x)) p.1 p.2 ∂ν
      = ∫ p, (conePow b p * D (1, 0) p - ∑ i, conePow b p * D (0, e i) p) ∂ν := by
        simp only [D, waveOp_eq_iteratedFDeriv e hφ, mul_sub, Finset.mul_sum]
    _ = ∫ p, conePow b p * D (1, 0) p ∂ν - ∑ i, ∫ p, conePow b p * D (0, e i) p ∂ν := by
        rw [integral_sub (hD _) (integrable_finsetSum _ fun i _ ↦ hD _),
          integral_finsetSum _ fun i _ ↦ hD _]
    _ = ∫ p, conePowSecond b (1, 0) p * φ p ∂ν -
          ∑ i, ∫ p, conePowSecond b (0, e i) p * φ p ∂ν := by
        simp only [D, integral_conePow_mul_iteratedFDeriv hb hφ hc]
    _ = ∫ p, (conePowSecond b (1, 0) p - ∑ i, conePowSecond b (0, e i) p) * φ p ∂ν := by
        rw [← integral_finsetSum _ fun i _ ↦ hS _, ← integral_sub (hS _)
          (integrable_finsetSum _ fun i _ ↦ hS _)]
        simp_rw [sub_mul, Finset.sum_mul]
    _ = _ := by simp_rw [e, conePowSecond_sub_sum]

/-- The recursion `∫ R(α + 2) □φ = ∫ R(α) φ` for `Re α > n + 5`, where `R(α + 2)` is `C²` and
it follows from integration by parts. -/
private theorem integral_rieszFunction_add_two_mul_waveOp_of_lt {ν : Measure (ℝ × E)}
    [ν.IsAddHaarMeasure] {α : ℂ} (hα : (finrank ℝ E : ℝ) + 5 < α.re) {φ : ℝ × E → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ p, rieszFunction (α + 2) p * waveOp (fun t x ↦ φ (t, x)) p.1 p.2 ∂ν =
      ∫ p, rieszFunction α p * φ p ∂ν := by
  set a := (α - finrank ℝ E + 1) / 2 with ha_def
  have ha : 3 < a.re := by simp [a]; linarith
  have h2 : (α + 2 - finrank ℝ E - 1) / 2 = a := by ring
  have h0 : (α - finrank ℝ E - 1) / 2 = a - 1 := by ring
  calc ∫ p, rieszFunction (α + 2) p * waveOp (fun t x ↦ φ (t, x)) p.1 p.2 ∂ν
      = ∫ p, rieszConst (finrank ℝ E) (α + 2) *
          (conePow a p * waveOp (fun t x ↦ φ (t, x)) p.1 p.2) ∂ν := by
        simp_rw [rieszFunction_eq_mul_conePow, h2, mul_assoc]
    _ = rieszConst (finrank ℝ E) (α + 2) * (2 * a * (2 * a + finrank ℝ E - 1)) *
          ∫ p, conePow (a - 1) p * φ p ∂ν := by
        rw [integral_const_mul, integral_conePow_mul_waveOp ha hφ hc]
        simp_rw [mul_assoc, integral_const_mul]
    _ = rieszConst (finrank ℝ E) α * ∫ p, conePow (a - 1) p * φ p ∂ν := by
        rw [rieszConst_eq_mul_rieszConst_add_two _ α, ha_def]
        ring
    _ = ∫ p, rieszFunction α p * φ p ∂ν := by
        rw [← integral_const_mul]
        simp_rw [rieszFunction_eq_mul_conePow, h0, mul_assoc]

/-- **The recursion of the Riesz functions against the wave operator.** For `Re α > n - 1` and a
compactly supported `C²` function `φ` on Minkowski space `ℝ × E`, `n = dim E ≥ 1`,
`∫ R(α + 2) □φ = ∫ R(α) φ` with `□ = ∂ₜ² - Δ` (`TauCeti.waveOp`), for Lebesgue measure in `t` and
any Haar measure `μ` in `x`. That is, `□R(α + 2) = R(α)` as distributions throughout the half-plane
where both Riesz functions are locally integrable. -/
theorem integral_rieszFunction_add_two_mul_waveOp [Nontrivial E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re) {φ : ℝ × E → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ p, rieszFunction (α + 2) p * waveOp (fun t x ↦ φ (t, x)) p.1 p.2 ∂(volume.prod μ) =
      ∫ p, rieszFunction α p * φ p ∂(volume.prod μ) := by
  set W : ℝ × E → ℂ := fun p ↦ waveOp (fun t x ↦ φ (t, x)) p.1 p.2
  set e := stdOrthonormalBasis ℝ E
  have hW : W = fun p ↦ iteratedFDeriv ℝ 2 φ p ![(1, 0), (1, 0)] -
      ∑ i, iteratedFDeriv ℝ 2 φ p ![(0, e i), (0, e i)] :=
    funext (waveOp_eq_iteratedFDeriv e hφ)
  have cW : Continuous W := by
    have := hφ.continuous_iteratedFDeriv (m := 2) le_rfl
    rw [hW]
    fun_prop
  have sW : HasCompactSupport W := (hc.iteratedFDeriv (𝕜 := ℝ) 2).mono' fun p hp ↦
    subset_tsupport _ fun h ↦ hp (by simp [hW, h])
  -- Both sides are holomorphic on the half-plane `Re α > n - 1`.
  have hL : AnalyticOnNhd ℂ (fun α ↦ ∫ p, rieszFunction (α + 2) p * W p ∂(volume.prod μ))
      {α | (finrank ℝ E : ℝ) - 1 < α.re} :=
    (analyticOnNhd_integral_rieszFunction_mul cW sW).comp
      (analyticOnNhd_id.add analyticOnNhd_const) fun α (hα : (finrank ℝ E : ℝ) - 1 < α.re) ↦
        show (finrank ℝ E : ℝ) - 1 < (α + 2).re by simp; linarith
  have hR := analyticOnNhd_integral_rieszFunction_mul (μ := μ) hφ.continuous hc
  -- They agree for `Re α > n + 5`, so on the whole half-plane.
  have h₀ : (finrank ℝ E : ℝ) + 5 < ((finrank ℝ E : ℂ) + 6).re := by simp; norm_num
  refine hL.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := (finrank ℝ E : ℂ) + 6) (by simp; linarith) ?_ hα
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h₀] with z hz using
    integral_rieszFunction_add_two_mul_waveOp_of_lt hz hφ hc

/-- **The recursion of the past Riesz functions against the wave operator.** For
`Re α > n - 1` and a compactly supported `C²` function `φ`, the past Riesz functions
`R₋(α)(t, x) = R(α)(-t, x)` satisfy `∫ R₋(α + 2) □φ = ∫ R₋(α) φ`. -/
theorem integral_rieszFunction_add_two_neg_fst_mul_waveOp [Nontrivial E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {α : ℂ} (hα : (finrank ℝ E : ℝ) - 1 < α.re) {φ : ℝ × E → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ p, rieszFunction (α + 2) (-p.1, p.2) * waveOp (fun t x ↦ φ (t, x)) p.1 p.2
        ∂(volume.prod μ) = ∫ p, rieszFunction α (-p.1, p.2) * φ p ∂(volume.prod μ) := by
  let e := LinearIsometryEquiv.negFst ℝ ℝ E
  have he := LinearIsometryEquiv.measurePreserving_negFst (R := ℝ) (volume : Measure ℝ) μ
  have hψ : ContDiff ℝ 2 (φ ∘ e) := hφ.comp e.contDiff
  have key := integral_rieszFunction_add_two_mul_waveOp (μ := μ) hα hψ
    (hc.comp_homeomorph e.toHomeomorph)
  have h₁ := he.integral_comp e.toHomeomorph.measurableEmbedding
    fun p ↦ rieszFunction (α + 2) p * waveOp (fun t x ↦ (φ ∘ e) (t, x)) p.1 p.2
  have h₂ := he.integral_comp e.toHomeomorph.measurableEmbedding
    fun p ↦ rieszFunction α p * (φ ∘ e) p
  simp only [e, Function.comp_apply, LinearIsometryEquiv.negFst_apply, waveOp_comp_neg_fst φ,
    neg_neg, Prod.mk.eta] at h₁ h₂ key
  rw [h₁, key, ← h₂]

end FiniteDimensional

end TauCeti.Minkowski

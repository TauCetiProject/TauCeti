/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FokkerPlanck.Generator
import TauCeti.Analysis.Calculus.FDeriv.Hessian.HilbertSchmidt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# The weighted elliptic estimate for the generator of a Gibbs law

Let `Φ` be a potential of class `C²` on a finite-dimensional real inner product space, with Gibbs
law `μ_Φ = e^{-Φ} dx / Z` and generator `T v = Δ v - ⟪∇Φ, ∇v⟫` (`TauCeti.gibbsGenerator`). If the
Hessian of `Φ` is controlled by its gradient, `‖D²Φ‖ ≤ c (1 + ‖∇Φ‖)`, then for `β > 0` the resolvent
equation `v - a - β⁻¹ T v = g` controls two derivatives of `v` in `L²(μ_Φ)`, with a weight on the
first:

`∫ ‖D²v‖² dμ_Φ + ∫ ‖∇Φ‖² ‖∇v‖² dμ_Φ ≤ C ∫ (v - a - β⁻¹ T v)² dμ_Φ`

for every compactly supported `v` of class `C³` and every constant `a`, with an explicit `C`
depending only on the dimension, `c` and `β` (`TauCeti.gibbs_elliptic_estimate`). For
`a = ∫ v dμ_Φ` the right side is `C` times the squared norm of `(1 - β⁻¹ T) (v - ∫ v dμ_Φ)`.

In the hypocoercivity method of Dolbeault, Mouhot and Schmeiser for the kinetic Langevin dynamics,
`β⁻¹ T` is the operator `PA²P` on functions of the position. This estimate bounds the operator
`A²P (1 - PA²P)⁻¹`, whose norm enters the rate of convergence to equilibrium.

The proof combines three integrations by parts from `TauCeti.Analysis.PDE.FokkerPlanck.Generator`.
The Dirichlet form gives `∫ (v - a)² + 2 β⁻¹ ∫ ‖∇v‖² + β⁻² ∫ (T v)² = ∫ g²`. The Bochner identity
`∫ (T v)² = ∫ ‖D(∇v)‖_HS² + ∫ ⟪D(∇Φ) ∇v, ∇v⟫` bounds the Hessian of `v` up to a term in
`‖∇Φ‖ ‖∇v‖²`. That term is absorbed by the weighted bound
`∫ ‖∇Φ‖² w² dμ_Φ ≤ 2 (c' + c'²) ∫ w² dμ_Φ + 8 ∫ ‖∇w‖² dμ_Φ`, valid when `ΔΦ ≤ c' (1 + ‖∇Φ‖)`
(`TauCeti.integral_norm_gradient_sq_mul_sq_le`), applied to the partial derivatives of `v`.

No Poincaré inequality for `μ_Φ`, lower bound on `Φ` or integrability of `e^{-Φ}` is needed: the
identity term of `1 - β⁻¹ T` takes their place, and when `e^{-Φ}` is not integrable `μ_Φ` is zero.

## Main results

* `TauCeti.integral_norm_gradient_sq_mul_sq_le`: the weighted bound for `∫ ‖∇Φ‖² w² dμ_Φ`.
* `TauCeti.gibbs_elliptic_estimate`: the weighted elliptic estimate.

## References

* J. Dolbeault, C. Mouhot and C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828, Proposition 5 and Lemmas 6–8.
* M. Grothaus and P. Stilgenbauer, *Hypocoercivity for Kolmogorov backward evolution equations and
  applications*, J. Funct. Anal. 267 (2014), 3515–3556, Lemmas 5.3–5.5, Proposition 5.6 and
  Lemma 5.7.
* C. Villani, *Hypocoercivity*, Mem. Amer. Math. Soc. 202 (2009), no. 950, Lemma A.18, for the
  weighted bound.
-/

public section

open MeasureTheory InnerProductSpace Laplacian
open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **Villani's weighted bound.** Let `Φ` be of class `C²` with `ΔΦ ≤ c (1 + ‖∇Φ‖)`, and let `w` be
of class `C¹` with compact support. Then
`∫ ‖∇Φ‖² w² dμ_Φ ≤ 2 (c + c²) ∫ w² dμ_Φ + 8 ∫ ‖∇w‖² dμ_Φ`. -/
theorem integral_norm_gradient_sq_mul_sq_le {Φ w : E → ℝ} {c : ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hΔ : ∀ x, Δ Φ x ≤ c * (1 + ‖∇ Φ x‖)) (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    ∫ x, ‖∇ Φ x‖ ^ 2 * w x ^ 2 ∂gibbsMeasure Φ ≤
      2 * (c + c ^ 2) * ∫ x, w x ^ 2 ∂gibbsMeasure Φ +
        8 * ∫ x, ‖∇ w x‖ ^ 2 ∂gibbsMeasure Φ := by
  -- All the integrands are continuous with compact support.
  have := hΦ.continuous_laplacian
  have := hΦ.continuous_gradient two_ne_zero
  have := hw.continuous_gradient one_ne_zero
  have := hw.continuous
  have hint (g : E → ℝ) (hg : Continuous g) : Integrable (fun x ↦ w x * g x) (gibbsMeasure Φ) :=
    (hw.continuous.mul hg).integrable_of_hasCompactSupport hwc.mul_right
  have hA : Integrable (fun x ↦ ‖∇ Φ x‖ ^ 2 * w x ^ 2) (gibbsMeasure Φ) :=
    (hint (fun x ↦ ‖∇ Φ x‖ ^ 2 * w x) (by fun_prop)).congr (ae_of_all _ fun x ↦ by ring)
  have hW : Integrable (fun x ↦ w x ^ 2) (gibbsMeasure Φ) :=
    (hint w hw.continuous).congr (ae_of_all _ fun x ↦ by ring)
  have hG : Integrable (fun x ↦ ‖∇ w x‖ ^ 2) (gibbsMeasure Φ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hwc.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hB : Integrable (fun x ↦ w x ^ 2 * Δ Φ x + 2 * w x * ⟪∇ Φ x, ∇ w x⟫) (gibbsMeasure Φ) :=
    (hint (fun x ↦ w x * Δ Φ x + 2 * ⟪∇ Φ x, ∇ w x⟫) (by fun_prop)).congr
      (ae_of_all _ fun x ↦ by ring)
  -- Pointwise, `w² ΔΦ + 2 w ⟪∇Φ, ∇w⟫ ≤ (c + c²) w² + ‖∇Φ‖² w² / 2 + 4 ‖∇w‖²`.
  have hpt (x : E) : w x ^ 2 * Δ Φ x + 2 * w x * ⟪∇ Φ x, ∇ w x⟫ ≤
      (c + c ^ 2) * w x ^ 2 + 1 / 2 * (‖∇ Φ x‖ ^ 2 * w x ^ 2) + 4 * ‖∇ w x‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hΔ x) (sq_nonneg (w x))
    have h2 : 2 * w x * ⟪∇ Φ x, ∇ w x⟫ ≤ 2 * |w x| * (‖∇ Φ x‖ * ‖∇ w x‖) := by
      have := abs_real_inner_le_norm (∇ Φ x) (∇ w x)
      calc 2 * w x * ⟪∇ Φ x, ∇ w x⟫ ≤ |2 * w x * ⟪∇ Φ x, ∇ w x⟫| := le_abs_self _
        _ = 2 * |w x| * |⟪∇ Φ x, ∇ w x⟫| := by rw [abs_mul, abs_mul, abs_two]
        _ ≤ 2 * |w x| * (‖∇ Φ x‖ * ‖∇ w x‖) := by gcongr
    nlinarith [mul_nonneg (sq_nonneg (‖∇ Φ x‖ / 2 - c)) (sq_nonneg (w x)),
      sq_nonneg (|w x| * ‖∇ Φ x‖ / 2 - 2 * ‖∇ w x‖), sq_abs (w x)]
  have h := integral_mono (g := fun x ↦
    (c + c ^ 2) * w x ^ 2 + 1 / 2 * (‖∇ Φ x‖ ^ 2 * w x ^ 2) + 4 * ‖∇ w x‖ ^ 2) hB
    (((hW.const_mul (c + c ^ 2)).add (hA.const_mul (1 / 2))).add (hG.const_mul 4)) hpt
  rw [← integral_norm_gradient_sq_mul_sq_eq hΦ hw hwc,
    integral_add (f := fun x ↦ (c + c ^ 2) * w x ^ 2 + 1 / 2 * (‖∇ Φ x‖ ^ 2 * w x ^ 2))
      ((hW.const_mul (c + c ^ 2)).add (hA.const_mul (1 / 2))) (hG.const_mul 4),
    integral_add (hW.const_mul (c + c ^ 2)) (hA.const_mul (1 / 2)), integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  linarith

/-- The energy identity of the resolvent equation: for `v` of class `C²` with compact support,
`∫ (v - a - β⁻¹ T v)² dμ_Φ = ∫ (v - a)² dμ_Φ + 2 β⁻¹ ∫ ‖∇v‖² dμ_Φ + β⁻² ∫ (T v)² dμ_Φ`. -/
private theorem integral_sq_sub_inv_mul_gibbsGenerator {Φ v : E → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (a β : ℝ) :
    ∫ x, (v x - a - β⁻¹ * gibbsGenerator Φ v x) ^ 2 ∂gibbsMeasure Φ =
      ∫ x, (v x - a) ^ 2 ∂gibbsMeasure Φ + 2 * β⁻¹ * ∫ x, ‖∇ v x‖ ^ 2 ∂gibbsMeasure Φ +
        β⁻¹ ^ 2 * ∫ x, gibbsGenerator Φ v x ^ 2 ∂gibbsMeasure Φ := by
  have hT := (hΦ.gibbsGenerator hv (m := 0) (by norm_num) (by norm_num)).continuous
  have hTc := hvc.gibbsGenerator Φ
  have hv0 := hv.continuous
  -- The Dirichlet form for `w = v - a`, whose gradient is that of `v`.
  have hD := integral_mul_gibbsGenerator hΦ hv hvc (w := fun x ↦ v x - a)
    fun x _ ↦ ((hv.of_le one_le_two).sub contDiff_const).contDiffAt
  have hgrad (x : E) : ∇ (fun y ↦ v y - a) x = ∇ v x := by
    simpa only [sub_eq_add_neg] using gradient_add_const (f := v) (x := x) (-a)
  simp only [hgrad, real_inner_self_eq_norm_sq] at hD
  -- Integrability: `(v - a)²` is bounded and continuous; the other terms have compact support.
  have hU0 : Integrable (fun x ↦ v x * (v x - 2 * a)) (gibbsMeasure Φ) :=
    (by fun_prop : Continuous fun x ↦ v x * (v x - 2 * a)).integrable_of_hasCompactSupport
      hvc.mul_right
  have hU : Integrable (fun x ↦ (v x - a) ^ 2) (gibbsMeasure Φ) :=
    (hU0.add (integrable_const (a ^ 2))).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.add_apply]; ring)
  have hUT : Integrable (fun x ↦ (v x - a) * gibbsGenerator Φ v x) (gibbsMeasure Φ) :=
    ((hv0.sub continuous_const).mul hT).integrable_of_hasCompactSupport hTc.mul_left
  have hTT : Integrable (fun x ↦ gibbsGenerator Φ v x ^ 2) (gibbsMeasure Φ) :=
    (hT.mul hT).integrable_of_hasCompactSupport hTc.mul_left |>.congr
      (ae_of_all _ fun x ↦ by simp only [Pi.mul_apply]; ring)
  calc ∫ x, (v x - a - β⁻¹ * gibbsGenerator Φ v x) ^ 2 ∂gibbsMeasure Φ
      = ∫ x, ((v x - a) ^ 2 + (-2 * β⁻¹) * ((v x - a) * gibbsGenerator Φ v x) +
          β⁻¹ ^ 2 * gibbsGenerator Φ v x ^ 2) ∂gibbsMeasure Φ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    _ = _ := by
        rw [integral_add
          (f := fun x ↦ (v x - a) ^ 2 + -2 * β⁻¹ * ((v x - a) * gibbsGenerator Φ v x))
          (hU.add (hUT.const_mul _)) (hTT.const_mul _), integral_add hU
          (hUT.const_mul _), integral_const_mul, integral_const_mul, hD]
        ring

/-- The Bochner identity bounds the Hessian energy of `v` by `∫ (T v)²`, up to a weighted gradient
term: `∫ ‖D(∇v)‖_HS² ≤ ∫ (T v)² + (c + 8 c²) ∫ ‖∇v‖² + (1 / 32) ∫ ‖∇Φ‖² ‖∇v‖²`, for
`‖D²Φ‖ ≤ c (1 + ‖∇Φ‖)`. -/
private theorem integral_sq_hilbertSchmidtNorm_le {Φ v : E → ℝ} {c : ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hc : ∀ x, ‖iteratedFDeriv ℝ 2 Φ x‖ ≤ c * (1 + ‖∇ Φ x‖)) (hv : ContDiff ℝ 3 v)
    (hvc : HasCompactSupport v) :
    ∫ x, (hessianOperator v x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure Φ ≤
      ∫ x, gibbsGenerator Φ v x ^ 2 ∂gibbsMeasure Φ +
        (c + 8 * c ^ 2) * ∫ x, ‖∇ v x‖ ^ 2 ∂gibbsMeasure Φ +
          1 / 32 * ∫ x, ‖∇ Φ x‖ ^ 2 * ‖∇ v x‖ ^ 2 ∂gibbsMeasure Φ := by
  have := (hΦ.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  have := hΦ.continuous_gradient two_ne_zero
  have := hv.continuous_gradient (by norm_num)
  have hsupp : HasCompactSupport (∇ v) := hvc.gradient
  have hH : Integrable (fun x ↦ ⟪hessianOperator Φ x (∇ v x), ∇ v x⟫) (gibbsMeasure Φ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hsupp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hG : Integrable (fun x ↦ ‖∇ v x‖ ^ 2) (gibbsMeasure Φ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hsupp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hW : Integrable (fun x ↦ ‖∇ Φ x‖ ^ 2 * ‖∇ v x‖ ^ 2) (gibbsMeasure Φ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hsupp.mono fun x hx h0 ↦ hx (by simp [h0]))
  -- Pointwise, `-⟪D(∇Φ) ∇v, ∇v⟫ ≤ c (1 + ‖∇Φ‖) ‖∇v‖² ≤ (c + 8 c²) ‖∇v‖² + ‖∇Φ‖² ‖∇v‖² / 32`.
  have hpt (x : E) : -⟪hessianOperator Φ x (∇ v x), ∇ v x⟫ ≤
      (c + 8 * c ^ 2) * ‖∇ v x‖ ^ 2 + 1 / 32 * (‖∇ Φ x‖ ^ 2 * ‖∇ v x‖ ^ 2) := by
    have hnorm : ‖hessianOperator Φ x‖ = ‖iteratedFDeriv ℝ 2 Φ x‖ := by
      rw [← fderiv_gradient, norm_fderiv_gradient]
    have h1 : -⟪hessianOperator Φ x (∇ v x), ∇ v x⟫ ≤ ‖hessianOperator Φ x‖ * ‖∇ v x‖ ^ 2 := by
      calc -⟪hessianOperator Φ x (∇ v x), ∇ v x⟫ ≤ ‖hessianOperator Φ x (∇ v x)‖ * ‖∇ v x‖ :=
            (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖hessianOperator Φ x‖ * ‖∇ v x‖ * ‖∇ v x‖ := by
            gcongr
            exact (hessianOperator Φ x).le_opNorm _
        _ = ‖hessianOperator Φ x‖ * ‖∇ v x‖ ^ 2 := by ring
    have h2 := mul_le_mul_of_nonneg_right (hnorm ▸ hc x) (sq_nonneg ‖∇ v x‖)
    nlinarith [mul_nonneg (sq_nonneg (‖∇ Φ x‖ - 16 * c)) (sq_nonneg ‖∇ v x‖)]
  have h := integral_mono (f := fun x ↦ -⟪hessianOperator Φ x (∇ v x), ∇ v x⟫)
    (g := fun x ↦ (c + 8 * c ^ 2) * ‖∇ v x‖ ^ 2 + 1 / 32 * (‖∇ Φ x‖ ^ 2 * ‖∇ v x‖ ^ 2)) hH.neg
    ((hG.const_mul _).add (hW.const_mul _)) hpt
  rw [integral_neg, integral_add (hG.const_mul _) (hW.const_mul _), integral_const_mul,
    integral_const_mul] at h
  rw [integral_gibbsGenerator_sq hΦ hv hvc]
  linarith

/-- Villani's weighted bound applied to the partial derivatives of `v` and summed:
`∫ ‖∇Φ‖² ‖∇v‖² ≤ 2 (c + c²) ∫ ‖∇v‖² + 8 ∫ ‖D(∇v)‖_HS²`, for `ΔΦ ≤ c (1 + ‖∇Φ‖)`. -/
private theorem integral_norm_gradient_sq_mul_norm_gradient_sq_le {Φ v : E → ℝ} {c : ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (hΔ : ∀ x, Δ Φ x ≤ c * (1 + ‖∇ Φ x‖)) (hv : ContDiff ℝ 3 v)
    (hvc : HasCompactSupport v) :
    ∫ x, ‖∇ Φ x‖ ^ 2 * ‖∇ v x‖ ^ 2 ∂gibbsMeasure Φ ≤
      2 * (c + c ^ 2) * ∫ x, ‖∇ v x‖ ^ 2 ∂gibbsMeasure Φ +
        8 * ∫ x, (hessianOperator v x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure Φ := by
  let b := stdOrthonormalBasis ℝ E
  have hdu (i) : ContDiff ℝ 2 fun y ↦ fderiv ℝ v y (b i) :=
    (hv.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hduc (i) : HasCompactSupport fun y ↦ fderiv ℝ v y (b i) := hvc.fderiv_apply ℝ (b i)
  have := hΦ.continuous_gradient two_ne_zero
  have := hv.continuous_fderiv (by norm_num)
  have hdgc (i) := (hdu i).continuous_gradient two_ne_zero
  -- `‖∇v‖² = ∑ᵢ (∂ᵢ v)²` and `‖D(∇v)‖_HS² = ∑ᵢ ‖∇(∂ᵢ v)‖²`.
  have hsq (x : E) : ‖∇ v x‖ ^ 2 = ∑ i, fderiv ℝ v x (b i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_fderiv_mul_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, inner_gradient_left, sq]
  have hHS (x : E) : (hessianOperator v x).hilbertSchmidtNorm ^ 2 =
      ∑ i, ‖∇ (fun y ↦ fderiv ℝ v y (b i)) x‖ ^ 2 :=
    (hv.of_le (by norm_num)).contDiffAt.sq_hilbertSchmidtNorm_hessianOperator_eq_sum b
  have hi1 (i) : Integrable (fun x ↦ ‖∇ Φ x‖ ^ 2 * fderiv ℝ v x (b i) ^ 2) (gibbsMeasure Φ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hduc i).mono fun x hx h0 ↦ hx (by simp [h0]))
  have hi2 (i) : Integrable (fun x ↦ fderiv ℝ v x (b i) ^ 2) (gibbsMeasure Φ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hduc i).mono fun x hx h0 ↦ hx (by simp [h0]))
  have hi3 (i) : Integrable (fun x ↦ ‖∇ (fun y ↦ fderiv ℝ v y (b i)) x‖ ^ 2) (gibbsMeasure Φ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hduc i).gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  have h (i) := integral_norm_gradient_sq_mul_sq_le hΦ hΔ ((hdu i).of_le one_le_two) (hduc i)
  simp only [hsq, hHS, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ (hi1 i), integral_finsetSum _ fun i _ ↦ (hi2 i),
    integral_finsetSum _ fun i _ ↦ (hi3 i), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ h i

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- The `L²(μ_Φ)` energy of the second derivative of a compactly supported `v` of class `C²` is at
most its Hessian energy with the Hilbert–Schmidt norm. -/
private theorem integral_sq_norm_iteratedFDeriv_two_le {Φ v : E → ℝ} (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) :
    ∫ x, ‖iteratedFDeriv ℝ 2 v x‖ ^ 2 ∂gibbsMeasure Φ ≤
      ∫ x, (hessianOperator v x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure Φ := by
  have := (hv.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  have := hv.continuous_iteratedFDeriv (m := 2) (by norm_num)
  have hsH : HasCompactSupport (hessianOperator v) := by
    simpa only [← funext (fderiv_gradient v)] using hvc.gradient.fderiv (𝕜 := ℝ)
  refine integral_mono
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hvc.iteratedFDeriv (𝕜 := ℝ) 2).mono fun x hx h0 ↦ hx (by simp [h0])))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hsH.mono fun x hx h0 ↦ hx (by simp [h0])))
    fun x ↦ ?_
  gcongr
  exact norm_iteratedFDeriv_two_le_hilbertSchmidtNorm_hessianOperator v x

/-- **The weighted elliptic estimate for the generator of a Gibbs law.** Let `Φ` be of class `C²`
with `‖D²Φ(x)‖ ≤ c (1 + ‖∇Φ(x)‖)` for all `x`, and let `β > 0`. For every compactly supported `v` of
class `C³` and every constant `a`,

`∫ ‖D²v‖² dμ_Φ + ∫ ‖∇Φ‖² ‖∇v‖² dμ_Φ ≤ C ∫ (v - a - β⁻¹ (Δ v - ⟪∇Φ, ∇v⟫))² dμ_Φ`

with `C = 12 β² + (6 (c + 8 c²) + 2 (d c + (d c)²)) β`, where `d` is the dimension of the space.
With `L²(μ_Φ)` norms this gives `‖D²v‖ + ‖ ‖∇Φ‖ ‖∇v‖ ‖ ≤ √(2 C) ‖v - a - β⁻¹ T v‖`. -/
theorem gibbs_elliptic_estimate {Φ : E → ℝ} {c : ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hc : ∀ x, ‖iteratedFDeriv ℝ 2 Φ x‖ ≤ c * (1 + ‖∇ Φ x‖)) {β : ℝ} (hβ : 0 < β) {v : E → ℝ}
    (hv : ContDiff ℝ 3 v) (hvc : HasCompactSupport v) (a : ℝ) :
    ∫ x, ‖iteratedFDeriv ℝ 2 v x‖ ^ 2 ∂gibbsMeasure Φ +
        ∫ x, ‖∇ Φ x‖ ^ 2 * ‖∇ v x‖ ^ 2 ∂gibbsMeasure Φ ≤
      (12 * β ^ 2 + (6 * (c + 8 * c ^ 2) +
          2 * (Module.finrank ℝ E * c + (Module.finrank ℝ E * c) ^ 2)) * β) *
        ∫ x, (v x - a - β⁻¹ * gibbsGenerator Φ v x) ^ 2 ∂gibbsMeasure Φ := by
  have hc0 : 0 ≤ c := by
    have := (norm_nonneg _).trans (hc 0)
    nlinarith [norm_nonneg (∇ Φ 0)]
  -- The Laplacian of `Φ` is at most `d c (1 + ‖∇Φ‖)`, for `d` the dimension.
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have : 0 ≤ d := Nat.cast_nonneg _
  have hΔ (x : E) : Δ Φ x ≤ d * c * (1 + ‖∇ Φ x‖) :=
    calc Δ Φ x ≤ ‖Δ Φ x‖ := Real.le_norm_self _
      _ ≤ d * ‖iteratedFDeriv ℝ 2 Φ x‖ := norm_laplacian_le_norm_iteratedFDeriv_two Φ x
      _ ≤ d * (c * (1 + ‖∇ Φ x‖)) := by gcongr; exact hc x
      _ = d * c * (1 + ‖∇ Φ x‖) := by ring
  -- The energy identity, the Bochner identity, the weighted bound, and `‖D²v‖ ≤ ‖D(∇v)‖_HS`.
  have hE := integral_sq_sub_inv_mul_gibbsGenerator (hΦ.of_le one_le_two) (hv.of_le (by norm_num))
    hvc a β
  have hH := integral_sq_hilbertSchmidtNorm_le hΦ hc hv hvc
  have hW := integral_norm_gradient_sq_mul_norm_gradient_sq_le hΦ hΔ hv hvc
  have hD := integral_sq_norm_iteratedFDeriv_two_le (Φ := Φ) (hv.of_le (by norm_num)) hvc
  have hU : 0 ≤ ∫ x, (v x - a) ^ 2 ∂gibbsMeasure Φ := integral_nonneg fun x ↦ sq_nonneg _
  have hG0 : 0 ≤ ∫ x, ‖∇ v x‖ ^ 2 ∂gibbsMeasure Φ := integral_nonneg fun x ↦ sq_nonneg _
  have hQ0 : 0 ≤ ∫ x, gibbsGenerator Φ v x ^ 2 ∂gibbsMeasure Φ :=
    integral_nonneg fun x ↦ sq_nonneg _
  set R := ∫ x, (v x - a - β⁻¹ * gibbsGenerator Φ v x) ^ 2 ∂gibbsMeasure Φ
  set G := ∫ x, ‖∇ v x‖ ^ 2 ∂gibbsMeasure Φ
  set Q := ∫ x, gibbsGenerator Φ v x ^ 2 ∂gibbsMeasure Φ
  -- The energy identity bounds `∫ ‖∇v‖²` and `∫ (T v)²` by `R`.
  have hβi : 0 < β⁻¹ := inv_pos.2 hβ
  have hGR : G ≤ β / 2 * R := by
    have : 2 * β⁻¹ * G ≤ R := by nlinarith [mul_nonneg (sq_nonneg β⁻¹) hQ0]
    calc G = β / 2 * (2 * β⁻¹ * G) := by field_simp
      _ ≤ β / 2 * R := by gcongr
  have hQR : Q ≤ β ^ 2 * R := by
    have : β⁻¹ ^ 2 * Q ≤ R := by nlinarith [mul_nonneg hβi.le hG0]
    calc Q = β ^ 2 * (β⁻¹ ^ 2 * Q) := by field_simp
      _ ≤ β ^ 2 * R := by gcongr
  -- Absorb the weighted term into the Hessian energy, then bound everything by `R`.
  have hKG := mul_le_mul_of_nonneg_left hGR (by positivity : 0 ≤ c + 8 * c ^ 2)
  have hkG := mul_le_mul_of_nonneg_left hGR (by positivity : 0 ≤ d * c + (d * c) ^ 2)
  have hkR : 0 ≤ (d * c + (d * c) ^ 2) * β * R := by
    have : 0 ≤ R := integral_nonneg fun x ↦ sq_nonneg _
    positivity
  linarith

end TauCeti

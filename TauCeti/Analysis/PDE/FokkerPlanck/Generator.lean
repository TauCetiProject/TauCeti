/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Probability.Distributions.Gibbs.Potential
import TauCeti.Analysis.Calculus.FDeriv.Hessian.HilbertSchmidt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# The generator of the Fokker–Planck dynamics of a Gibbs law

For a potential `Φ` on a finite-dimensional real inner product space `E`, the operator

`T v = Δ v - ⟪∇Φ, ∇v⟫`

is the generator of the diffusion `dX = -∇Φ(X) dt + √2 dB` (the overdamped Langevin dynamics, whose
law solves the Fokker–Planck equation), and it leaves the Gibbs law `μ_Φ = e^{-Φ} dx / Z` invariant.
This file proves the integration-by-parts identities in `L²(μ_Φ)` on which the elliptic theory of
`T` rests.

* The **Dirichlet form**: `∫ w T v dμ_Φ = -∫ ⟪∇w, ∇v⟫ dμ_Φ` for `v` of class `C²` with compact
  support and `w` of class `C¹` near the support of `v`. Since `div (e^{-Φ} ∇v) = e^{-Φ} T v`, this
  is integration by parts against the density of `μ_Φ`. So `T` is symmetric and non-positive on
  compactly supported functions of class `C²`.
* The **Bochner identity**: for `u` of class `C³` with compact support and `Φ` of class `C²`,
  `∫ (T u)² dμ_Φ = ∫ ‖D(∇u)‖_HS² dμ_Φ + ∫ ⟪D(∇Φ) ∇u, ∇u⟫ dμ_Φ`, with the pointwise Hilbert–Schmidt
  norm of the Hessian operator `D(∇u)`. It controls all second derivatives of `u` by `T u`, up to a
  term in the Hessian of the potential. It is the integrated form of the identity
  `Γ₂(u) = ‖D(∇u)‖_HS² + ⟪D(∇Φ) ∇u, ∇u⟫` of the Bakry–Émery calculus.
* The weight `‖∇Φ‖²`: `∫ ‖∇Φ‖² w² dμ_Φ = ∫ (w² ΔΦ + 2 w ⟪∇Φ, ∇w⟫) dμ_Φ` for `w` of class `C¹` with
  compact support, from `‖∇Φ‖² e^{-Φ} = -⟪∇Φ, ∇e^{-Φ}⟫`.

The identities hold whether or not `e^{-Φ}` is integrable: otherwise `μ_Φ` is the zero measure.

## Main definitions

* `TauCeti.gibbsGenerator Φ v`: the function `Δ v - ⟪∇Φ, ∇v⟫`.

## Main results

* `TauCeti.gibbsGenerator_add`, `TauCeti.gibbsGenerator_sub`, `TauCeti.gibbsGenerator_neg`,
  `TauCeti.gibbsGenerator_const_smul`: linearity.
* `TauCeti.gibbsGenerator_const`, `TauCeti.gibbsGenerator_add_const`,
  `TauCeti.gibbsGenerator_sub_const`: constants are invisible.
* `ContDiff.gibbsGenerator`, `HasCompactSupport.gibbsGenerator`: regularity and support.
* `TauCeti.integral_mul_gibbsGenerator`: the Dirichlet form of `T` in `L²(μ_Φ)`.
* `TauCeti.integral_gibbsGenerator_sq`: the Bochner identity.
* `TauCeti.integral_norm_gradient_sq_mul_sq_eq`: integration by parts of the weight `‖∇Φ‖²`.

## References

* D. Bakry, I. Gentil and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer (2014), for the operators `Γ` and
  `Γ₂` of a diffusion.
* J. Dolbeault, C. Mouhot and C. Schmeiser, *Hypocoercivity for linear kinetic equations conserving
  mass*, Trans. Amer. Math. Soc. 367 (2015), 3807–3828, proof of Proposition 5.
* C. Villani, *Hypocoercivity*, Mem. Amer. Math. Soc. 202 (2009), no. 950, proof of Lemma A.18,
  for the weight `‖∇Φ‖²`.
-/

public section

open MeasureTheory InnerProductSpace Laplacian
open scoped Gradient RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The generator `T v = Δ v - ⟪∇Φ, ∇v⟫` of the diffusion with drift `-∇Φ` whose invariant law is
the Gibbs law `μ_Φ = e^{-Φ} dx / Z` (`TauCeti.gibbsMeasure`). -/
noncomputable def gibbsGenerator (Φ v : E → ℝ) (x : E) : ℝ :=
  Δ v x - ⟪∇ Φ x, ∇ v x⟫

/-- The defining formula of the generator of a Gibbs law. -/
theorem gibbsGenerator_def (Φ v : E → ℝ) (x : E) :
    gibbsGenerator Φ v x = Δ v x - ⟪∇ Φ x, ∇ v x⟫ := (rfl)

/-- The generator of a Gibbs law does not see constants added to the function. -/
@[simp]
theorem gibbsGenerator_add_const (Φ v : E → ℝ) (a : ℝ) :
    gibbsGenerator Φ (fun y ↦ v y + a) = gibbsGenerator Φ v := by
  ext x
  have hD : fderiv ℝ (fun y ↦ v y + a) = fderiv ℝ v := funext fun y ↦ fderiv_add_const a
  have hΔ : Δ (fun y ↦ v y + a) = Δ v := by
    ext y
    simp only [laplacian_eq_traceL, hD]
  simp only [gibbsGenerator_def, hΔ, gradient_add_const]

/-- The generator of a Gibbs law does not see constants subtracted from the function. -/
@[simp]
theorem gibbsGenerator_sub_const (Φ v : E → ℝ) (a : ℝ) :
    gibbsGenerator Φ (fun y ↦ v y - a) = gibbsGenerator Φ v := by
  simpa only [sub_eq_add_neg] using gibbsGenerator_add_const Φ v (-a)

/-- The generator of a Gibbs law vanishes on constants. -/
@[simp]
theorem gibbsGenerator_const (Φ : E → ℝ) (a : ℝ) : gibbsGenerator Φ (fun _ ↦ a) = 0 := by
  ext x
  simp only [gibbsGenerator_def, laplacian_const, (hasGradientAt_const x a).gradient,
    inner_zero_right, Pi.zero_apply, sub_zero]

/-- The generator of a Gibbs law commutes with negation. -/
@[simp]
theorem gibbsGenerator_neg (Φ v : E → ℝ) : gibbsGenerator Φ (-v) = -gibbsGenerator Φ v := by
  ext x
  simp only [gibbsGenerator_def, laplacian_neg, gradient_neg, inner_neg_right, Pi.neg_apply]
  ring

/-- The generator of a Gibbs law is additive at `x` on functions of class `C²` at `x`. -/
theorem gibbsGenerator_add {Φ v w : E → ℝ} {x : E} (hv : ContDiffAt ℝ 2 v x)
    (hw : ContDiffAt ℝ 2 w x) :
    gibbsGenerator Φ (v + w) x = gibbsGenerator Φ v x + gibbsGenerator Φ w x := by
  rw [gibbsGenerator_def, gibbsGenerator_def, gibbsGenerator_def, hv.laplacian_add hw,
    gradient_add (hv.differentiableAt two_ne_zero) (hw.differentiableAt two_ne_zero),
    inner_add_right]
  ring

/-- The generator of a Gibbs law is subtractive at `x` on functions of class `C²` at `x`. -/
theorem gibbsGenerator_sub {Φ v w : E → ℝ} {x : E} (hv : ContDiffAt ℝ 2 v x)
    (hw : ContDiffAt ℝ 2 w x) :
    gibbsGenerator Φ (v - w) x = gibbsGenerator Φ v x - gibbsGenerator Φ w x := by
  rw [gibbsGenerator_def, gibbsGenerator_def, gibbsGenerator_def, hv.laplacian_sub hw,
    gradient_sub (hv.differentiableAt two_ne_zero) (hw.differentiableAt two_ne_zero),
    inner_sub_right]
  ring

/-- The generator of a Gibbs law commutes with multiplication by a constant. -/
@[simp]
theorem gibbsGenerator_const_smul (Φ v : E → ℝ) (a : ℝ) :
    gibbsGenerator Φ (a • v) = a • gibbsGenerator Φ v := by
  ext x
  simp only [gibbsGenerator_def, laplacian_eq_traceL, fderiv_const_smul_field,
    map_smul, gradient_const_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul,
    RCLike.conj_to_real]
  ring

/-- `T v` is of class `Cᵐ` for `Φ` of class `C^(m+1)` and `v` of class `C^(m+2)`. -/
theorem _root_.ContDiff.gibbsGenerator {k m n : WithTop ℕ∞} {Φ v : E → ℝ} (hΦ : ContDiff ℝ k Φ)
    (hv : ContDiff ℝ n v) (hk : m + 1 ≤ k) (hn : m + 2 ≤ n) :
    ContDiff ℝ m (gibbsGenerator Φ v) :=
  (hv.laplacian hn).sub ((hΦ.gradient_right hk).inner ℝ
    (hv.gradient_right ((add_le_add (le_refl m) (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).trans hn)))

/-- If `v` has compact support, so has `T v`. -/
theorem _root_.HasCompactSupport.gibbsGenerator (Φ : E → ℝ) {v : E → ℝ} (hv : HasCompactSupport v) :
    HasCompactSupport (gibbsGenerator Φ v) := by
  refine hv.mono' fun x hx ↦ by_contra fun h ↦ hx ?_
  have h0 : v =ᶠ[nhds x] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 h
  simp [gibbsGenerator_def, (laplacian_congr_nhds h0).eq_of_nhds, gradient_of_notMem_tsupport h]

/-- The pointwise derivative of `T u` along a direction `e`:
`D (T u) x e = T (∂ₑ u) x - ⟪D(∇Φ)(x) e, ∇u(x)⟫`, for `u` of class `C³` and `Φ` of class `C²`. -/
private theorem fderiv_gibbsGenerator_apply {Φ u : E → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hu : ContDiff ℝ 3 u) (x e : E) :
    fderiv ℝ (gibbsGenerator Φ u) x e =
      gibbsGenerator Φ (fun y ↦ fderiv ℝ u y e) x - ⟪hessianOperator Φ x e, ∇ u x⟫ := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hΔ : DifferentiableAt ℝ (Δ u) x :=
    (hu.laplacian (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hgΦ : DifferentiableAt ℝ (∇ Φ) x :=
    (hΦ.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hgu : DifferentiableAt ℝ (∇ u) x :=
    (hu2.gradient_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have hT : gibbsGenerator Φ u = fun y ↦ Δ u y - ⟪∇ Φ y, ∇ u y⟫ := (rfl)
  have hΔe : fderiv ℝ (Δ u) x e = Δ (fun y ↦ fderiv ℝ u y e) x := by
    rw [← hu.contDiffAt.laplacian_fderiv]
    exact ((hu.fderiv_right (m := 2) (by norm_num)).contDiffAt.laplacian_CLM_comp_left
      (l := ContinuousLinearMap.apply ℝ ℝ e)).symm
  rw [hT, fderiv_fun_sub hΔ (hgΦ.inner ℝ hgu), sub_apply, fderiv_inner_apply ℝ hgΦ hgu, hΔe,
    hu2.contDiffAt.fderiv_gradient_apply, fderiv_gradient Φ, gibbsGenerator_def]
  ring

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **The Dirichlet form of the generator of a Gibbs law.** Let `Φ` be of class `C¹`, `v` of class
`C²` with compact support, and `w` of class `C¹` near the support of `v`. Then
`∫ w (Δ v - ⟪∇Φ, ∇v⟫) dμ_Φ = -∫ ⟪∇w, ∇v⟫ dμ_Φ`. In particular the generator is symmetric and
non-positive on compactly supported functions of class `C²`. -/
theorem integral_mul_gibbsGenerator {Φ v w : E → ℝ} (hΦ : ContDiff ℝ 1 Φ) (hv : ContDiff ℝ 2 v)
    (hvc : HasCompactSupport v) (hw : ∀ x ∈ tsupport v, ContDiffAt ℝ 1 w x) :
    ∫ x, w x * gibbsGenerator Φ v x ∂gibbsMeasure Φ = -∫ x, ⟪∇ w x, ∇ v x⟫ ∂gibbsMeasure Φ := by
  set ρ : E → ℝ := fun y ↦ Real.exp (-Φ y) / ∫ z, Real.exp (-Φ z)
  have hρd : ContDiff ℝ 1 ρ := (hΦ.neg.exp).div_const _
  have h := integral_mul_inner_gradient_eq_neg_integral_mul (μ := volume) (p := ρ) (h := w)
    (fun x _ ↦ hρd.contDiffAt) hw hv hvc
  -- The gradient of the density is `-ρ ∇Φ`, so the integrand on the right is `ρ w T v`.
  have hgrad (x : E) : ⟪∇ ρ x, ∇ v x⟫ = -(ρ x * ⟪∇ Φ x, ∇ v x⟫) := by
    rw [inner_gradient_left,
      (hasFDerivAt_gibbsDensity (hΦ.differentiable one_ne_zero x)).fderiv, smul_apply,
      ← inner_gradient_left, smul_eq_mul, neg_mul]
  simp only [integral_gibbsMeasure, smul_eq_mul]
  rw [h, neg_neg]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [hgrad, gibbsGenerator_def]
  ring

/-- **Integration by parts of `‖∇Φ‖²` against a Gibbs law.** Let `Φ` be of class `C²` and `w` of
class `C¹` with compact support. Then
`∫ ‖∇Φ‖² w² dμ_Φ = ∫ (w² ΔΦ + 2 w ⟪∇Φ, ∇w⟫) dμ_Φ`.
It comes from `‖∇Φ‖² e^{-Φ} = -⟪∇Φ, ∇e^{-Φ}⟫`. -/
theorem integral_norm_gradient_sq_mul_sq_eq {Φ w : E → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    ∫ x, ‖∇ Φ x‖ ^ 2 * w x ^ 2 ∂gibbsMeasure Φ =
      ∫ x, (w x ^ 2 * Δ Φ x + 2 * w x * ⟪∇ Φ x, ∇ w x⟫) ∂gibbsMeasure Φ := by
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  simp only [integral_gibbsMeasure, smul_eq_mul]
  set ρ : E → ℝ := fun y ↦ Real.exp (-Φ y) / ∫ z, Real.exp (-Φ z)
  have hρd : ContDiff ℝ 1 ρ := (hΦ1.neg.exp).div_const _
  set q : E → ℝ := fun y ↦ ρ y * w y ^ 2 with hq
  have hqd : ContDiff ℝ 1 q := hρd.mul (hw.pow 2)
  have hqc : HasCompactSupport q := hwc.mono fun x hx h0 ↦ hx (by simp [hq, h0])
  have h := integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume) (u := Φ) (v := q)
    (fun x _ ↦ hΦ.contDiffAt) hqd hqc
  -- Pointwise, `⟪∇Φ, ∇q⟫ = ρ (2 w ⟪∇Φ, ∇w⟫ - ‖∇Φ‖² w²)`.
  have hpt (x : E) : ⟪∇ Φ x, ∇ q x⟫ =
      ρ x * (2 * w x * ⟪∇ Φ x, ∇ w x⟫) - ρ x * (‖∇ Φ x‖ ^ 2 * w x ^ 2) := by
    have hd : HasFDerivAt q _ x := (hasFDerivAt_gibbsDensity (hΦ1.differentiable one_ne_zero x)).mul
      (((hw.differentiable one_ne_zero) x).hasFDerivAt.pow 2)
    rw [real_inner_comm, inner_gradient_left, hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, ← inner_gradient_left,
      real_inner_self_eq_norm_sq, real_inner_comm (∇ Φ x)]
    ring
  -- All the integrands are continuous with compact support.
  have hcont := hΦ.continuous_laplacian
  have := hΦ1.continuous_gradient one_ne_zero
  have := hw.continuous_gradient one_ne_zero
  have := hρd.continuous
  have := hw.continuous
  have hint (g : E → ℝ) (hg : Continuous g) : Integrable (fun x ↦ w x * g x) volume :=
    (hw.continuous.mul hg).integrable_of_hasCompactSupport hwc.mul_right
  have hB : Integrable (fun x ↦ ρ x * (w x ^ 2 * Δ Φ x + 2 * w x * ⟪∇ Φ x, ∇ w x⟫)) volume :=
    (hint (fun x ↦ ρ x * (w x * Δ Φ x + 2 * ⟪∇ Φ x, ∇ w x⟫)) (by fun_prop)).congr
      (ae_of_all _ fun x ↦ by ring)
  have hC : Integrable (fun x ↦ q x * Δ Φ x) volume :=
    (hint (fun x ↦ ρ x * w x * Δ Φ x) (by fun_prop)).congr (ae_of_all _ fun x ↦ by ring)
  have hD : Integrable (fun x ↦ ⟪∇ Φ x, ∇ q x⟫) volume := by
    have := hqd.continuous_gradient one_ne_zero
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hqc.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  calc ∫ x, ρ x * (‖∇ Φ x‖ ^ 2 * w x ^ 2)
      = ∫ x, (ρ x * (w x ^ 2 * Δ Φ x + 2 * w x * ⟪∇ Φ x, ∇ w x⟫) -
          (⟪∇ Φ x, ∇ q x⟫ + q x * Δ Φ x)) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [hpt]
        simp only [hq]
        ring
    _ = ∫ x, ρ x * (w x ^ 2 * Δ Φ x + 2 * w x * ⟪∇ Φ x, ∇ w x⟫) := by
        rw [integral_sub (g := fun x ↦ ⟪∇ Φ x, ∇ q x⟫ + q x * Δ Φ x) hB (hD.add hC),
          integral_add hD hC, h]
        ring

/-- **The Bochner identity for the generator of a Gibbs law.** Let `Φ` be of class `C²` and `u` of
class `C³` with compact support. Then, with `T u = Δ u - ⟪∇Φ, ∇u⟫`,

`∫ (T u)² dμ_Φ = ∫ ‖D(∇u)‖_HS² dμ_Φ + ∫ ⟪D(∇Φ) ∇u, ∇u⟫ dμ_Φ`,

where `‖D(∇u)(x)‖_HS` is the Hilbert–Schmidt norm of the Hessian operator of `u` at `x`
(`TauCeti.hessianOperator`). -/
theorem integral_gibbsGenerator_sq {Φ u : E → ℝ} (hΦ : ContDiff ℝ 2 Φ) (hu : ContDiff ℝ 3 u)
    (huc : HasCompactSupport u) :
    ∫ x, gibbsGenerator Φ u x ^ 2 ∂gibbsMeasure Φ =
      ∫ x, (hessianOperator u x).hilbertSchmidtNorm ^ 2 ∂gibbsMeasure Φ +
        ∫ x, ⟪hessianOperator Φ x (∇ u x), ∇ u x⟫ ∂gibbsMeasure Φ := by
  let b := stdOrthonormalBasis ℝ E
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  -- The partial derivatives `∂ᵢ u` are of class `C²` with compact support.
  have hdu (i) : ContDiff ℝ 2 fun y ↦ fderiv ℝ u y (b i) :=
    (hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hduc (i) : HasCompactSupport fun y ↦ fderiv ℝ u y (b i) := huc.fderiv_apply ℝ (b i)
  -- Pointwise, `⟪∇(T u), ∇u⟫ = ∑ᵢ ∂ᵢu T(∂ᵢu) - ⟪D(∇Φ) ∇u, ∇u⟫`.
  have hpt (x : E) : ⟪∇ (gibbsGenerator Φ u) x, ∇ u x⟫ =
      ∑ i, fderiv ℝ u x (b i) * gibbsGenerator Φ (fun y ↦ fderiv ℝ u y (b i)) x -
        ⟪hessianOperator Φ x (∇ u x), ∇ u x⟫ := by
    have hcoord (i) : ⟪b i, ∇ u x⟫ = fderiv ℝ u x (b i) := by simp [inner_gradient_right]
    have hrepr : ∇ u x = ∑ i, fderiv ℝ u x (b i) • b i := by
      simpa only [hcoord] using (b.sum_repr' (∇ u x)).symm
    rw [← b.sum_fderiv_mul_inner]
    conv_rhs => rw [hrepr]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_gibbsGenerator_apply hΦ hu, hcoord, ← hrepr]
    ring
  -- Integrability of the terms: all are continuous with compact support.
  have hint (i) : Integrable (fun x ↦
      fderiv ℝ u x (b i) * gibbsGenerator Φ (fun y ↦ fderiv ℝ u y (b i)) x) (gibbsMeasure Φ) :=
    ((hdu i).continuous.mul (hΦ1.gibbsGenerator (hdu i) (m := 0) (by norm_num)
      (by norm_num)).continuous).integrable_of_hasCompactSupport (hduc i).mul_right
  have hintH : Integrable (fun x ↦ ⟪hessianOperator Φ x (∇ u x), ∇ u x⟫) (gibbsMeasure Φ) := by
    have := (hΦ.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
    have := hu2.continuous_gradient two_ne_zero
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (huc.gradient.mono fun x hx h0 ↦ hx (by simp [h0]))
  -- The Dirichlet form applied to `(u, T u)` and to each `(∂ᵢ u, ∂ᵢ u)`.
  have hD := integral_mul_gibbsGenerator hΦ1 hu2 huc (w := gibbsGenerator Φ u)
    fun x _ ↦ (hΦ.gibbsGenerator hu (m := 1) (by norm_num) (by norm_num)).contDiffAt
  have hDi (i) := integral_mul_gibbsGenerator hΦ1 (hdu i) (hduc i)
    (w := fun y ↦ fderiv ℝ u y (b i)) fun x _ ↦ ((hdu i).of_le one_le_two).contDiffAt
  have hHS (x : E) : (hessianOperator u x).hilbertSchmidtNorm ^ 2 =
      ∑ i, ⟪∇ (fun y ↦ fderiv ℝ u y (b i)) x, ∇ (fun y ↦ fderiv ℝ u y (b i)) x⟫ := by
    simp only [hu2.contDiffAt.sq_hilbertSchmidtNorm_hessianOperator_eq_sum b,
      real_inner_self_eq_norm_sq]
  simp only [sq, hD, hpt]
  rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hint i) hintH,
    integral_finsetSum _ fun i _ ↦ hint i, neg_sub]
  simp only [hDi, Finset.sum_neg_distrib, sub_neg_eq_add, ← sq, hHS]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · ring
  · have := (hdu i).continuous_gradient two_ne_zero
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hduc i).gradient.mono fun x hx h0 ↦ hx (by simp [h0]))

end TauCeti

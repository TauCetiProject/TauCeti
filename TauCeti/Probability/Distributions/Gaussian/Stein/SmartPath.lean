/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Calculus.MeanValue.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear
import TauCeti.MeasureTheory.Function.Lp.EuclideanComp
import TauCeti.MeasureTheory.Integral.Bochner.Fatou
import TauCeti.MeasureTheory.Integral.SqrtInterpolation
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# The smart path bound for a vector with a Stein kernel

Let `X` be a random vector in `ℝᵈ`. A matrix `τ` of random variables is a Stein kernel of
`X` if

`E[Xᵢ φ(X)] = ∑ⱼ E[τᵢⱼ ∂ⱼφ(X)]`

for every `i` and every `C¹` function `φ` with bounded derivative; the case `φ = 1` says that `X` is
centred. The identity implies that `X` is square-integrable, even if `τ` is not assumed to be
integrable. The centred Gaussian law `N(0, C)` has the constant kernel `C`. This file proves that
`X` is close to `N(0, C)` when `τ` is close to `C` in `L¹`: for a `C²` function `h`
whose second partial derivatives are bounded by `K`,

`|E h(X) - ∫ h dN(0, C)| ≤ (K / 2) ∑ᵢⱼ E|Cᵢⱼ - τᵢⱼ|`.

Here `C` may be singular.

## Main results

* `TauCeti.Probability.memLp_two_of_steinKernel`: a random vector on a finite measure space
  that satisfies the kernel identity is square-integrable; `τ` need not be integrable.
* `TauCeti.Probability.abs_integral_sub_multivariateGaussian_le_of_steinKernel`: the bound above.

## Implementation notes

The proof is the smart path method. With `N ~ N(0, C)` independent of `X`, the function
`Ψ(s) = E h(√s N + √(1 - s) X)` joins `E h(X)` to `E h(N)`; its derivative is computed by
`TauCeti.hasDerivAt_integral_sqrt_smul_add_sqrt_smul`. Integration by parts in `N`
(`TauCeti.Probability.integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian`) for
fixed `X`, and the kernel identity for fixed `N`, give
`Ψ'(t) = (1/2) ∑ᵢⱼ E[(Cᵢⱼ - τᵢⱼ) ∂ⱼ∂ᵢh(√t N + √(1 - t) X)]`.

## References

* I. Nourdin, G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Theorem 6.1.2 and its proof, pp. 117–118.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {h : EuclideanSpace ℝ ι → ℝ}

/-! ### Square integrability -/

/-- The derivative of the truncation `u / (1 + ε u²)` of the identity, for `ε > 0`. -/
private theorem hasDerivAt_div_one_add_mul_sq {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u / (1 + ε * u ^ 2)) ((1 - ε * u ^ 2) / (1 + ε * u ^ 2) ^ 2) u := by
  have h0 : 1 + ε * u ^ 2 ≠ 0 := by positivity
  convert (hasDerivAt_id' u).fun_div (((hasDerivAt_pow 2 u).const_mul ε).const_add 1) h0 using 2
  push_cast
  ring

/-- The derivative of `u / (1 + ε u²)` has absolute value at most `1`. -/
private theorem abs_one_sub_div_sq_le_one {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    |(1 - ε * u ^ 2) / (1 + ε * u ^ 2) ^ 2| ≤ 1 := by
  have h0 : 0 ≤ ε * u ^ 2 := by positivity
  rw [abs_div, abs_of_pos (by positivity : 0 < (1 + ε * u ^ 2) ^ 2), div_le_one (by positivity),
    abs_le]
  constructor <;> nlinarith

/-- The truncation `u / (1 + ε u²)` is of class `C¹`. -/
private theorem contDiff_div_one_add_mul_sq {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 fun u : ℝ ↦ u / (1 + ε * u ^ 2) :=
  contDiff_id.div (by fun_prop) fun u ↦ by positivity

/-- The product `u (u / (1 + ε u²))` lies in `[0, ε⁻¹]`. -/
private theorem mul_div_one_add_mul_sq_mem_Icc {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    u * (u / (1 + ε * u ^ 2)) ∈ Set.Icc 0 ε⁻¹ := by
  rw [← mul_div_assoc]
  refine ⟨div_nonneg (mul_self_nonneg _) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity), mul_add, inv_mul_cancel_left₀ hε.ne']
  nlinarith [inv_pos.2 hε]

/-- The derivative of `u cos(u² + θ) / (1 + u²)`. -/
private theorem hasDerivAt_mul_cos_sq_div (θ u : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u / (1 + 1 * u ^ 2) * Real.cos (u ^ 2 + θ))
      ((1 - 1 * u ^ 2) / (1 + 1 * u ^ 2) ^ 2 * Real.cos (u ^ 2 + θ) -
        2 * u ^ 2 / (1 + 1 * u ^ 2) * Real.sin (u ^ 2 + θ)) u := by
  convert (hasDerivAt_div_one_add_mul_sq one_pos u).mul
    (((hasDerivAt_pow 2 u).add_const θ).cos) using 1
  push_cast
  ring

/-- The derivative of `u cos(u² + θ) / (1 + u²)` has absolute value at most `3`. -/
private theorem abs_mul_cos_sub_mul_sin_le (θ u : ℝ) :
    |(1 - 1 * u ^ 2) / (1 + 1 * u ^ 2) ^ 2 * Real.cos (u ^ 2 + θ) -
      2 * u ^ 2 / (1 + 1 * u ^ 2) * Real.sin (u ^ 2 + θ)| ≤ 3 := by
  have h₂ : |2 * u ^ 2 / (1 + 1 * u ^ 2)| ≤ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  rw [← Real.norm_eq_abs]
  refine (norm_sub_le _ _).trans ((add_le_add ?_ ?_).trans_eq
    (by norm_num : (1 * 1 + 2 * 1 : ℝ) = 3))
  · rw [norm_mul]
    exact mul_le_mul (abs_one_sub_div_sq_le_one one_pos u) (Real.abs_cos_le_one _)
      (norm_nonneg _) zero_le_one
  · rw [norm_mul]
    exact mul_le_mul h₂ (Real.abs_sin_le_one _) (norm_nonneg _) zero_le_two

/-- The amplitudes of `cos` and `sin` in the derivative of `u cos(u² + θ) / (1 + u²)` do not become
small together. -/
private theorem one_fourth_le_sq_add_sq (u : ℝ) :
    1 / 4 ≤ ((1 - 1 * u ^ 2) / (1 + 1 * u ^ 2) ^ 2) ^ 2 + (2 * u ^ 2 / (1 + 1 * u ^ 2)) ^ 2 := by
  have h : ((1 - 1 * u ^ 2) / (1 + 1 * u ^ 2) ^ 2) ^ 2 + (2 * u ^ 2 / (1 + 1 * u ^ 2)) ^ 2 =
      ((1 - u ^ 2) ^ 2 + 4 * (u ^ 2) ^ 2 * (1 + u ^ 2) ^ 2) / (1 + u ^ 2) ^ 4 := by
    field_simp
    ring
  rw [h, div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (7 * u ^ 2 - 3), pow_nonneg (sq_nonneg u) 3, pow_nonneg (sq_nonneg u) 4]

variable {Y T : Ω → ℝ}

/-- The functions `φ(u) = u cos(u² + θ) / (1 + u²)`, for `θ = 0` and `θ = π / 2`, have bounded
derivatives whose squares have a sum that is bounded below. Hence `T` is integrable if `T φ'(Y)` is
integrable for every `θ`. -/
private theorem integrable_of_forall_mul_deriv_mul_cos_sq_div (hY : AEStronglyMeasurable Y P)
    (hT : ∀ θ : ℝ, Integrable (fun ω ↦
      T ω * deriv (fun u : ℝ ↦ u / (1 + 1 * u ^ 2) * Real.cos (u ^ 2 + θ)) (Y ω)) P) :
    Integrable T P := by
  let φ (θ u : ℝ) : ℝ := u / (1 + 1 * u ^ 2) * Real.cos (u ^ 2 + θ)
  have hφd (θ u : ℝ) : deriv (φ θ) u = _ := (hasDerivAt_mul_cos_sq_div θ u).deriv
  have hφb (θ u : ℝ) : |deriv (φ θ) u| ≤ 3 := hφd θ u ▸ abs_mul_cos_sub_mul_sin_le θ u
  have hφc (θ : ℝ) : Continuous (deriv (φ θ)) :=
    ((contDiff_div_one_add_mul_sq one_pos).mul (by fun_prop)).continuous_deriv le_rfl
  let S (u : ℝ) : ℝ := deriv (φ 0) u ^ 2 + deriv (φ (Real.pi / 2)) u ^ 2
  have hS (u : ℝ) : 1 / 4 ≤ S u := by
    simp only [S, hφd, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, add_zero]
    refine (one_fourth_le_sq_add_sq u).trans_eq ?_
    linear_combination (((1 - 1 * u ^ 2) / (1 + 1 * u ^ 2) ^ 2) ^ 2 +
      (2 * u ^ 2 / (1 + 1 * u ^ 2)) ^ 2) * (-Real.sin_sq_add_cos_sq (u ^ 2))
  have hS0 (u : ℝ) : S u ≠ 0 := (one_div_pos.2 four_pos |>.trans_le (hS u)).ne'
  have hint (θ : ℝ) :
      Integrable (fun ω ↦ T ω * deriv (φ θ) (Y ω) * (deriv (φ θ) (Y ω) / S (Y ω))) P := by
    refine (hT θ).mul_bdd (c := 3 / (1 / 4)) (((hφc θ).div (((hφc 0).pow 2).add
      ((hφc (Real.pi / 2)).pow 2)) hS0).comp_aestronglyMeasurable hY) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_div]
    exact div_le_div₀ (by norm_num) (hφb θ _) (by norm_num) ((hS _).trans (le_abs_self _))
  refine ((hint 0).add (hint (Real.pi / 2))).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [mul_assoc, mul_assoc, ← mul_add, mul_div_assoc', mul_div_assoc', ← add_div, ← sq, ← sq,
    div_self (hS0 _), mul_one]

/-- The function `Y (Y / (1 + ε Y²))` is integrable. -/
private theorem integrable_mul_div_one_add_mul_sq [IsFiniteMeasure P]
    (hY : AEStronglyMeasurable Y P) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun ω ↦ Y ω * (Y ω / (1 + ε * Y ω ^ 2))) P :=
  .of_bound (hY.mul ((contDiff_div_one_add_mul_sq hε).continuous.comp_aestronglyMeasurable hY))
    ε⁻¹ (ae_of_all _ fun ω ↦ by
      have h := mul_div_one_add_mul_sq_mem_Icc hε (Y ω)
      rw [Real.norm_of_nonneg h.1]
      exact h.2)

/-- If `E[Y φ(Y)] = E[T φ'(Y)]` for every `C¹` function `φ` with bounded derivative, and `Y` is not
almost everywhere `0`, then `T` is integrable. -/
private theorem integrable_of_forall_integral_mul_comp_eq [IsFiniteMeasure P]
    (hY : AEStronglyMeasurable Y P) (hY0 : ¬ Y =ᵐ[P] 0)
    (hker : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → (∃ B, ∀ u, |deriv φ u| ≤ B) →
      ∫ ω, Y ω * φ (Y ω) ∂P = ∫ ω, T ω * deriv φ (Y ω) ∂P) : Integrable T P := by
  -- `ψ(u) = u / (1 + u²)` has `E[Y ψ(Y)] > 0`, so `T ψ'(Y)` is integrable.
  set ψ : ℝ → ℝ := fun u ↦ u / (1 + 1 * u ^ 2) with hψ
  have hψ₁ : ContDiff ℝ 1 ψ := contDiff_div_one_add_mul_sq one_pos
  have hψd (u : ℝ) : deriv ψ u = _ := (hasDerivAt_div_one_add_mul_sq one_pos u).deriv
  have hψb (u : ℝ) : |deriv ψ u| ≤ 1 := hψd u ▸ abs_one_sub_div_sq_le_one one_pos u
  have hYψ : Integrable (fun ω ↦ Y ω * ψ (Y ω)) P := integrable_mul_div_one_add_mul_sq hY one_pos
  have hne : ∫ ω, Y ω * ψ (Y ω) ∂P ≠ 0 := by
    rw [Ne, integral_eq_zero_iff_of_nonneg
      (fun ω ↦ (mul_div_one_add_mul_sq_mem_Icc one_pos (Y ω)).1) hYψ]
    refine fun h ↦ hY0 (h.mono fun ω hω ↦ ?_)
    have h1 : 1 + Y ω ^ 2 ≠ 0 := by positivity
    simpa [hψ, h1] using hω
  have hTψ : Integrable (fun ω ↦ T ω * deriv ψ (Y ω)) P :=
    not_imp_comm.1 integral_undef (hker ψ hψ₁ ⟨1, hψb⟩ ▸ hne)
  -- If `T φ'(Y)` is not integrable, neither is `T (φ + ψ)'(Y)`, and then the kernel identity gives
  -- `E[Y φ(Y)] = 0 = E[Y (φ + ψ)(Y)]`, which contradicts `E[Y ψ(Y)] ≠ 0`.
  have hTφ {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {B : ℝ} (hφ' : ∀ u, |deriv φ u| ≤ B)
      (hYφ : Integrable (fun ω ↦ Y ω * φ (Y ω)) P) :
      Integrable (fun ω ↦ T ω * deriv φ (Y ω)) P := by
    by_contra hn
    have hadd (u : ℝ) : deriv (φ + ψ) u = deriv φ u + deriv ψ u :=
      deriv_add (hφ.differentiable one_ne_zero u) (hψ₁.differentiable one_ne_zero u)
    have h₁ := hker φ hφ ⟨B, hφ'⟩
    have h₂ := hker (φ + ψ) (hφ.add hψ₁) ⟨B + 1, fun u ↦ by
      rw [hadd]
      exact (abs_add_le _ _).trans (add_le_add (hφ' u) (hψb u))⟩
    simp only [hadd, Pi.add_apply, mul_add] at h₂
    have hn' : ¬ Integrable (fun ω ↦ T ω * deriv φ (Y ω) + T ω * deriv ψ (Y ω)) P := fun h ↦
      hn ((h.sub hTψ).congr (ae_of_all _ fun ω ↦ add_sub_cancel_right _ _))
    rw [integral_undef hn] at h₁
    rw [integral_undef hn', integral_add hYφ hYψ, h₁, zero_add] at h₂
    exact hne h₂
  refine integrable_of_forall_mul_deriv_mul_cos_sq_div hY fun θ ↦
    hTφ (hψ₁.mul (by fun_prop)) (B := 3) (fun u ↦ ?_) ?_
  · rw [(hasDerivAt_mul_cos_sq_div θ u).deriv]
    exact abs_mul_cos_sub_mul_sin_le θ u
  · simp only [← mul_assoc]
    exact hYψ.mul_bdd (c := 1) ((by fun_prop : Continuous fun u : ℝ ↦
      Real.cos (u ^ 2 + θ)).comp_aestronglyMeasurable hY)
        (ae_of_all _ fun ω ↦ Real.abs_cos_le_one _)

/-- If `E[Y φ(Y)] = E[T φ'(Y)]` for every `C¹` function `φ` with bounded derivative, then
`Y ∈ L²`. -/
private theorem memLp_two_of_forall_integral_mul_comp_eq [IsFiniteMeasure P]
    (hY : AEStronglyMeasurable Y P)
    (hker : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → (∃ B, ∀ u, |deriv φ u| ≤ B) →
      ∫ ω, Y ω * φ (Y ω) ∂P = ∫ ω, T ω * deriv φ (Y ω) ∂P) : MemLp Y 2 P := by
  by_cases hY0 : Y =ᵐ[P] 0
  · exact MemLp.zero.ae_eq hY0.symm
  have hT := integrable_of_forall_integral_mul_comp_eq hY hY0 hker
  -- Test with the truncations `u / (1 + ε u²)` and let `ε → 0`, by Fatou's lemma.
  have hd {ε : ℝ} (hε : 0 < ε) (u : ℝ) := (hasDerivAt_div_one_add_mul_sq hε u).deriv
  have hbound {ε : ℝ} (hε : 0 < ε) :
      ∫ ω, Y ω * (Y ω / (1 + ε * Y ω ^ 2)) ∂P ≤ ∫ ω, |T ω| ∂P := by
    rw [hker _ (contDiff_div_one_add_mul_sq hε) ⟨1, fun u ↦ by
      rw [hd hε]
      exact abs_one_sub_div_sq_le_one hε u⟩]
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le hT.abs (ae_of_all _ fun ω ↦ ?_))
    rw [hd hε, norm_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_one_sub_div_sq_le_one hε _)
  have hpos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  refine (memLp_two_iff_integrable_sq hY).2 (integrable_of_tendsto_of_integral_le
    (l := Filter.atTop) (.of_forall fun n ↦ integrable_mul_div_one_add_mul_sq hY (hpos n))
    (.of_forall fun n ↦ ae_of_all _ fun ω ↦ (mul_div_one_add_mul_sq_mem_Icc (hpos n) (Y ω)).1)
    (ae_of_all _ fun ω ↦ ?_) (Filter.Frequently.of_forall fun n ↦ hbound (hpos n)))
  have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) * Y ω ^ 2) Filter.atTop
      (nhds 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Y ω ^ 2)).const_add 1
  simpa [sq] using (tendsto_const_nhds.div hlim one_ne_zero).const_mul (Y ω)

/-- **A vector with a Stein kernel is square-integrable**: if `τ` is a Stein kernel of the almost
everywhere strongly measurable vector `X` on a finite measure space, then `X ∈ L²`. No integrability
of `τ` is assumed. -/
theorem memLp_two_of_steinKernel [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι}
    (hX : AEStronglyMeasurable X P) {τ : ι → ι → Ω → ℝ}
    (hker : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) →
      ∀ i, ∫ ω, X ω i * φ (X ω) ∂P =
        ∑ j, ∫ ω, τ i j ω * fderiv ℝ φ (X ω) (EuclideanSpace.single j 1) ∂P) :
    MemLp X 2 P := by
  refine .of_eval_piLp fun i ↦ ?_
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
  refine memLp_two_of_forall_integral_mul_comp_eq (T := τ i i)
    (L.continuous.comp_aestronglyMeasurable hX) fun φ hφ ⟨B, hB⟩ ↦ ?_
  -- Test the kernel identity with functions of the `i`-th coordinate.
  have hd (x : EuclideanSpace ℝ ι) :
      HasFDerivAt (fun x : EuclideanSpace ℝ ι ↦ φ (x i)) (deriv φ (x i) • L) x :=
    (hφ.differentiable one_ne_zero (x i)).hasDerivAt.comp_hasFDerivAt
      (f := fun x : EuclideanSpace ℝ ι ↦ x i) x L.hasFDerivAt
  rw [hker (fun x ↦ φ (x i)) (hφ.comp L.contDiff) ⟨B * ‖L‖, fun x ↦ by
    rw [(hd x).fderiv, norm_smul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)⟩ i,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by
      simp [(hd _).fderiv, L, hj.symm]]
  simp [(hd _).fderiv, L]

/-! ### The smart path -/

/-- The Hessian entry `∂ⱼ∂ᵢh` of the partial derivative `∂ᵢh`, along an affine map
`x ↦ a x + y`. -/
private theorem fderiv_fderiv_apply_single_comp_affine (hh : ContDiff ℝ 2 h) (a : ℝ)
    (y x : EuclideanSpace ℝ ι) (i j : ι) :
    fderiv ℝ (fun x ↦ fderiv ℝ h (a • x + y) (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) =
      a * iteratedFDeriv ℝ 2 h (a • x + y)
        ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] := by
  have hd : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (a • x + y)) (a • x + y) :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero _).hasFDerivAt
  have hc : HasFDerivAt (fun x ↦ fderiv ℝ h (a • x + y) (EuclideanSpace.single i 1)) _ x :=
    (hd.comp x (((hasFDerivAt_id x).const_smul a).add_const y)).clm_apply
      (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)
  rw [hc.fderiv]
  simp [iteratedFDeriv_two_apply]

/-- The partial derivative `∂ᵢh` along an affine map `x ↦ a x + y`, for a `C²` function `h` with
bounded second derivative, is `C¹` with bounded derivative. -/
private theorem contDiff_and_norm_fderiv_le_comp_affine (hh : ContDiff ℝ 2 h) {C : ℝ}
    (hC : ∀ x, ‖iteratedFDeriv ℝ 2 h x‖ ≤ C) (a : ℝ) (y : EuclideanSpace ℝ ι) (i : ι) :
    ContDiff ℝ 1 (fun x ↦ fderiv ℝ h (a • x + y) (EuclideanSpace.single i 1)) ∧
      ∃ B, ∀ x, ‖fderiv ℝ (fun x ↦ fderiv ℝ h (a • x + y) (EuclideanSpace.single i 1)) x‖ ≤ B := by
  refine ⟨((hh.fderiv_right (m := 1) (by norm_num)).comp (by fun_prop)).clm_apply contDiff_const,
    ∑ _j : ι, |a| * C, fun x ↦ ?_⟩
  refine (ContinuousLinearMap.opNorm_le_sum_norm_apply_orthonormalBasis _
    (EuclideanSpace.basisFun ι ℝ)).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [EuclideanSpace.basisFun_apply, fderiv_fderiv_apply_single_comp_affine hh, norm_mul,
    Real.norm_eq_abs]
  gcongr
  refine ((iteratedFDeriv ℝ 2 h _).le_opNorm _).trans ?_
  simpa [Fin.prod_univ_two] using hC _

/-- The kernel identity of `V` for the partial derivative `∂ᵢh` along an affine map, for a `C²`
function `h` with bounded second derivative:
`E[Vᵢ ∂ᵢh(a V + y)] = a ∑ⱼ E[τᵢⱼ ∂ⱼ∂ᵢh(a V + y)]`. -/
private theorem integral_mul_fderiv_affine_eq_sum {V : Ω → EuclideanSpace ℝ ι}
    {τ : ι → ι → Ω → ℝ}
    (hker : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) →
      ∀ i, ∫ ω, V ω i * φ (V ω) ∂P =
        ∑ j, ∫ ω, τ i j ω * fderiv ℝ φ (V ω) (EuclideanSpace.single j 1) ∂P)
    (hh : ContDiff ℝ 2 h) {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ 2 h x‖ ≤ C) (a : ℝ)
    (y : EuclideanSpace ℝ ι) (i : ι) :
    ∫ ω, V ω i * fderiv ℝ h (a • V ω + y) (EuclideanSpace.single i 1) ∂P =
      a * ∑ j, ∫ ω, τ i j ω * iteratedFDeriv ℝ 2 h (a • V ω + y)
        ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] ∂P := by
  obtain ⟨h₁, h₂⟩ := contDiff_and_norm_fderiv_le_comp_affine hh hC a y i
  rw [hker _ h₁ h₂ i, Finset.mul_sum]
  simp_rw [fderiv_fderiv_apply_single_comp_affine hh, ← integral_const_mul, mul_left_comm]

/-- The centred Gaussian law `N(0, C)` has the constant Stein kernel `C`. -/
private theorem integral_mul_multivariateGaussian_eq_sum {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ' : ∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B)
    (i : ι) :
    ∫ x, x i * φ x ∂multivariateGaussian 0 C =
      ∑ j, ∫ x, C i j * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂multivariateGaussian 0 C := by
  obtain ⟨B, hB⟩ := hφ'
  have hφd := hφ.differentiable one_ne_zero
  have hcoord (k : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x k) 2 (multivariateGaussian 0 C) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' IsGaussian.memLp_two_id
  have h := integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian 0 hC φ hφd i ?_
    fun j ↦ Integrable.of_bound
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable B
      (ae_of_all _ fun x ↦ ((fderiv ℝ φ x).le_opNorm _).trans (by simpa using hB x))
  · simpa [integral_const_mul] using h
  · simpa [Pi.mul_def] using
      (hcoord i).integrable_mul (memLp_comp_toLp_of_norm_fderiv_le hcoord hφd hB)

/-- The Hessian entries of a function `h` with bounded second derivative, along a measurable `Z`,
times an integrable function are integrable. -/
private theorem integrable_mul_iteratedFDeriv_comp {g : Ω → ℝ} (hg : Integrable g P)
    {Z : Ω → EuclideanSpace ℝ ι} (hZ : AEMeasurable Z P) {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ 2 h x‖ ≤ B) (i j : ι) :
    Integrable (fun ω ↦ g ω * iteratedFDeriv ℝ 2 h (Z ω)
      ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]) P := by
  have hm : Measurable fun z ↦ iteratedFDeriv ℝ 2 h z
      ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] := by
    simpa [iteratedFDeriv_two_apply, Function.comp_def] using
      (ContinuousLinearMap.measurable_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))).comp
        (measurable_fderiv_apply_const ℝ (fderiv ℝ h) (EuclideanSpace.single j (1 : ℝ)))
  refine hg.mul_bdd (c := B) (hm.comp_aemeasurable hZ).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ((iteratedFDeriv ℝ 2 h _).le_opNorm _).trans ?_)
  simpa [Fin.prod_univ_two] using hB _

/-- The products of the entries of the gradient of a `C²` function `h` with bounded second
derivative, along a square-integrable `Z`, with those of a square-integrable vector are
integrable. -/
private theorem integrable_mul_fderiv_comp [IsFiniteMeasure P] (hh : ContDiff ℝ 2 h) {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ 2 h x‖ ≤ B) {Z V : Ω → EuclideanSpace ℝ ι} (hZ : MemLp Z 2 P)
    (hV : MemLp V 2 P) (i : ι) :
    Integrable (fun ω ↦ V ω i * fderiv ℝ h (Z ω) (EuclideanSpace.single i 1)) P := by
  simpa using hh.integrable_fderiv_comp_apply_of_memLp_two ⟨B, hB⟩ hZ
    (((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp
      (EuclideanSpace.proj i)).comp_memLp' hV)

/-- Integration by parts in a Gaussian variable `N ~ N(0, C)` independent of the square-integrable
vector `X`: `E[Nᵢ ∂ᵢh(a N + b X)] = a ∑ⱼ E[Cᵢⱼ ∂ⱼ∂ᵢh(a N + b X)]`. -/
private theorem integral_prod_mul_fderiv_eq_sum [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (hh : ContDiff ℝ 2 h) {B : ℝ} (hB : ∀ x, ‖iteratedFDeriv ℝ 2 h x‖ ≤ B) (a b : ℝ) (i : ι) :
    ∫ p, p.1 i * fderiv ℝ h (a • p.1 + b • X p.2) (EuclideanSpace.single i 1)
        ∂(multivariateGaussian 0 C).prod P =
      a * ∑ j, ∫ p, C i j * iteratedFDeriv ℝ 2 h (a • p.1 + b • X p.2)
        ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]
          ∂(multivariateGaussian 0 C).prod P := by
  have hN : MemLp (fun p : EuclideanSpace ℝ ι × Ω ↦ p.1) 2 ((multivariateGaussian 0 C).prod P) :=
    IsGaussian.memLp_two_id.comp_fst P
  have hZ : MemLp (fun p : EuclideanSpace ℝ ι × Ω ↦ a • p.1 + b • X p.2) 2
      ((multivariateGaussian 0 C).prod P) := (hN.const_smul a).add ((hX.comp_snd _).const_smul b)
  have hhess (j : ι) :=
    integrable_mul_iteratedFDeriv_comp (integrable_const (C i j)) hZ.aemeasurable hB i j
  simp_rw [integral_prod_symm _ (integrable_mul_fderiv_comp hh hB hZ hN i),
    fun j ↦ integral_prod_symm _ (hhess j)]
  rw [← integral_finsetSum _ fun j _ ↦ (hhess j).integral_prod_right, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ integral_mul_fderiv_affine_eq_sum
    (τ := fun i j _ ↦ C i j) (fun φ hφ hφ' ↦ integral_mul_multivariateGaussian_eq_sum hC hφ hφ')
    hh hB a (b • X ω) i)

/-- The derivative of a function along a combination of two vectors, as a sum over the
coordinates. -/
private theorem fderiv_apply_smul_add_smul_eq_sum (z u v : EuclideanSpace ℝ ι)
    (a b : ℝ) : fderiv ℝ h z (a • u + b • v) =
      ∑ i, (a * (u i * fderiv ℝ h z (EuclideanSpace.single i 1)) +
        b * (v i * fderiv ℝ h z (EuclideanSpace.single i 1))) := by
  have h' := congrArg (fderiv ℝ h z) ((EuclideanSpace.basisFun ι ℝ).sum_repr (a • u + b • v))
  simpa [add_mul, mul_assoc] using h'.symm

/-- The derivative of the smart path, as a sum over the Hessian entries. -/
private theorem integral_fderiv_smartPath_eq_sum [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X P) {τ : ι → ι → Ω → ℝ}
    (hτ : ∀ i j, Integrable (τ i j) P)
    (hker : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) →
      ∀ i, ∫ ω, X ω i * φ (X ω) ∂P =
        ∑ j, ∫ ω, τ i j ω * fderiv ℝ φ (X ω) (EuclideanSpace.single j 1) ∂P)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hh : ContDiff ℝ 2 h) {B : ℝ}
    (hB : ∀ x, ‖iteratedFDeriv ℝ 2 h x‖ ≤ B) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ p, fderiv ℝ h (√t • p.1 + √(1 - t) • X p.2)
        ((2 * √t)⁻¹ • p.1 + (-(2 * √(1 - t))⁻¹) • X p.2) ∂(multivariateGaussian 0 C).prod P =
      1 / 2 * ∑ i, ∑ j, ∫ p, (C i j - τ i j p.2) *
        iteratedFDeriv ℝ 2 h (√t • p.1 + √(1 - t) • X p.2)
          ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]
            ∂(multivariateGaussian 0 C).prod P := by
  have hX₂ := memLp_two_of_steinKernel hX hker
  have hN : MemLp (fun p : EuclideanSpace ℝ ι × Ω ↦ p.1) 2 ((multivariateGaussian 0 C).prod P) :=
    IsGaussian.memLp_two_id.comp_fst P
  have hX' : MemLp (fun p : EuclideanSpace ℝ ι × Ω ↦ X p.2) 2 ((multivariateGaussian 0 C).prod P) :=
    hX₂.comp_snd _
  have hZ : MemLp (fun p : EuclideanSpace ℝ ι × Ω ↦ √t • p.1 + √(1 - t) • X p.2) 2
      ((multivariateGaussian 0 C).prod P) :=
    (hN.const_smul √t).add (hX'.const_smul √(1 - t))
  have hgN := integrable_mul_fderiv_comp hh hB hZ hN
  have hgX := integrable_mul_fderiv_comp hh hB hZ hX'
  have hhC (i j : ι) :=
    integrable_mul_iteratedFDeriv_comp (integrable_const (C i j)) hZ.aemeasurable hB i j
  have hhτ (i j : ι) := integrable_mul_iteratedFDeriv_comp
    ((hτ i j).comp_snd (multivariateGaussian 0 C)) hZ.aemeasurable hB i j
  -- the kernel identity of `X` for a fixed value of the Gaussian variable
  have hright (i : ι) : ∫ p, X p.2 i * fderiv ℝ h (√t • p.1 + √(1 - t) • X p.2)
      (EuclideanSpace.single i 1) ∂(multivariateGaussian 0 C).prod P =
        √(1 - t) * ∑ j, ∫ p, τ i j p.2 * iteratedFDeriv ℝ 2 h (√t • p.1 + √(1 - t) • X p.2)
          ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]
            ∂(multivariateGaussian 0 C).prod P := by
    simp_rw [integral_prod _ (hgX i), fun j ↦ integral_prod _ (hhτ i j)]
    rw [← integral_finsetSum _ fun j _ ↦ (hhτ i j).integral_prod_left, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simpa only [add_comm (√t • x)] using
      integral_mul_fderiv_affine_eq_sum hker hh hB √(1 - t) (√t • x) i
  simp_rw [fderiv_apply_smul_add_smul_eq_sum]
  rw [integral_finsetSum, Finset.mul_sum]
  swap
  · exact fun i _ ↦ ((hgN i).const_mul _).add ((hgX i).const_mul _)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [sub_mul, fun j ↦ integral_sub (hhC i j) (hhτ i j)]
  rw [integral_add ((hgN i).const_mul _) ((hgX i).const_mul _), integral_const_mul,
    integral_const_mul, integral_prod_mul_fderiv_eq_sum hX₂ hC hh hB, hright,
    Finset.sum_sub_distrib]
  have ht₀ := (Real.sqrt_pos.2 ht.1).ne'
  have ht₁ := (Real.sqrt_pos.2 (sub_pos.2 ht.2)).ne'
  field_simp
  ring

/-- **The smart path bound for a vector with a Stein kernel.** Let `X` be a random vector on a
probability space with an integrable Stein kernel `τ`: `E[Xᵢ φ(X)] = ∑ⱼ E[τᵢⱼ ∂ⱼφ(X)]` for every `i`
and every `C¹` function `φ` with bounded derivative. For a positive semidefinite matrix `C` and a
`C²` function `h` whose second partial derivatives are bounded by `K`,
`|E h(X) - ∫ h dN(0, C)| ≤ (K / 2) ∑ᵢⱼ E|Cᵢⱼ - τᵢⱼ|`. -/
theorem abs_integral_sub_multivariateGaussian_le_of_steinKernel [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEStronglyMeasurable X P) {τ : ι → ι → Ω → ℝ}
    (hτ : ∀ i j, Integrable (τ i j) P)
    (hker : ∀ φ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ 1 φ → (∃ B, ∀ x, ‖fderiv ℝ φ x‖ ≤ B) →
      ∀ i, ∫ ω, X ω i * φ (X ω) ∂P =
        ∑ j, ∫ ω, τ i j ω * fderiv ℝ φ (X ω) (EuclideanSpace.single j 1) ∂P)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hh : ContDiff ℝ 2 h) {K : ℝ}
    (hK : ∀ x i j, |iteratedFDeriv ℝ 2 h x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]| ≤ K) :
    |∫ ω, h (X ω) ∂P - ∫ x, h x ∂multivariateGaussian 0 C| ≤
      K / 2 * ∑ i, ∑ j, ∫ ω, |C i j - τ i j ω| ∂P := by
  have hX₂ := memLp_two_of_steinKernel hX hker
  -- Bounded partial derivatives bound the second derivative.
  have hB (x : EuclideanSpace ℝ ι) : ‖iteratedFDeriv ℝ 2 h x‖ ≤ Fintype.card ι ^ 2 * K :=
    (iteratedFDeriv ℝ 2 h x).opNorm_le_card_sq_mul_of_norm_apply_le
      (EuclideanSpace.basisFun ι ℝ) fun i j ↦ by simpa using hK x i j
  set μ := (multivariateGaussian 0 C).prod P
  have hN : MemLp (fun p : EuclideanSpace ℝ ι × Ω ↦ p.1) 2 μ := IsGaussian.memLp_two_id.comp_fst P
  have hX' : MemLp (fun p : EuclideanSpace ℝ ι × Ω ↦ X p.2) 2 μ := hX₂.comp_snd _
  let Ψ (s : ℝ) : ℝ := ∫ p, h (√s • p.1 + √(1 - s) • X p.2) ∂μ
  obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope Ψ _ zero_lt_one
    (continuousOn_integral_sqrt_smul_add_sqrt_smul hh.continuous
      (hh.norm_le_of_norm_iteratedFDeriv_two_le hB) hN hX')
    fun t ht ↦ hasDerivAt_integral_sqrt_smul_add_sqrt_smul hh ⟨_, hB⟩ hN hX' ht
  have h0 : Ψ 0 = ∫ ω, h (X ω) ∂P := by
    simpa [Ψ] using integral_fun_snd (μ := multivariateGaussian 0 C) (ν := P) fun ω ↦ h (X ω)
  have h1 : Ψ 1 = ∫ x, h x ∂multivariateGaussian 0 C := by
    simpa [Ψ] using integral_fun_fst (μ := multivariateGaussian 0 C) (ν := P) h
  rw [integral_fderiv_smartPath_eq_sum hX hτ hker hC hh hB ht, h0, h1, sub_zero, div_one] at hslope
  rw [abs_sub_comm, ← hslope, abs_mul, abs_of_pos one_half_pos, div_mul_eq_mul_div, one_mul,
    div_mul_eq_mul_div, Finset.mul_sum]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have hint : Integrable (fun ω ↦ |C i j - τ i j ω|) P :=
    ((integrable_const _).sub (hτ i j)).abs
  calc _ ≤ ∫ p, K * |C i j - τ i j p.2| ∂μ := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((hint.comp_snd _).const_mul K) (ae_of_all _ fun p ↦ ?_)
        rw [norm_mul, mul_comm, Real.norm_eq_abs, Real.norm_eq_abs]
        gcongr
        exact hK _ _ _
    _ = K * ∫ ω, |C i j - τ i j ω| ∂P := by
        rw [integral_const_mul]
        congr 1
        simpa [μ] using integral_fun_snd (μ := multivariateGaussian 0 C) (ν := P)
          fun ω ↦ |C i j - τ i j ω|

end TauCeti.Probability

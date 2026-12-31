/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Summability.Convolution
public import TauCeti.Analysis.Complex.Summability.RayNbhd
public import TauCeti.Analysis.LaplaceTransform.Ray
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.LaplaceTransform.Convolution
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The Borel convolution along a ray and its Laplace integral

At level one, the Borel sum of a divergent series is the Laplace integral
`rayLaplace ϕ θ` of its minor `ϕ` along a ray of argument `θ`, and the minor of a product of two
series is, up to the constant terms, the convolution `borelConv ϕ ψ` of the minors
(`TauCeti.hasSum_minor_mul`). This file shows that the convolution keeps the hypotheses of the
Borel–Laplace method and that the Laplace integral turns it into a product. If `ϕ` and `ψ` are
holomorphic on a disc `|ξ| < R` and on the sector `rayNbhd θ δ` about the ray, with
`‖ϕ(ξ)‖ ≤ K₁ exp (A |ξ|)` and `‖ψ(ξ)‖ ≤ K₂ exp (A |ξ|)` on the sector, then

* `borelConv ϕ ψ` is holomorphic on the same set, because that set is star-shaped about `0`
  and the convolution only evaluates `ϕ` and `ψ` on the segment `[0, ξ]`;
* `‖borelConv ϕ ψ ξ‖ ≤ K₁ K₂ |ξ| exp (A |ξ|) ≤ K' exp (A' |ξ|)` on the sector, for every
  `A' > A`;
* `rayLaplace (borelConv ϕ ψ) θ z = rayLaplace ϕ θ z * rayLaplace ψ θ z` whenever
  `Re (e^{z + iθ}) > A`.

On the ray, `borelConv ϕ ψ (r e^{iθ})` is `e^{iθ}` times the Laplace convolution
`∫₀ʳ ϕ(u e^{iθ}) ψ((r - u) e^{iθ}) du` of the restrictions of `ϕ` and `ψ` to the ray
(`TauCeti.borelConv_ofReal_mul`), so the product formula is the convolution theorem for
one-sided Laplace transforms, `TauCeti.HasLaplace.posConvolution`.

## Main results

* `DifferentiableOn.borelConv`: the convolution of two functions holomorphic on an open set
  star-shaped about `0` is holomorphic there.
* `TauCeti.norm_borelConv_le`: the bound `K₁ K₂ |ξ| exp (A |ξ|)` from exponential bounds on the
  segment `(0, ξ)`.
* `TauCeti.exists_norm_borelConv_le_of_mem_rayNbhd`: exponential growth of every rate `A' > A`
  on the sector.
* `TauCeti.rayLaplace_borelConv_of_integrableOn`: the product formula wherever the two Laplace
  integrals along the ray converge absolutely.
* `TauCeti.rayLaplace_borelConv`: the three statements together under the hypotheses of the
  Borel–Laplace method.

## References

* E. Delabaere, *Divergent Series, Summability and Resurgence III. Resurgent Methods and the
  First Painlevé Equation*, Lecture Notes in Mathematics 2155, Springer, 2016, Proposition 3.4,
  p. 38, and Lemma 3.3, p. 43.
* M. Loday-Richaud, *Divergent Series, Summability and Resurgence II. Simple and Multiple
  Summability*, Lecture Notes in Mathematics 2154, Springer, 2016, p. 147.
-/

public section

open Complex MeasureTheory Metric Set

/-- A function continuous on a set `U` star-shaped about `0` is bounded on the segments `[0, ξ]`
with `ξ` in a closed ball contained in `U`. -/
private theorem exists_bound_ofReal_mul_of_starConvex {ϕ : ℂ → ℂ} {U : Set ℂ}
    (hϕ : ContinuousOn ϕ U) (hU₀ : StarConvex ℝ 0 U) {ξ₀ : ℂ} {r : ℝ}
    (hr : closedBall ξ₀ r ⊆ U) :
    ∃ M, ∀ ξ ∈ closedBall ξ₀ r, ∀ t ∈ Icc (0 : ℝ) 1, ‖ϕ (t * ξ)‖ ≤ M := by
  set S := (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) '' (closedBall ξ₀ r ×ˢ Icc 0 1)
  have hS : IsCompact S := ((isCompact_closedBall _ _).prod isCompact_Icc).image (by fun_prop)
  have hSU : S ⊆ U := by
    rintro _ ⟨⟨ξ, t⟩, ⟨hξ, ht⟩, rfl⟩
    simpa [real_smul] using hU₀.smul_mem (hr hξ) ht.1 ht.2
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn (hϕ.mono hSU)
  exact ⟨M, fun ξ hξ t ht ↦ hM _ ⟨(ξ, t), ⟨hξ, ht⟩, rfl⟩⟩

/-- **Holomorphy of the Borel convolution.** If `ϕ` and `ψ` are holomorphic on an open set `U`
that is star-shaped about `0`, then so is `borelConv ϕ ψ`: for `ξ ∈ U` the convolution only
evaluates `ϕ` and `ψ` on the segment `[0, ξ] ⊆ U`. -/
theorem DifferentiableOn.borelConv {ϕ ψ : ℂ → ℂ} {U : Set ℂ} (hϕ : DifferentiableOn ℂ ϕ U)
    (hψ : DifferentiableOn ℂ ψ U) (hU : IsOpen U) (hU₀ : StarConvex ℝ 0 U) :
    DifferentiableOn ℂ (TauCeti.borelConv ϕ ψ) U := by
  intro ξ₀ hξ₀
  -- The segment from `0` to a point of `U` stays in `U`.
  have hseg : ∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * ξ ∈ U := fun ξ hξ t ht ↦ by
    simpa [real_smul] using hU₀.smul_mem hξ ht.1 ht.2
  have h1t : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
  have hseg' : ∀ ξ ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) * ξ ∈ U := fun ξ hξ t ht ↦ by
    simpa using hseg ξ hξ (1 - t) (h1t t ht)
  -- Near `ξ₀`, the integrand is bounded uniformly in `t`.
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hξ₀)
  obtain ⟨M₁, hM₁⟩ := exists_bound_ofReal_mul_of_starConvex hϕ.continuousOn hU₀ hrU
  obtain ⟨M₂, hM₂⟩ := exists_bound_ofReal_mul_of_starConvex hψ.continuousOn hU₀ hrU
  have heq : TauCeti.borelConv ϕ ψ =
      fun ξ ↦ ∫ t in Ioc (0 : ℝ) 1, ξ * (ϕ (t * ξ) * ψ ((1 - t) * ξ)) :=
    funext fun ξ ↦ by rw [TauCeti.borelConv_def, intervalIntegral.integral_of_le zero_le_one]
  refine DifferentiableAt.differentiableWithinAt ?_
  rw [heq]
  refine (TauCeti.hasDerivAt_integral_of_dominated_of_differentiableOn
    (F := fun ξ (t : ℝ) ↦ ξ * (ϕ (t * ξ) * ψ ((1 - t) * ξ))) (U := ball ξ₀ r)
    (bound := fun _ ↦ (‖ξ₀‖ + r) * (M₁ * M₂)) isOpen_ball (mem_ball_self hr) (fun w hw ↦ ?_)
    ?_ (integrable_const _) ?_).differentiableAt
  · have hw' : w ∈ U := hrU (ball_subset_closedBall hw)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact continuousOn_const.mul
      ((hϕ.continuousOn.comp (by fun_prop) fun t ht ↦ hseg w hw' t (Ioc_subset_Icc_self ht)).mul
        (hψ.continuousOn.comp (by fun_prop) fun t ht ↦ hseg' w hw' t (Ioc_subset_Icc_self ht)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht w hw
    have ht' := Ioc_subset_Icc_self ht
    have hw' : w ∈ closedBall ξ₀ r := ball_subset_closedBall hw
    have h₁ := hM₁ w hw' t ht'
    have h₂ := hM₂ w hw' (1 - t) (h1t t ht')
    push_cast at h₂
    rw [norm_mul, norm_mul]
    exact mul_le_mul (norm_le_of_mem_closedBall hw')
      (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)) (by positivity)
      (by positivity)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    exact differentiableOn_id.mul
      ((hϕ.comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦ (t : ℂ) * w).differentiableOn
          fun w hw ↦ hseg w (hrU (ball_subset_closedBall hw)) t ht').mul
        (hψ.comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦ (1 - (t : ℂ)) * w).differentiableOn
          fun w hw ↦ hseg' w (hrU (ball_subset_closedBall hw)) t ht'))

namespace TauCeti

/-- **The growth of the Borel convolution.** If `‖ϕ (t ξ)‖ ≤ K₁ exp (A |t ξ|)` and
`‖ψ (t ξ)‖ ≤ K₂ exp (A |t ξ|)` for `0 < t < 1`, then
`‖borelConv ϕ ψ ξ‖ ≤ K₁ K₂ |ξ| exp (A |ξ|)`: the exponentials of the two factors multiply to
`exp (A |ξ|)` all along the segment. -/
theorem norm_borelConv_le {ϕ ψ : ℂ → ℂ} {K₁ K₂ A : ℝ} {ξ : ℂ}
    (hϕ : ∀ t ∈ Ioo (0 : ℝ) 1, ‖ϕ (t * ξ)‖ ≤ K₁ * Real.exp (A * ‖(t : ℂ) * ξ‖))
    (hψ : ∀ t ∈ Ioo (0 : ℝ) 1, ‖ψ (t * ξ)‖ ≤ K₂ * Real.exp (A * ‖(t : ℂ) * ξ‖)) :
    ‖borelConv ϕ ψ ξ‖ ≤ K₁ * K₂ * ‖ξ‖ * Real.exp (A * ‖ξ‖) := by
  have hhalf : (2⁻¹ : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hK₁ : 0 ≤ K₁ := by
    have := (norm_nonneg _).trans (hϕ _ hhalf)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ) * ξ‖ = t * ‖ξ‖ := fun t ht ↦ by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := 1)
    (f := fun t : ℝ ↦ ξ * (ϕ (t * ξ) * ψ ((1 - t) * ξ)))
    (C := K₁ * K₂ * ‖ξ‖ * Real.exp (A * ‖ξ‖)) ?_
  · simpa [borelConv_def] using h
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with t ht1 ht
  rw [uIoc_of_le zero_le_one] at ht
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have h₁ := hϕ t ht'
  have h₂ := hψ (1 - t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  rw [hnorm t ht'.1.le] at h₁
  rw [hnorm (1 - t) (by linarith [ht'.2])] at h₂
  push_cast at h₂
  have hexp : Real.exp (A * (t * ‖ξ‖)) * Real.exp (A * ((1 - t) * ‖ξ‖)) =
      Real.exp (A * ‖ξ‖) := by
    rw [← Real.exp_add]
    ring_nf
  calc ‖ξ * (ϕ (t * ξ) * ψ ((1 - t) * ξ))‖
      = ‖ξ‖ * (‖ϕ (t * ξ)‖ * ‖ψ ((1 - t) * ξ)‖) := by rw [norm_mul, norm_mul]
    _ ≤ ‖ξ‖ * (K₁ * Real.exp (A * (t * ‖ξ‖)) * (K₂ * Real.exp (A * ((1 - t) * ‖ξ‖)))) := by
        gcongr
    _ = K₁ * K₂ * ‖ξ‖ * (Real.exp (A * (t * ‖ξ‖)) * Real.exp (A * ((1 - t) * ‖ξ‖))) := by ring
    _ = K₁ * K₂ * ‖ξ‖ * Real.exp (A * ‖ξ‖) := by rw [hexp]

/-- **Exponential growth of the Borel convolution on a sector.** If `ϕ` and `ψ` grow at most
like `exp (A |ξ|)` on the sector `rayNbhd θ δ`, then their convolution grows at most like
`exp (A' |ξ|)` there, for every `A' > A`. -/
theorem exists_norm_borelConv_le_of_mem_rayNbhd {ϕ ψ : ℂ → ℂ} {θ δ K₁ K₂ A A' : ℝ}
    (hϕ : ∀ ξ ∈ rayNbhd θ δ, ‖ϕ ξ‖ ≤ K₁ * Real.exp (A * ‖ξ‖))
    (hψ : ∀ ξ ∈ rayNbhd θ δ, ‖ψ ξ‖ ≤ K₂ * Real.exp (A * ‖ξ‖)) (hA : A < A') :
    ∃ K' : ℝ, ∀ ξ ∈ rayNbhd θ δ, ‖borelConv ϕ ψ ξ‖ ≤ K' * Real.exp (A' * ‖ξ‖) := by
  refine ⟨K₁ * K₂ / (A' - A), fun ξ hξ ↦ ?_⟩
  have hc : 0 < A' - A := sub_pos.2 hA
  have hK₁ : 0 ≤ K₁ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hϕ ξ hξ)) (Real.exp_pos _)
  have hK₂ : 0 ≤ K₂ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hψ ξ hξ)) (Real.exp_pos _)
  -- `|ξ| ≤ exp ((A' - A) |ξ|) / (A' - A)`, from `x + 1 ≤ exp x`.
  have hx : ‖ξ‖ ≤ Real.exp ((A' - A) * ‖ξ‖) / (A' - A) := by
    rw [le_div_iff₀ hc]
    linarith [Real.add_one_le_exp ((A' - A) * ‖ξ‖)]
  have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, (t : ℂ) * ξ ∈ rayNbhd θ δ := fun t ht ↦
    (ofReal_mul_mem_rayNbhd_iff ht.1).2 hξ
  calc ‖borelConv ϕ ψ ξ‖ ≤ K₁ * K₂ * ‖ξ‖ * Real.exp (A * ‖ξ‖) :=
        norm_borelConv_le (fun t ht ↦ hϕ _ (hseg t ht)) (fun t ht ↦ hψ _ (hseg t ht))
    _ ≤ K₁ * K₂ * (Real.exp ((A' - A) * ‖ξ‖) / (A' - A)) * Real.exp (A * ‖ξ‖) := by
        gcongr
    _ = K₁ * K₂ / (A' - A) * Real.exp ((A' - A) * ‖ξ‖ + A * ‖ξ‖) := by
        rw [Real.exp_add]
        ring
    _ = K₁ * K₂ / (A' - A) * Real.exp (A' * ‖ξ‖) := by ring_nf

/-- **The Borel convolution along a line through `0`.** At `ξ = r c` with `r` real, the
convolution is `c` times the convolution `∫₀ʳ ϕ(u c) ψ((r - u) c) du` of the restrictions of
`ϕ` and `ψ` to the line `ℝ c`. -/
theorem borelConv_ofReal_mul (ϕ ψ : ℂ → ℂ) (r : ℝ) (c : ℂ) :
    borelConv ϕ ψ (r * c) = c * ∫ u in (0 : ℝ)..r, ϕ (u * c) * ψ ((r - u : ℝ) * c) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun u : ℝ ↦ c * (ϕ (u * c) * ψ ((r - u : ℝ) * c))) r
  simp only [mul_zero, mul_one] at h
  rw [borelConv_def, ← intervalIntegral.integral_const_mul, ← h, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h₁ : (t : ℂ) * (r * c) = ((r * t : ℝ) : ℂ) * c := by push_cast; ring
  have h₂ : (1 - (t : ℂ)) * (r * c) = ((r - r * t : ℝ) : ℂ) * c := by push_cast; ring
  simp only [h₁, h₂, real_smul]
  ring

/-- **The Laplace integral of a Borel convolution.** If the Laplace integrals of `ϕ` and `ψ`
along the ray of argument `θ` converge absolutely at `z`, then the Laplace integral of
`borelConv ϕ ψ` along that ray at `z` is their product. This is the convolution theorem for
one-sided Laplace transforms, applied to the restrictions of `ϕ` and `ψ` to the ray. -/
theorem rayLaplace_borelConv_of_integrableOn {ϕ ψ : ℂ → ℂ} {θ : ℝ} {z : ℂ}
    (hϕ : IntegrableOn
      (fun r : ℝ ↦ cexp (-(cexp (z + θ * I) * r)) • ϕ (r * cexp (θ * I))) (Ioi 0))
    (hψ : IntegrableOn
      (fun r : ℝ ↦ cexp (-(cexp (z + θ * I) * r)) • ψ (r * cexp (θ * I))) (Ioi 0)) :
    rayLaplace (borelConv ϕ ψ) θ z = rayLaplace ϕ θ z * rayLaplace ψ θ z := by
  set w := cexp (z + θ * I)
  set e := cexp (θ * I)
  have hf : HasLaplace (fun r : ℝ ↦ ϕ (r * e)) w
      (∫ r in Ioi (0 : ℝ), cexp (-(w * r)) * ϕ (r * e)) :=
    .intro (by simpa only [neg_mul, smul_eq_mul] using hϕ.integrable)
      (by simp only [neg_mul, smul_eq_mul])
  have hg : HasLaplace (fun r : ℝ ↦ ψ (r * e)) w
      (∫ r in Ioi (0 : ℝ), cexp (-(w * r)) * ψ (r * e)) :=
    .intro (by simpa only [neg_mul, smul_eq_mul] using hψ.integrable)
      (by simp only [neg_mul, smul_eq_mul])
  have hconv := (hf.posConvolution hg (ContinuousLinearMap.mul ℂ ℂ)).integral_eq
  simp only [ContinuousLinearMap.mul_apply', smul_eq_mul] at hconv
  -- On the ray, the Borel convolution is `e` times the Laplace convolution.
  have hray : ∫ r in Ioi (0 : ℝ), cexp (-(w * r)) • borelConv ϕ ψ (r * e) =
      e * ∫ r in Ioi (0 : ℝ), cexp (-w * r) • posConvolution (fun r : ℝ ↦ ϕ (r * e))
        (fun r : ℝ ↦ ψ (r * e)) ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ ℝ)
          volume r := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    simp only [posConvolution, indicator_of_mem hr, borelConv_ofReal_mul,
      ContinuousLinearMap.bilinearRestrictScalars_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.mul_apply', smul_eq_mul, neg_mul]
    ring
  simp only [rayLaplace_def, smul_eq_mul] at hray ⊢
  rw [hray, hconv]
  ring

/-- **Convolution and Laplace integrals along a ray.** Let `ϕ` and `ψ` be holomorphic on a disc
`|ξ| < R` and on the sector `rayNbhd θ δ` about the ray of argument `θ`, with
`‖ϕ ξ‖ ≤ K₁ exp (A |ξ|)` and `‖ψ ξ‖ ≤ K₂ exp (A |ξ|)` on the sector. Then `borelConv ϕ ψ` is
holomorphic on the same set, grows at most like `exp (A' |ξ|)` on the sector for every `A' > A`,
and its Laplace integral along the ray is the product of those of `ϕ` and `ψ` wherever
`Re (e^{z + iθ}) > A` (Delabaere, Lemma 3.3 and Proposition 3.4). -/
theorem rayLaplace_borelConv {θ δ R K₁ K₂ A : ℝ} {ϕ ψ : ℂ → ℂ} (hδ : 0 < δ) (hR : 0 < R)
    (hϕ : DifferentiableOn ℂ ϕ (ball 0 R ∪ rayNbhd θ δ))
    (hψ : DifferentiableOn ℂ ψ (ball 0 R ∪ rayNbhd θ δ))
    (hϕg : ∀ ξ ∈ rayNbhd θ δ, ‖ϕ ξ‖ ≤ K₁ * Real.exp (A * ‖ξ‖))
    (hψg : ∀ ξ ∈ rayNbhd θ δ, ‖ψ ξ‖ ≤ K₂ * Real.exp (A * ‖ξ‖)) :
    DifferentiableOn ℂ (borelConv ϕ ψ) (ball 0 R ∪ rayNbhd θ δ) ∧
      (∀ A' > A, ∃ K' : ℝ, ∀ ξ ∈ rayNbhd θ δ, ‖borelConv ϕ ψ ξ‖ ≤ K' * Real.exp (A' * ‖ξ‖)) ∧
      ∀ z : ℂ, A < (cexp (z + θ * I)).re →
        rayLaplace (borelConv ϕ ψ) θ z = rayLaplace ϕ θ z * rayLaplace ψ θ z := by
  refine ⟨hϕ.borelConv hψ (isOpen_ball.union (isOpen_rayNbhd θ δ))
    (starConvex_ball_union_rayNbhd hR θ δ),
    fun A' hA' ↦ exists_norm_borelConv_le_of_mem_rayNbhd hϕg hψg hA', fun z hz ↦ ?_⟩
  have hray : MapsTo (fun r : ℝ ↦ (r : ℂ) * cexp (θ * I)) (Ioi 0) (ball 0 R ∪ rayNbhd θ δ) :=
    fun r hr ↦ Or.inr (ofReal_mul_cexp_mem_rayNbhd hr hδ)
  have hbound : ∀ {χ : ℂ → ℂ} {K : ℝ}, (∀ ξ ∈ rayNbhd θ δ, ‖χ ξ‖ ≤ K * Real.exp (A * ‖ξ‖)) →
      ∀ r : ℝ, 0 < r → ‖χ (r * cexp (θ * I))‖ ≤ K * Real.exp (A * r) := fun hχ r hr ↦ by
    have h := hχ _ (ofReal_mul_cexp_mem_rayNbhd hr hδ)
    rwa [norm_ofReal_mul_exp_mul_I hr.le] at h
  exact rayLaplace_borelConv_of_integrableOn
    (integrableOn_cexp_neg_mul_smul_ray_of_norm_le (hϕ.continuousOn.comp (by fun_prop) hray)
      (hbound hϕg) hz)
    (integrableOn_cexp_neg_mul_smul_ray_of_norm_le (hψ.continuousOn.comp (by fun_prop) hray)
      (hbound hψg) hz)

end TauCeti

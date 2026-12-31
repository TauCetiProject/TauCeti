/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Summability.Convolution
public import TauCeti.Analysis.Complex.Summability.RayNbhd
public import TauCeti.Analysis.LaplaceTransform.Ray
import TauCeti.Analysis.LaplaceTransform.Convolution
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Integral.Exp.Complex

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
  and the convolution only evaluates `ϕ` and `ψ` on the segment `[0, ξ]`
  (`DifferentiableOn.borelConv`);
* `‖borelConv ϕ ψ ξ‖ ≤ K₁ K₂ |ξ| exp (A |ξ|) ≤ K' exp (A' |ξ|)` on the sector, for every
  `A' > A`;
* `rayLaplace (borelConv ϕ ψ) θ z = rayLaplace ϕ θ z * rayLaplace ψ θ z` whenever
  `Re (e^{z + iθ}) > A`.

On the ray, `borelConv ϕ ψ (r e^{iθ})` is `e^{iθ}` times the Laplace convolution
`∫₀ʳ ϕ(u e^{iθ}) ψ((r - u) e^{iθ}) du` of the restrictions of `ϕ` and `ψ` to the ray
(`TauCeti.borelConv_ofReal_mul`), so the product formula is the convolution theorem for
one-sided Laplace transforms, `TauCeti.HasLaplace.posConvolution`.

## Main results

* `TauCeti.exists_norm_borelConv_le_of_mem_rayNbhd`: exponential growth of every rate `A' > A`
  on the sector, from the bound `TauCeti.norm_borelConv_le`.
* `TauCeti.integrableOn_cexp_neg_mul_smul_ray_borelConv`,
  `TauCeti.rayLaplace_borelConv_of_integrableOn`: wherever the two Laplace integrals along the
  ray converge absolutely, so does that of the convolution, and it is their product.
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

namespace TauCeti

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

/-- On the ray of argument `θ`, the Laplace integrand of `borelConv ϕ ψ` is `e^{iθ}` times the
Laplace integrand of the Laplace convolution of the restrictions of `ϕ` and `ψ` to the ray. -/
private theorem cexp_neg_mul_smul_borelConv_ray (ϕ ψ : ℂ → ℂ) (θ : ℝ) (w : ℂ) {r : ℝ}
    (hr : r ∈ Ioi 0) :
    cexp (-(w * r)) • borelConv ϕ ψ (r * cexp (θ * I)) =
      cexp (θ * I) * (cexp (-w * r) • posConvolution (fun r : ℝ ↦ ϕ (r * cexp (θ * I)))
        (fun r : ℝ ↦ ψ (r * cexp (θ * I)))
          ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ ℝ) volume r) := by
  simp only [posConvolution, indicator_of_mem hr, borelConv_ofReal_mul,
    ContinuousLinearMap.bilinearRestrictScalars_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.mul_apply', smul_eq_mul, neg_mul]
  ring

/-- The Laplace transforms at `w = e^{z + iθ}` of the restrictions of `ϕ` and `ψ` to the ray of
argument `θ`, given absolute convergence of their Laplace integrals along the ray at `z`. -/
private theorem hasLaplace_ray {ϕ : ℂ → ℂ} {θ : ℝ} {z : ℂ}
    (hϕ : IntegrableOn
      (fun r : ℝ ↦ cexp (-(cexp (z + θ * I) * r)) • ϕ (r * cexp (θ * I))) (Ioi 0)) :
    HasLaplace (fun r : ℝ ↦ ϕ (r * cexp (θ * I))) (cexp (z + θ * I))
      (∫ r in Ioi (0 : ℝ), cexp (-(cexp (z + θ * I) * r)) * ϕ (r * cexp (θ * I))) :=
  .intro (by simpa only [neg_mul, smul_eq_mul] using hϕ.integrable)
    (by simp only [neg_mul, smul_eq_mul])

/-- **Convergence of the Laplace integral of a Borel convolution.** If the Laplace integrals of
`ϕ` and `ψ` along the ray of argument `θ` converge absolutely at `z`, then so does that of
`borelConv ϕ ψ`. -/
theorem integrableOn_cexp_neg_mul_smul_ray_borelConv {ϕ ψ : ℂ → ℂ} {θ : ℝ} {z : ℂ}
    (hϕ : IntegrableOn
      (fun r : ℝ ↦ cexp (-(cexp (z + θ * I) * r)) • ϕ (r * cexp (θ * I))) (Ioi 0))
    (hψ : IntegrableOn
      (fun r : ℝ ↦ cexp (-(cexp (z + θ * I) * r)) • ψ (r * cexp (θ * I))) (Ioi 0)) :
    IntegrableOn
      (fun r : ℝ ↦ cexp (-(cexp (z + θ * I) * r)) • borelConv ϕ ψ (r * cexp (θ * I))) (Ioi 0) :=
  IntegrableOn.congr_fun (μ := volume) (((hasLaplace_ray hϕ).posConvolution (hasLaplace_ray hψ)
    (ContinuousLinearMap.mul ℂ ℂ)).integrable.const_mul (cexp (θ * I)))
      (fun _ hr ↦ (cexp_neg_mul_smul_borelConv_ray ϕ ψ θ _ hr).symm) measurableSet_Ioi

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
  have hconv := ((hasLaplace_ray hϕ).posConvolution (hasLaplace_ray hψ)
    (ContinuousLinearMap.mul ℂ ℂ)).integral_eq
  simp only [ContinuousLinearMap.mul_apply', smul_eq_mul] at hconv
  -- On the ray, the Borel convolution is `e^{iθ}` times the Laplace convolution.
  have hray := setIntegral_congr_fun (μ := volume) measurableSet_Ioi
    fun _ hr ↦ cexp_neg_mul_smul_borelConv_ray ϕ ψ θ (cexp (z + θ * I)) hr
  rw [integral_const_mul] at hray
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
  have hθ : |θ - θ| < δ := by rwa [sub_self, abs_zero]
  have hray : MapsTo (fun r : ℝ ↦ (r : ℂ) * cexp (θ * I)) (Ioi 0) (ball 0 R ∪ rayNbhd θ δ) :=
    fun r hr ↦ Or.inr (ofReal_mul_cexp_mem_rayNbhd hr hθ)
  -- Along the ray, the integrands are continuous and bounded by `K exp (A r)`.
  have hint : ∀ {χ : ℂ → ℂ} {K : ℝ}, DifferentiableOn ℂ χ (ball 0 R ∪ rayNbhd θ δ) →
      (∀ ξ ∈ rayNbhd θ δ, ‖χ ξ‖ ≤ K * Real.exp (A * ‖ξ‖)) →
      IntegrableOn (fun r : ℝ ↦ cexp (-(cexp (z + θ * I) * r)) • χ (r * cexp (θ * I)))
        (Ioi 0) := by
    intro χ K hχ hχg
    simpa only [neg_mul, IntegrableOn] using integrable_cexp_neg_mul_smul_of_norm_le_mul_exp
      (f := fun r : ℝ ↦ χ (r * cexp (θ * I)))
      ((hχ.continuousOn.comp (by fun_prop) hray).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        simpa only [norm_ofReal_mul_exp_mul_I hr.le] using
          hχg _ (ofReal_mul_cexp_mem_rayNbhd hr hθ)) hz
  exact rayLaplace_borelConv_of_integrableOn (hint hϕ hϕg) (hint hψ hψg)

end TauCeti

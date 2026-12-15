/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Kernel
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl

/-!
# The decay of the Leray projection of a compactly supported field

Let `μ` be an additive Haar measure on a finite-dimensional real inner product space `E` of
dimension `d`, let `φ : E → ℝ` be a compactly supported `C¹` function and `e ∈ E`. The field
`φ e` has compact support, but in dimension `d ≥ 2`, when `∫ φ ≠ 0` and `e ≠ 0`, its Leray
projection `ℙ(φ e)` does not. Its Helmholtz–Weyl decomposition is explicit:

`ℙ(φ e) = φ e - ∂_e (φ ⋆ G)`,

where `G x = x / (d μ(B(0, 1)) ‖x‖ᵈ)` is the divergence kernel (`TauCeti.divergenceKernel`)
(`TauCeti.coeFn_lerayProjection_smul_const`). Indeed `∂_e (φ ⋆ G) = ∇⟪φ ⋆ G, e⟫`, because the
derivative of `φ ⋆ G` is symmetric, and it is square integrable; and `φ e - ∂_e (φ ⋆ G)` is
solenoidal, because both terms have divergence `∂_e φ`.

Off twice a ball containing the support of `φ` this is `ℙ(φ e) = -∂_e (φ ⋆ G)`
(`TauCeti.coeFn_lerayProjection_smul_const_of_two_mul_lt_norm`), and the far field of the potential
`φ ⋆ G` (`TauCeti.norm_fderiv_convolution_divergenceKernel_sub_le`) gives

`ℙ(φ e)(x) = -(∫ φ) DG(x) e + O(‖x‖ ^ (-d - 1))` as `‖x‖ → ∞`

(`TauCeti.norm_lerayProjection_smul_const_add_le`). The leading term is the field of a dipole,
homogeneous of degree `-d`, and in dimension `d ≥ 2` it is at least
`(d μ(B(0, 1)))⁻¹ |∫ φ| ‖e‖ ‖x‖ ^ (-d)`
(`TauCeti.mul_norm_le_norm_fderiv_divergenceKernel_apply`). In every dimension `ℙ(φ e)` is
`O(‖x‖ ^ (-d))` (`TauCeti.norm_lerayProjection_smul_const_le`), and in dimension `d ≥ 2`, for
large `‖x‖`, it is at least half the above lower bound on the norm of the leading term
(`TauCeti.exists_mul_le_norm_lerayProjection_smul_const`). So, in dimension `d ≥ 2`, `ℙ(φ e)`
decays exactly like `‖x‖ ^ (-d)` when `∫ φ ≠ 0` and `e ≠ 0`. In that case, since `‖x‖ ^ (-d)` is
not integrable at infinity, `ℙ(φ e)` is not integrable although `φ e` is: this slow decay is what
prevents the Leray projection from preserving integrability.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Section III.1 (the Helmholtz–Weyl decomposition).
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, Chapter 1 (the Leray projection).
-/

public section

open MeasureTheory Metric Module Set Filter TopologicalSpace
open scoped Convolution RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {φ : E → ℝ}

/-- **The Leray projection of `φ e`.** For a compactly supported `C¹` function `φ` and a vector
`e`, the Leray projection of the field `φ e` is `φ e - ∂_e (φ ⋆ G)`, where `G` is the divergence
kernel. Equivalently, the Helmholtz–Weyl decomposition of `φ e` is
`φ e = ℙ(φ e) + ∇⟪φ ⋆ G, e⟫`. -/
theorem coeFn_lerayProjection_smul_const (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (e : E) {u : Lp E 2 μ} (hu : u =ᵐ[μ] fun x ↦ φ x • e) :
    lerayProjection μ u =ᵐ[μ] fun x ↦
      φ x • e - fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x e := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ae_of_all _ fun _ ↦ Subsingleton.elim _ _
  set W := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ
  have hW : ContDiff ℝ 1 W :=
    hφc.contDiff_convolution_left _ hφ (locallyIntegrable_divergenceKernel μ)
  set g : E → E := fun x ↦ fderiv ℝ W x e
  have hg : MemLp g 2 μ :=
    (ContinuousLinearMap.apply ℝ E e).comp_memLp'
      (memLp_fderiv_convolution_divergenceKernel (by norm_num) hφ hφc)
  set v : Lp E 2 μ := u - hg.toLp g
  have hv : v =ᵐ[μ] fun x ↦ φ x • e - g x := by
    filter_upwards [Lp.coeFn_sub u (hg.toLp g), hu, hg.coeFn_toLp] with x h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃]
  -- `v` is solenoidal: `φ e` and `g = (∂_e φ) ⋆ G` both have weak divergence `∂_e φ`.
  have hsol : v ∈ solenoidalLp E 2 μ := by
    rw [mem_solenoidalLp_iff]
    have h₁ : HasWeakDivergenceOn μ ⊤ (fun x ↦ φ x • e) (fun x ↦ fderiv ℝ φ x e) := by
      have hc : ContDiff ℝ 1 fun x ↦ φ x • e := hφ.smul contDiff_const
      have h := (hc.contDiffOn (s := ((⊤ : Opens E) : Set E))).hasWeakDivergenceOn (μ := μ)
      convert h using 2 with x
      rw [fderiv_smul_const ((hφ.differentiable one_ne_zero) x)]
      simp [LinearMap.trace_smulRight]
    have h₂ : HasWeakDivergenceOn μ ⊤ g (fun x ↦ fderiv ℝ φ x e) := by
      have hgW : g = (fun x ↦ fderiv ℝ φ x e) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ]
          divergenceKernel μ :=
        funext fun x ↦ fderiv_convolution_divergenceKernel_apply hφ hφc x e
      rw [hgW]
      exact (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
        ).integrable_of_hasCompactSupport
          (hφc.fderiv_apply (𝕜 := ℝ) e)).hasWeakDivergenceOn_convolution_divergenceKernel
    have h := h₁.sub h₂
    rw [sub_self] at h
    refine (isSolenoidalOn_iff_hasWeakDivergenceOn.2 h).congr_ae ?_
    rw [Opens.coe_top, Measure.restrict_univ]
    exact hv.symm
  -- `u - v = g` is the gradient of `q = ⟪φ ⋆ G, e⟫`, since the derivative of `φ ⋆ G` is symmetric.
  have hq : HasWeakFDerivOn μ ⊤ (fun x ↦ ⟪W x, e⟫) fun x ↦ innerSL ℝ ((u - v) x) := by
    refine ((hW.inner ℝ contDiff_const).contDiffOn.hasWeakFDerivOn_fderiv).congr_ae_deriv ?_
    rw [Opens.coe_top, Measure.restrict_univ]
    have huv : u - v = hg.toLp g := sub_sub_cancel u _
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [huv, hx]
    ext w
    rw [fderiv_inner_apply ℝ ((hW.differentiable one_ne_zero) x)
      (differentiableAt_const e), fderiv_const_apply, zero_apply, inner_zero_right, zero_add,
      inner_fderiv_convolution_divergenceKernel_comm hφ hφc x e w]
    simp [g, W]
  rw [(lerayProjection_eq_iff_exists_hasWeakFDerivOn hsol).2 ⟨_, hq⟩]
  exact hv

/-- **The Leray projection of `φ e` off the support of `φ`.** Let `φ` be a `C¹` function
vanishing outside the closed ball of radius `R` about the origin, and `e` a vector. For almost every
`x` with `‖x‖ > 2 R`, the Leray projection of `φ e` is `ℙ(φ e)(x) = -∂_e (φ ⋆ G)(x)`, where `G` is
the divergence kernel. -/
theorem coeFn_lerayProjection_smul_const_of_two_mul_lt_norm (hφ : ContDiff ℝ 1 φ) {R : ℝ}
    (hR : tsupport φ ⊆ closedBall 0 R) (e : E) {u : Lp E 2 μ} (hu : u =ᵐ[μ] fun x ↦ φ x • e) :
    ∀ᵐ x ∂μ, 2 * R < ‖x‖ → lerayProjection μ u x =
      -fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x e := by
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_tsupport φ) hR
  filter_upwards [coeFn_lerayProjection_smul_const hφ hφc e hu] with x hx hxR
  have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
    linarith [mem_closedBall_zero_iff.1 (hR h), norm_nonneg x]
  rw [hx, hφx, zero_smul, zero_sub]

/-- **The far field of the Leray projection of `φ e`.** Let `φ` be a `C¹` function vanishing
outside the closed ball of radius `R` about the origin, and `e` a vector. For almost every `x` with
`‖x‖ > 2 R`, the Leray projection of `φ e` is the dipole field `-(∫ φ) DG(x) e`, where `G` is the
divergence kernel, up to an error `O(‖x‖ ^ (-d - 1))`:

`‖ℙ(φ e)(x) + (∫ φ) DG(x) e‖ ≤ (d μ(B(0, 1)))⁻¹ (d + 2)² 2 ^ (d + 2) R (∫ |φ|) ‖e‖ ‖x‖ ^ (-d - 1)`.
-/
theorem norm_lerayProjection_smul_const_add_le (hφ : ContDiff ℝ 1 φ) {R : ℝ}
    (hR : tsupport φ ⊆ closedBall 0 R) (e : E) {u : Lp E 2 μ} (hu : u =ᵐ[μ] fun x ↦ φ x • e) :
    ∀ᵐ x ∂μ, 2 * R < ‖x‖ →
      ‖lerayProjection μ u x + (∫ y, φ y ∂μ) • fderiv ℝ (divergenceKernel μ) x e‖ ≤
        ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
          (((finrank ℝ E : ℝ) + 2) ^ 2 * 2 ^ ((finrank ℝ E : ℝ) + 2)) * R *
            (∫ y, ‖φ y‖ ∂μ) * ‖e‖ * ‖x‖ ^ (-(finrank ℝ E : ℝ) - 1) := by
  filter_upwards [coeFn_lerayProjection_smul_const_of_two_mul_lt_norm hφ hR e hu] with x hx hxR
  set L := fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] divergenceKernel μ) x -
    (∫ y, φ y ∂μ) • fderiv ℝ (divergenceKernel μ) x
  have hL : lerayProjection μ u x + (∫ y, φ y ∂μ) • fderiv ℝ (divergenceKernel μ) x e = -L e := by
    rw [hx hxR]
    simp only [L, sub_apply, smul_apply]
    abel
  rw [hL, norm_neg]
  refine (L.le_opNorm e).trans ?_
  rw [mul_right_comm _ ‖e‖]
  gcongr
  exact norm_fderiv_convolution_divergenceKernel_sub_le hφ.continuous hR hxR

/-- **The Leray projection of `φ e` is `O(‖x‖ ^ (-d))`.** Let `φ` be a `C¹` function vanishing
outside the closed ball of radius `R` about the origin, and `e` a vector. For almost every `x` with
`‖x‖ > 2 R`,

`‖ℙ(φ e)(x)‖ ≤ (d μ(B(0, 1)))⁻¹ (1 + d) 2 ^ d (∫ |φ|) ‖e‖ ‖x‖ ^ (-d)`. -/
theorem norm_lerayProjection_smul_const_le (hφ : ContDiff ℝ 1 φ) {R : ℝ}
    (hR : tsupport φ ⊆ closedBall 0 R) (e : E) {u : Lp E 2 μ} (hu : u =ᵐ[μ] fun x ↦ φ x • e) :
    ∀ᵐ x ∂μ, 2 * R < ‖x‖ →
      ‖lerayProjection μ u x‖ ≤
        ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * (1 + finrank ℝ E) *
          2 ^ (finrank ℝ E : ℝ) * (∫ y, ‖φ y‖ ∂μ) * ‖e‖ * ‖x‖ ^ (-(finrank ℝ E : ℝ)) := by
  filter_upwards [coeFn_lerayProjection_smul_const_of_two_mul_lt_norm hφ hR e hu] with x hx hxR
  rw [hx hxR, norm_neg]
  refine (ContinuousLinearMap.le_opNorm _ e).trans ?_
  rw [mul_right_comm _ ‖e‖]
  gcongr
  exact norm_fderiv_convolution_divergenceKernel_le hφ.continuous hR hxR

/-- **A lower bound for the Leray projection of `φ e` far away.** In dimension at least two, for a
compactly supported `C¹` function `φ` and a vector `e`, the Leray projection of `φ e` is far away
at least half the lower bound `(d μ(B(0, 1)))⁻¹ |∫ φ| ‖e‖ ‖x‖ ^ (-d)` on the norm of its leading
term `-(∫ φ) DG(x) e`: for some radius `R'` and almost every `x` with `‖x‖ ≥ R'`,

`(d μ(B(0, 1)))⁻¹ |∫ φ| ‖e‖ ‖x‖ ^ (-d) / 2 ≤ ‖ℙ(φ e)(x)‖`.

The left-hand side is positive when `∫ φ ≠ 0` and `e ≠ 0`, and then `ℙ(φ e)` decays no faster
than `‖x‖ ^ (-d)`. In dimension one the Leray projection vanishes. -/
theorem exists_mul_le_norm_lerayProjection_smul_const (hd : 2 ≤ finrank ℝ E)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (e : E) {u : Lp E 2 μ}
    (hu : u =ᵐ[μ] fun x ↦ φ x • e) :
    ∃ R' : ℝ, ∀ᵐ x ∂μ, R' ≤ ‖x‖ →
      ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * |∫ y, φ y ∂μ| * ‖e‖ / 2 *
          ‖x‖ ^ (-(finrank ℝ E : ℝ)) ≤ ‖lerayProjection μ u x‖ := by
  set A : ℝ := ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * |∫ y, φ y ∂μ| * ‖e‖
  have hA : 0 ≤ A := by positivity
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall (0 : E)
  set C : ℝ := ((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ *
    (((finrank ℝ E : ℝ) + 2) ^ 2 * 2 ^ ((finrank ℝ E : ℝ) + 2)) * R *
      (∫ y, ‖φ y‖ ∂μ) * ‖e‖
  rcases hA.eq_or_lt with hA0 | hA0
  · exact ⟨0, ae_of_all _ fun x _ ↦ by rw [← hA0]; simp⟩
  refine ⟨max (2 * |R| + 1) (2 * C / A), ?_⟩
  filter_upwards [norm_lerayProjection_smul_const_add_le hφ hR e hu] with x hx hxR
  have hx2R : 2 * R < ‖x‖ := by
    linarith [le_abs_self R, le_max_left (2 * |R| + 1) (2 * C / A)]
  have hx0 : 0 < ‖x‖ := by linarith [abs_nonneg R, le_max_left (2 * |R| + 1) (2 * C / A)]
  have hxC : 2 * C / A ≤ ‖x‖ := (le_max_right _ _).trans hxR
  have hrem : ‖lerayProjection μ u x + (∫ y, φ y ∂μ) • fderiv ℝ (divergenceKernel μ) x e‖ ≤
      C * ‖x‖ ^ (-(finrank ℝ E : ℝ) - 1) := hx hx2R
  -- The leading term is at least `A ‖x‖ ^ (-d)`, and the remainder at most `A ‖x‖ ^ (-d) / 2`.
  have hlead : A * ‖x‖ ^ (-(finrank ℝ E : ℝ)) ≤
      ‖(∫ y, φ y ∂μ) • fderiv ℝ (divergenceKernel μ) x e‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have := mul_norm_le_norm_fderiv_divergenceKernel_apply (μ := μ) hd (norm_pos_iff.1 hx0) e
    calc A * ‖x‖ ^ (-(finrank ℝ E : ℝ)) = |∫ y, φ y ∂μ| *
          (((finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1))⁻¹ * ‖x‖ ^ (-(finrank ℝ E : ℝ)) * ‖e‖) := by
          simp only [A]
          ring
      _ ≤ _ := by gcongr
  have hsmall : C * ‖x‖ ^ (-(finrank ℝ E : ℝ) - 1) ≤ A / 2 * ‖x‖ ^ (-(finrank ℝ E : ℝ)) := by
    rw [Real.rpow_sub_one hx0.ne', ← mul_div_assoc, div_le_iff₀ hx0]
    have hC : C ≤ A / 2 * ‖x‖ := by
      rw [div_le_iff₀ hA0] at hxC
      linarith
    calc C * ‖x‖ ^ (-(finrank ℝ E : ℝ)) ≤ A / 2 * ‖x‖ * ‖x‖ ^ (-(finrank ℝ E : ℝ)) := by gcongr
      _ = _ := by ring
  have htri := norm_sub_norm_le ((∫ y, φ y ∂μ) • fderiv ℝ (divergenceKernel μ) x e)
    (-lerayProjection μ u x)
  rw [sub_neg_eq_add, add_comm, norm_neg] at htri
  calc A / 2 * ‖x‖ ^ (-(finrank ℝ E : ℝ))
      = A * ‖x‖ ^ (-(finrank ℝ E : ℝ)) - A / 2 * ‖x‖ ^ (-(finrank ℝ E : ℝ)) := by ring
    _ ≤ _ := by linarith

end TauCeti

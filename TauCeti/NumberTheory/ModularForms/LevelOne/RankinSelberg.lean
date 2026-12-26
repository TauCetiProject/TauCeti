/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.UnitaryCoefficients
public import TauCeti.NumberTheory.ModularForms.Petersson.RankinSelberg
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ModularForms.LFunction.Basic

/-!
# The Rankin–Selberg residue at level one

For a cusp form `f ∈ S_k(SL₂(ℤ))` put
$$I(s) = \int_{0 \le \operatorname{Re}\tau < 1}
  |f(\tau)|^2 (\operatorname{Im}\tau)^{k+s}\, d\mu(\tau),$$
where `dμ = dx dy / y²` is the hyperbolic measure on `ℍ`. This file proves
$$\lim_{s \to 1^+} (s - 1)\, I(s)
  = \frac{3}{\pi} \operatorname{Re}\langle f, f \rangle_{\mathcal D},$$
where `⟨f, f⟩_𝒟 = CuspForm.peterssonInnerFd f f` integrates `|f(τ)|² (Im τ)^k` over the standard
fundamental domain `𝒟` of `SL₂(ℤ)`, of hyperbolic area `π / 3`. No Hecke hypothesis is needed.

This is the level-one case of the Rankin–Selberg residue formula
`CuspForm.tendsto_sub_one_mul_setIntegral_norm_sq_mul_im` for `S_k(Γ₁(N), χ)`. At level one the
subgroup `Γ₁(1)` is all of `SL₂(ℤ)` (`CongruenceSubgroup.Gamma1_one_top`), every form has trivial
nebentypus (`CuspForm.mem_cuspFormCharSpace_one_level_one`), the index `[SL₂(ℤ) : Γ₁(1)·{±I}]` is
one, and the coset sum defining the Petersson product `CuspForm.peterssonInnerCosets` has the single
term `peterssonInnerFd` (`CuspForm.peterssonInnerCosets_eq_peterssonInnerFd_of_withCenter_eq_top`).

The Mellin evaluation `CuspForm.setIntegral_norm_sq_mul_im_eq_tsum` computes `I(s)` through the
`q`-expansion of `f`. When `a(1) ≠ 0` it reads, in terms of the unitary coefficients
`λ(n) = a(n) n^{-(k-1)/2} / a(1)` of `CuspForm.unitaryHeckeCoeff`,
$$I(s) = \frac{\Gamma(k+s-1)}{(4\pi)^{k+s-1}} |a(1)|^2 \sum_{n \ge 1} \frac{|\lambda(n)|^2}{n^s},$$
and the series converges for `s > 1`. Together with the residue, this is what expresses the
Petersson norm of a level-one eigenform through the value at `s = 1` of its adjoint `L`-function.

## Main results

* `CuspForm.peterssonInnerCosets_Gamma1_one`: the Petersson product of two `Γ₁(1)` cusp forms is
  their pairing over `𝒟`.
* `CuspForm.tendsto_sub_one_mul_setIntegral_norm_sq_mul_im_levelOne`: the Rankin–Selberg residue
  formula for `S_k(SL₂(ℤ))`.
* `CuspForm.setIntegral_norm_sq_mul_im_eq_tsum_unitaryHeckeCoeff`: the Mellin evaluation of `I(s)`
  in the unitary normalization.
* `CuspForm.summable_norm_sq_unitaryHeckeCoeff_div_rpow`: convergence of `∑ |λ(n)|² / n^s` for
  `s > 1`.

## References

* D. Bump, *Automorphic Forms and Representations* (1997), §1.6.
* H. Iwaniec, *Spectral Methods of Automorphic Forms* (2002), Chapter 3.
-/

public section

open MeasureTheory Filter Topology Real UpperHalfPlane ModularGroup CongruenceSubgroup TauCeti
open Matrix.SpecialLinearGroup (mapGL)
open TauCeti.ModularGroup (unitVerticalStrip)
open scoped MatrixGroups ModularForm

namespace CuspForm

variable {k : ℤ}

/-- **The Petersson product at level `Γ₁(1)` is the pairing over `𝒟`**: since `Γ₁(1) = SL₂(ℤ)`,
the coset sum defining `peterssonInnerCosets` has a single term. -/
theorem peterssonInnerCosets_Gamma1_one (f g : CuspForm ((Gamma1 1).map (mapGL ℝ)) k) :
    peterssonInnerCosets f g = peterssonInnerFd f g :=
  peterssonInnerCosets_eq_peterssonInnerFd_of_withCenter_eq_top
    (top_unique (Gamma1_one_top ▸ (Gamma1 1).le_withCenter)) f g

/-- **Rankin–Selberg residue formula at level one**: for `f ∈ S_k(SL₂(ℤ))`,
$$\lim_{s \to 1^+} (s - 1) \int_{0 \le \operatorname{Re}\tau < 1}
    |f(\tau)|^2 (\operatorname{Im}\tau)^{k + s}\, d\mu(\tau)
  = \frac{3}{\pi} \operatorname{Re}\langle f, f \rangle_{\mathcal D},$$
the integral being against the hyperbolic measure `dx dy / y²`, and `⟨f, f⟩_𝒟` the integral of
`|f(τ)|² (Im τ)^k` over the standard fundamental domain `𝒟` (`peterssonInnerFd`). The pairing
`peterssonInnerFd f f` is real (`peterssonInnerFd_self_im`), so its real part determines it. -/
theorem tendsto_sub_one_mul_setIntegral_norm_sq_mul_im_levelOne (f : CuspForm 𝒮ℒ k) :
    Tendsto
      (fun s : ℝ ↦ (s - 1) * ∫ τ in unitVerticalStrip, ‖f τ‖ ^ 2 * τ.im ^ k * τ.im ^ s)
      (𝓝[>] 1) (𝓝 (3 / π * (peterssonInnerFd f f).re)) := by
  let F := (cuspFormGamma1OneEquiv k).symm f
  have hidx : (Gamma1 1).withCenter.index = 1 := by
    simp [Gamma1_one_top, Subgroup.withCenter_def]
  have h := tendsto_sub_one_mul_setIntegral_norm_sq_mul_im F.mem_cuspFormCharSpace_one_level_one
  rw [hidx, Nat.cast_one, mul_one, peterssonInnerCosets_Gamma1_one] at h
  simpa only [F, coe_cuspFormGamma1OneEquiv_symm_apply, peterssonInnerFd_def] using h

/-- Dividing `|a(n)|²` by `n^(k+s-1)` is dividing `|a(1)|² |λ(n)|²` by `n^s`, where
`λ = f.unitaryHeckeCoeff`. -/
private theorem norm_sq_qExpansion_coeff_div_rpow_eq (f : CuspForm 𝒮ℒ k)
    (h1 : (qExpansion 1 f).coeff 1 ≠ 0) (s : ℝ) (n : ℕ) :
    ‖(qExpansion 1 f).coeff n‖ ^ 2 / (n : ℝ) ^ ((k : ℝ) + s - 1) =
      ‖(qExpansion 1 f).coeff 1‖ ^ 2 * (‖f.unitaryHeckeCoeff n‖ ^ 2 / (n : ℝ) ^ s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL]
  have hn' : (0 : ℝ) < n := by positivity
  rw [f.qExpansion_coeff_eq_mul_unitaryHeckeCoeff h1 n, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _), mul_pow, mul_pow,
    Real.rpow_div_two_sq hn'.le, show (k : ℝ) + s - 1 = ((k - 1 : ℤ) : ℝ) + s by push_cast; ring,
    Real.rpow_add hn']
  field_simp

/-- **Mellin evaluation of the strip integral in the unitary normalization.** Let `f` be a
level-one cusp form with `a(1) ≠ 0` and unitary coefficients
`λ(n) = a(n) n^(-(k-1)/2) / a(1)` (`CuspForm.unitaryHeckeCoeff`). For real `s` with
`k + s - 1 > 0`,
$$\int_{0 \le \operatorname{Re}\tau < 1} |f(\tau)|^2 (\operatorname{Im}\tau)^{k+s}\, d\mu(\tau)
  = \frac{\Gamma(k+s-1)}{(4\pi)^{k+s-1}}\, |a(1)|^2 \sum_{n \ge 1} \frac{|\lambda(n)|^2}{n^s}.$$
For `s > 1` the series converges (`CuspForm.summable_norm_sq_unitaryHeckeCoeff_div_rpow`). -/
theorem setIntegral_norm_sq_mul_im_eq_tsum_unitaryHeckeCoeff (f : CuspForm 𝒮ℒ k)
    (h1 : (qExpansion 1 f).coeff 1 ≠ 0) {s : ℝ} (hs : 0 < k + s - 1) :
    ∫ τ in unitVerticalStrip, ‖f τ‖ ^ 2 * τ.im ^ k * τ.im ^ s =
      Real.Gamma (k + s - 1) / (4 * π) ^ (k + s - 1) * ‖(qExpansion 1 f).coeff 1‖ ^ 2 *
        ∑' n : ℕ, ‖f.unitaryHeckeCoeff n‖ ^ 2 / (n : ℝ) ^ s := by
  have h := setIntegral_norm_sq_mul_im_eq_tsum ((cuspFormGamma1OneEquiv k).symm f) hs
  simp only [coe_cuspFormGamma1OneEquiv_symm_apply] at h
  simp_rw [h, norm_sq_qExpansion_coeff_div_rpow_eq f h1, tsum_mul_left, mul_assoc]

/-- **Convergence of the Rankin–Selberg series in the unitary normalization.** For every
level-one cusp form `f` and real `s > 1`, the series `∑ |λ(n)|² / n^s` of its unitary
coefficients `λ = f.unitaryHeckeCoeff` converges. -/
theorem summable_norm_sq_unitaryHeckeCoeff_div_rpow (f : CuspForm 𝒮ℒ k) {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ ↦ ‖f.unitaryHeckeCoeff n‖ ^ 2 / (n : ℝ) ^ s := by
  by_cases h1 : (qExpansion 1 f).coeff 1 = 0
  · simp [h1]
  have h := summable_norm_sq_qExpansion_coeff_div_rpow f one_pos one_mem_strictPeriods_SL hs
  simp only [norm_sq_qExpansion_coeff_div_rpow_eq f h1] at h
  exact (summable_mul_left_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr h1))).mp h

end CuspForm

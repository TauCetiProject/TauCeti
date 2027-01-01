/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.UnitaryCoefficients
public import TauCeti.NumberTheory.ModularForms.Petersson.RankinSelberg
public import TauCeti.NumberTheory.EulerProduct.RankinSelberg
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import TauCeti.NumberTheory.LSeries.EulerProduct
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# The Rankin–Selberg residue and Euler product at level one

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

For an eigenform `f ≠ 0` of every `Tₚ`, the series `∑ λ(n)² n^(-s)` is an Euler product. Along
the powers of `p` the coefficients obey `λ(p^(j+2)) = λ(p) λ(p^(j+1)) - λ(p^j)`. Thus, for unitary
Satake parameters `α + β = λ(p)` and `α β = 1`, the local identity
`TauCeti.IsHeckeEigensequence.mk_apply_prime_pow_sq_mul_symPowerEulerPolynomial_two` of a Hecke
eigensequence reads
$$(1 - \alpha^2 x)(1 - x)(1 - \beta^2 x) \sum_{j \ge 0} \lambda(p^j)^2 x^j = 1 + x.$$
Since `1 + x = (1 - x²) / (1 - x)`, for `Re s > 1` the Euler product
`A₁(s) = ∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹` of the finite adjoint function
converges, and
$$\sum_{n \ge 1} \frac{\lambda(n)^2}{n^s} = \frac{\zeta(s) A_1(s)}{\zeta(2s)}.$$
The local series converge by the convergence of the Rankin–Selberg series, without a bound on
the Satake parameters.

Dividing by `ζ(s) / ζ(2 s)` and letting `s → 1⁺` along the reals, the residue of the Rankin–Selberg
integral, the residue one of `ζ` and `ζ(2) = π² / 6` give the limit of the adjoint Euler product:
$$|a(1)|^2 \frac{\Gamma(k)}{(4\pi)^k} A_1(s) \to \frac{\pi}{2}
  \operatorname{Re}\langle f, f \rangle_{\mathcal D} \qquad (s \to 1^+),$$
and this limit of `A₁(s)` is a positive real number. The constant is `(3 / π) ζ(2) = π / 2`.

## Main results

* `CuspForm.peterssonInnerCosets_Gamma1_one`: the Petersson product of two `Γ₁(1)` cusp forms is
  their pairing over `𝒟`.
* `CuspForm.tendsto_sub_one_mul_setIntegral_norm_sq_mul_im_levelOne`: the Rankin–Selberg residue
  formula for `S_k(SL₂(ℤ))`.
* `CuspForm.setIntegral_norm_sq_mul_im_eq_tsum_unitaryHeckeCoeff`: the Mellin evaluation of `I(s)`
  in the unitary normalization.
* `CuspForm.summable_norm_sq_unitaryHeckeCoeff_div_rpow`: convergence of `∑ |λ(n)|² / n^s` for
  `s > 1`.
* `CuspForm.LSeriesSummable_unitaryHeckeCoeff_sq`: absolute convergence of `∑ λ(n)² n^(-s)` for
  `Re s > 1`.
* `CuspForm.mk_unitaryHeckeCoeff_prime_pow_sq_mul_symPowerEulerPolynomial_two` and
  `CuspForm.symPowerEulerFactor_two_mul_tsum_unitaryHeckeCoeff_prime_pow_sq`: the local
  identity, formally and at `x = p^(-s)`.
* `CuspForm.LSeries_unitaryHeckeCoeff_sq_eulerProduct_hasProd`: the Euler product of
  `∑ λ(n)² n^(-s)`.
* `CuspForm.hasProd_inv_symPowerEulerFactor_two_unitaryHeckeCoeff` and
  `CuspForm.LSeries_unitaryHeckeCoeff_sq_eq_riemannZeta_mul_tprod_div`: convergence of the adjoint
  Euler product and `∑ λ(n)² n^(-s) = ζ(s) A₁(s) / ζ(2 s)`.
* `CuspForm.tendsto_sub_one_mul_tsum_norm_sq_unitaryHeckeCoeff_div_rpow`: the residue of
  `∑ |λ(n)|² / n^s` at `s = 1`.
* `CuspForm.tendsto_tprod_inv_symPowerEulerFactor_two_unitaryHeckeCoeff` and
  `CuspForm.tendsto_mul_tprod_inv_symPowerEulerFactor_two_unitaryHeckeCoeff`: the limit of `A₁(s)`
  as `s → 1⁺`, and the Rankin–Selberg formula `|a(1)|² Γ(k) (4π)^(-k) A₁(s) → (π / 2) Re⟨f, f⟩_𝒟`.
* `CuspForm.exists_pos_tendsto_tprod_inv_symPowerEulerFactor_two_unitaryHeckeCoeff`: the limit of
  `A₁(s)` is positive.

## References

* D. Bump, *Automorphic Forms and Representations* (1997), §1.6.
* H. Iwaniec, *Spectral Methods of Automorphic Forms* (2002), Chapter 3.
* R. Holowinsky and K. Soundararajan, *Mass equidistribution for Hecke eigenforms*, Ann. of Math.
  **172** (2010), §2, p. 1523, the display before (2.1), for the Euler product of `L(s, sym² f)`.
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

/-- **Absolute convergence of the Rankin–Selberg `L`-series.** For every level-one cusp form `f`,
the `L`-series `∑ λ(n)² n^(-s)` of the squares of its unitary coefficients
`λ = f.unitaryHeckeCoeff` converges absolutely for `Re s > 1`. -/
theorem LSeriesSummable_unitaryHeckeCoeff_sq (f : CuspForm 𝒮ℒ k) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s := by
  refine Summable.of_norm ((f.summable_norm_sq_unitaryHeckeCoeff_div_rpow hs).congr fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.norm_term_eq, hn, ↓reduceIte, norm_pow]

/-- The weight of a nonzero level-one cusp form is positive. -/
private theorem weight_pos_of_ne_zero {f : CuspForm 𝒮ℒ k} (hf : f ≠ 0) : (0 : ℝ) < k := by
  exact_mod_cast (show (0 : ℤ) < 12 by norm_num).trans_le (twelve_le_weight_of_ne_zero hf)

/-- **The residue of the Rankin–Selberg series at `s = 1`.** Let `f` be a level-one cusp form with
first coefficient `a(1)` and unitary coefficients `λ = f.unitaryHeckeCoeff`. Then, as real
`s → 1⁺`,
$$(s - 1) \sum_{n \ge 1} \frac{|\lambda(n)|^2}{n^s}
  \to \frac{3}{\pi} \cdot \frac{(4\pi)^k}{\Gamma(k)\, |a(1)|^2}\,
    \operatorname{Re}\langle f, f \rangle_{\mathcal D}.$$
This combines the Mellin evaluation
`CuspForm.setIntegral_norm_sq_mul_im_eq_tsum_unitaryHeckeCoeff` with the residue formula
`CuspForm.tendsto_sub_one_mul_setIntegral_norm_sq_mul_im_levelOne`. If `a(1) = 0`, both sides are
zero. -/
theorem tendsto_sub_one_mul_tsum_norm_sq_unitaryHeckeCoeff_div_rpow (f : CuspForm 𝒮ℒ k) :
    Tendsto (fun s : ℝ ↦ (s - 1) * ∑' n : ℕ, ‖f.unitaryHeckeCoeff n‖ ^ 2 / (n : ℝ) ^ s)
      (𝓝[>] 1)
      (𝓝 (3 / π * (peterssonInnerFd f f).re /
        (Real.Gamma k / (4 * π) ^ (k : ℝ) * ‖(qExpansion 1 f).coeff 1‖ ^ 2))) := by
  by_cases h1 : (qExpansion 1 f).coeff 1 = 0
  · -- Both sides vanish: `λ = 0`, and the limit divides by `|a(1)|² = 0`.
    simp [h1]
  have hk : (0 : ℝ) < k := weight_pos_of_ne_zero (f := f) <| by
    rintro rfl; simp [qExpansion_zero] at h1
  -- The factor `Γ(k + s - 1) (4π)^(-(k + s - 1)) |a(1)|²` of the Mellin evaluation.
  set G : ℝ → ℝ := fun s ↦
    Real.Gamma (k + s - 1) / (4 * π) ^ ((k : ℝ) + s - 1) * ‖(qExpansion 1 f).coeff 1‖ ^ 2
  have hG : ContinuousAt G 1 := by
    have hΓ : ContinuousAt Real.Gamma ((k : ℝ) + 1 - 1) :=
      (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).continuousAt
    have hΓ' : ContinuousAt (fun s : ℝ ↦ Real.Gamma ((k : ℝ) + s - 1)) 1 :=
      hΓ.comp (f := fun s : ℝ ↦ (k : ℝ) + s - 1) (by fun_prop)
    exact (hΓ'.div (continuousAt_const.rpow (by fun_prop) (Or.inl (by positivity)))
      (by positivity)).mul continuousAt_const
  have hG1 : G 1 = Real.Gamma k / (4 * π) ^ (k : ℝ) * ‖(qExpansion 1 f).coeff 1‖ ^ 2 := by
    simp [G]
  have hG1₀ : G 1 ≠ 0 := by
    rw [hG1]
    have := Real.Gamma_pos_of_pos hk
    positivity
  rw [← hG1]
  refine ((tendsto_sub_one_mul_setIntegral_norm_sq_mul_im_levelOne f).div
    (hG.tendsto.mono_left nhdsWithin_le_nhds) hG1₀).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hGs : G s ≠ 0 := by
    have := Real.Gamma_pos_of_pos (show 0 < (k : ℝ) + s - 1 by linarith)
    positivity
  rw [Pi.div_apply, setIntegral_norm_sq_mul_im_eq_tsum_unitaryHeckeCoeff f h1 (by linarith),
    div_eq_iff hGs]
  simp only [G]
  ring

variable (f : CuspForm 𝒮ℒ k) (h : ∀ p : Nat.Primes, ∃ a : ℂ, heckeTCuspLevelOne k p.val f = a • f)

include h in
/-- **The local Rankin–Selberg identity at level one, formally.** Let `f ≠ 0` be a level-one
eigenform of every `Tₚ` with unitary coefficients `λ = f.unitaryHeckeCoeff`, and let `α`, `β` be
unitary Satake parameters at the prime `p`: `α + β = λ(p)` and `α β = 1`. Then
`(1 - α² X)(1 - X)(1 - β² X) ∑ₙ λ(pⁿ)² Xⁿ = 1 + X`. -/
theorem mk_unitaryHeckeCoeff_prime_pow_sq_mul_symPowerEulerPolynomial_two (hf : f ≠ 0) {p : ℕ}
    (hp : p.Prime) {α β : ℂ} (hsum : α + β = f.unitaryHeckeCoeff p) (hprod : α * β = 1) :
    PowerSeries.mk (fun n ↦ f.unitaryHeckeCoeff (p ^ n) ^ 2) *
        (symPowerEulerPolynomial 2 α β : PowerSeries ℂ) =
      1 + PowerSeries.X := by
  simpa using (f.isHeckeEigensequence_unitaryHeckeCoeff h hf)
    |>.mk_apply_prime_pow_sq_mul_symPowerEulerPolynomial_two hp hsum hprod

include h in
/-- **The local Rankin–Selberg identity at level one.** Let `f ≠ 0` be a level-one eigenform of
every `Tₚ` with unitary coefficients `λ = f.unitaryHeckeCoeff`, and let `α`, `β` be unitary Satake
parameters at the prime `p`: `α + β = λ(p)` and `α β = 1`. For `Re s > 1`, with `x = p^(-s)`,
`(1 - α² x)(1 - x)(1 - β² x) ∑ₙ λ(pⁿ)² xⁿ = 1 + x`. -/
theorem symPowerEulerFactor_two_mul_tsum_unitaryHeckeCoeff_prime_pow_sq (hf : f ≠ 0) {p : ℕ}
    (hp : p.Prime) {α β : ℂ} (hsum : α + β = f.unitaryHeckeCoeff p) (hprod : α * β = 1) {s : ℂ}
    (hs : 1 < s.re) :
    symPowerEulerFactor 2 α β ((p : ℂ) ^ (-s)) *
        ∑' n, f.unitaryHeckeCoeff (p ^ n) ^ 2 * ((p : ℂ) ^ (-s)) ^ n =
      1 + (p : ℂ) ^ (-s) := by
  have hsummable := ((f.LSeriesSummable_unitaryHeckeCoeff_sq hs).norm.comp_injective
    (Nat.pow_right_injective hp.two_le))
  simp only [Function.comp_def, TauCeti.LSeries.term_pow _ hp.ne_zero] at hsummable
  simpa using (f.isHeckeEigensequence_unitaryHeckeCoeff h hf)
    |>.symPowerEulerFactor_two_mul_tsum_apply_prime_pow_sq hp hsum hprod hsummable

include h in
/-- **The Euler product of the Rankin–Selberg `L`-series at level one.** Let `f ≠ 0` be a level-one
eigenform of every `Tₚ` with unitary coefficients `λ = f.unitaryHeckeCoeff`, and for every prime
`p` let `α p`, `β p` be unitary Satake parameters: `α p + β p = λ(p)` and `α p * β p = 1`. For
`Re s > 1`,
`∑ₙ λ(n)² n^(-s) = ∏ₚ (1 + p^(-s)) / ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))`. -/
theorem LSeries_unitaryHeckeCoeff_sq_eulerProduct_hasProd (hf : f ≠ 0) (α β : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → α p + β p = f.unitaryHeckeCoeff p ∧ α p * β p = 1) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        (1 + (p : ℂ) ^ (-s)) / symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)))
      (LSeries (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s) := by
  simpa using (f.isHeckeEigensequence_unitaryHeckeCoeff h hf).LSeries_sq_eulerProduct_hasProd hαβ
    (f.LSeriesSummable_unitaryHeckeCoeff_sq hs)

include h in
/-- **The adjoint Euler product at level one.** Under the hypotheses of
`CuspForm.LSeries_unitaryHeckeCoeff_sq_eulerProduct_hasProd`, the Euler product
`∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹` of the finite adjoint function converges
for `Re s > 1`, to `ζ(2 s) / ζ(s) · ∑ₙ λ(n)² n^(-s)`. -/
theorem hasProd_inv_symPowerEulerFactor_two_unitaryHeckeCoeff (hf : f ≠ 0) (α β : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → α p + β p = f.unitaryHeckeCoeff p ∧ α p * β p = 1) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)))⁻¹)
      (riemannZeta (2 * s) / riemannZeta s * LSeries (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s) :=
  (f.isHeckeEigensequence_unitaryHeckeCoeff h hf).hasProd_inv_symPowerEulerFactor_two hαβ hs
    (f.LSeriesSummable_unitaryHeckeCoeff_sq hs)

include h in
/-- **The Rankin–Selberg identity at level one, for `Re s > 1`.** Under the hypotheses of
`CuspForm.LSeries_unitaryHeckeCoeff_sq_eulerProduct_hasProd`,
`∑ₙ λ(n)² n^(-s) = ζ(s) A₁(s) / ζ(2 s)`, where
`A₁(s) = ∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹` is the Euler product of the finite
adjoint function. -/
theorem LSeries_unitaryHeckeCoeff_sq_eq_riemannZeta_mul_tprod_div (hf : f ≠ 0) (α β : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → α p + β p = f.unitaryHeckeCoeff p ∧ α p * β p = 1) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s =
      riemannZeta s *
          (∏' p : Nat.Primes, (symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)))⁻¹) /
        riemannZeta (2 * s) :=
  (f.isHeckeEigensequence_unitaryHeckeCoeff h hf).LSeries_sq_eq_riemannZeta_mul_tprod_div hαβ hs
    (f.LSeriesSummable_unitaryHeckeCoeff_sq hs)

/-! ### The limit of the adjoint Euler product at `s = 1` -/

include h in
/-- **The Rankin–Selberg `L`-series at a real point.** Since the unitary coefficients are real
(`CuspForm.conj_unitaryHeckeCoeff`), at real `s` the `L`-series `∑ λ(n)² n^(-s)` is the real
series `∑ |λ(n)|² / n^s`. -/
theorem LSeries_unitaryHeckeCoeff_sq_ofReal_eq_tsum (s : ℝ) :
    LSeries (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s =
      ((∑' n : ℕ, ‖f.unitaryHeckeCoeff n‖ ^ 2 / (n : ℝ) ^ s : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  congr 1 with n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hre : ((f.unitaryHeckeCoeff n).re : ℂ) = f.unitaryHeckeCoeff n :=
    Complex.conj_eq_iff_re.mp (f.conj_unitaryHeckeCoeff h n)
  rw [LSeries.term_of_ne_zero hn, ← hre, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_cpow (Nat.cast_nonneg n),
    Complex.ofReal_natCast]

include h in
/-- **The limit of the adjoint Euler product at `s = 1`.** Let `f ≠ 0` be a level-one eigenform
of every `Tₚ` with unitary coefficients `λ = f.unitaryHeckeCoeff`, and for every prime `p` let
`α p`, `β p` be unitary Satake parameters: `α p + β p = λ(p)` and `α p * β p = 1`. Then, as real
`s → 1⁺`, the Euler product
`A₁(s) = ∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹` of the finite adjoint function
tends to
$$\frac{\pi}{2} \cdot \frac{(4\pi)^k}{\Gamma(k)\, |a(1)|^2}\,
  \operatorname{Re}\langle f, f \rangle_{\mathcal D}.$$
By `∑ λ(n)² n^(-s) = ζ(s) A₁(s) / ζ(2 s)`, this is the residue of the Rankin–Selberg series
(`CuspForm.tendsto_sub_one_mul_tsum_norm_sq_unitaryHeckeCoeff_div_rpow`) times `ζ(2) = π² / 6`,
since `ζ` has residue one at `s = 1`. -/
theorem tendsto_tprod_inv_symPowerEulerFactor_two_unitaryHeckeCoeff (hf : f ≠ 0)
    (α β : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → α p + β p = f.unitaryHeckeCoeff p ∧ α p * β p = 1) :
    Tendsto (fun s : ℝ ↦
        ∏' p : Nat.Primes, (symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-(s : ℂ))))⁻¹)
      (𝓝[>] 1)
      (𝓝 ((π / 2 * (peterssonInnerFd f f).re /
        (Real.Gamma k / (4 * π) ^ (k : ℝ) * ‖(qExpansion 1 f).coeff 1‖ ^ 2) : ℝ) : ℂ)) := by
  -- `(s - 1) ∑ λ(n)² n^(-s)` tends to the residue of the Rankin–Selberg series.
  have hRS := (Complex.continuous_ofReal.tendsto _).comp
    f.tendsto_sub_one_mul_tsum_norm_sq_unitaryHeckeCoeff_div_rpow
  -- `ζ(2 s) → ζ(2) = π² / 6`.
  have hζ₂ : Tendsto (fun s : ℝ ↦ riemannZeta (2 * s)) (𝓝[>] 1) (𝓝 (π ^ 2 / 6 : ℂ)) := by
    rw [← riemannZeta_two]
    have hc : ContinuousAt (fun s : ℝ ↦ riemannZeta (2 * s)) 1 := by
      refine ContinuousAt.comp (g := riemannZeta) ?_ (by fun_prop)
      simpa using (differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)).continuousAt
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  -- `A₁(s) = ζ(2 s) ((s - 1) ∑ λ(n)² n^(-s)) / ((s - 1) ζ(s))`.
  have key := (hζ₂.mul hRS).div tendsto_sub_one_mul_riemannZeta_nhdsGT one_ne_zero
  rw [show ((π / 2 * (peterssonInnerFd f f).re /
        (Real.Gamma k / (4 * π) ^ (k : ℝ) * ‖(qExpansion 1 f).coeff 1‖ ^ 2) : ℝ) : ℂ) =
      π ^ 2 / 6 * ((3 / π * (peterssonInnerFd f f).re /
        (Real.Gamma k / (4 * π) ^ (k : ℝ) * ‖(qExpansion 1 f).coeff 1‖ ^ 2) : ℝ) : ℂ) / 1 by
    push_cast
    field_simp
    ring]
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have hζ := riemannZeta_ne_zero_of_one_lt_re hs'
  have hζ₂ := riemannZeta_ne_zero_of_one_lt_re (s := 2 * s) (by simp; linarith)
  have hs₁ : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs.ne')
  simp only [Pi.div_apply, Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, ← f.LSeries_unitaryHeckeCoeff_sq_ofReal_eq_tsum h,
    f.LSeries_unitaryHeckeCoeff_sq_eq_riemannZeta_mul_tprod_div h hf α β hαβ hs']
  field_simp

include h in
/-- **The Rankin–Selberg formula for the adjoint Euler product.** Let `f` be a level-one eigenform
of every `Tₚ` with first coefficient `a(1)` and unitary coefficients `λ = f.unitaryHeckeCoeff`, and
for every prime `p` let `α p + β p = λ(p)` and `α p * β p = 1`. Then, as real `s → 1⁺`,
$$|a(1)|^2 \frac{\Gamma(k)}{(4\pi)^k} A_1(s) \to \frac{\pi}{2}
  \operatorname{Re}\langle f, f \rangle_{\mathcal D},$$
where `A₁(s) = ∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹`. The constant `π / 2` is
`(3 / π) ζ(2)`, the residue of the Rankin–Selberg integral times `ζ(2)`. For `f = 0` both sides
are zero. -/
theorem tendsto_mul_tprod_inv_symPowerEulerFactor_two_unitaryHeckeCoeff (α β : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → α p + β p = f.unitaryHeckeCoeff p ∧ α p * β p = 1) :
    Tendsto (fun s : ℝ ↦
        ((‖(qExpansion 1 f).coeff 1‖ ^ 2 * Real.Gamma k / (4 * π) ^ (k : ℝ) : ℝ) : ℂ) *
          ∏' p : Nat.Primes, (symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-(s : ℂ))))⁻¹)
      (𝓝[>] 1) (𝓝 ((π / 2 * (peterssonInnerFd f f).re : ℝ) : ℂ)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · -- Both sides vanish.
    simp [qExpansion_zero]
  have h1 := f.qExpansion_coeff_one_ne_zero_of_forall_prime_heckeTCuspLevelOne h hf
  have hk := Real.Gamma_pos_of_pos (weight_pos_of_ne_zero hf)
  convert (f.tendsto_tprod_inv_symPowerEulerFactor_two_unitaryHeckeCoeff h hf α β hαβ).const_mul
    ((‖(qExpansion 1 f).coeff 1‖ ^ 2 * Real.Gamma k / (4 * π) ^ (k : ℝ) : ℝ) : ℂ) using 2
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp

include h in
/-- **Positivity of the adjoint Euler product at `s = 1`.** Under the hypotheses of
`CuspForm.tendsto_tprod_inv_symPowerEulerFactor_two_unitaryHeckeCoeff`, as real `s → 1⁺` the Euler
product `A₁(s) = ∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹` tends to a positive real
number. -/
theorem exists_pos_tendsto_tprod_inv_symPowerEulerFactor_two_unitaryHeckeCoeff (hf : f ≠ 0)
    (α β : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → α p + β p = f.unitaryHeckeCoeff p ∧ α p * β p = 1) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun s : ℝ ↦
        ∏' p : Nat.Primes, (symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-(s : ℂ))))⁻¹)
      (𝓝[>] 1) (𝓝 (L : ℂ)) := by
  refine ⟨_, ?_, f.tendsto_tprod_inv_symPowerEulerFactor_two_unitaryHeckeCoeff h hf α β hαβ⟩
  have h1 := f.qExpansion_coeff_one_ne_zero_of_forall_prime_heckeTCuspLevelOne h hf
  have hk := Real.Gamma_pos_of_pos (weight_pos_of_ne_zero hf)
  have := peterssonInnerFd_self_re_pos hf
  positivity

end CuspForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.UnitaryCoefficients
public import TauCeti.NumberTheory.ModularForms.Petersson.RankinSelberg
public import TauCeti.NumberTheory.EulerProduct.RankinSelberg
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import TauCeti.NumberTheory.LSeries.EulerProduct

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
Satake parameters `α + β = λ(p)` and `α β = 1`, the generating function
`TauCeti.mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two` of the squares gives the local identity
$$(1 - \alpha^2 x)(1 - x)(1 - \beta^2 x) \sum_{j \ge 0} \lambda(p^j)^2 x^j = 1 + x.$$
Since `1 + x = (1 - x²) / (1 - x)`, for `Re s > 1` the Euler product
`A₁(s) = ∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹` of the finite adjoint function
converges, and
$$\sum_{n \ge 1} \frac{\lambda(n)^2}{n^s} = \frac{\zeta(s) A_1(s)}{\zeta(2s)}.$$
The local series converge by the convergence of the Rankin–Selberg series, without a bound on
the Satake parameters.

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
* `CuspForm.LSeries_unitaryHeckeCoeff_sq_hasProd`: the Euler product of `∑ λ(n)² n^(-s)`.
* `CuspForm.hasProd_inv_symPowerEulerFactor_two_unitaryHeckeCoeff` and
  `CuspForm.LSeries_unitaryHeckeCoeff_sq_eq_riemannZeta_mul_tprod_div`: convergence of the adjoint
  Euler product and `∑ λ(n)² n^(-s) = ζ(s) A₁(s) / ζ(2 s)`.

## References

* D. Bump, *Automorphic Forms and Representations* (1997), §1.6.
* H. Iwaniec, *Spectral Methods of Automorphic Forms* (2002), Chapter 3.
* R. Holowinsky and K. Soundararajan, *Mass equidistribution for Hecke eigenforms*, Ann. of Math.
  **172** (2010), §2, (2.1)–(2.2).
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
  have key := mk_lucasU_succ_sq_mul_symPowerEulerPolynomial_two α β
  rw [hsum, hprod, map_one, one_mul] at key
  simpa only [f.unitaryHeckeCoeff_prime_pow h hf hp] using key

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
  have key := symPowerEulerFactor_two_mul_tsum_lucasU_succ_sq (α := α) (β := β)
    (x := (p : ℂ) ^ (-s))
  simp only [hsum, hprod, ← f.unitaryHeckeCoeff_prime_pow h hf hp, one_mul] at key
  exact key hsummable

/-- For `Re s > 0` and a prime `p`, the point `x = p^(-s)` lies in the open unit disc, so that
`1 - x` and `1 + x` are nonzero. -/
private theorem one_sub_ne_zero_and_one_add_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-s) ≠ 0 ∧ 1 + (p : ℂ) ^ (-s) ≠ 0 := by
  have hx : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)
  constructor <;> intro h
  · rw [← eq_of_sub_eq_zero h, norm_one] at hx
    exact lt_irrefl _ hx
  · rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hx
    exact lt_irrefl _ hx

include h in
/-- **The Euler product of the Rankin–Selberg `L`-series at level one.** Let `f ≠ 0` be a level-one
eigenform of every `Tₚ` with unitary coefficients `λ = f.unitaryHeckeCoeff`, and for every prime
`p` let `α p`, `β p` be unitary Satake parameters: `α p + β p = λ(p)` and `α p * β p = 1`. For
`Re s > 1`,
`∑ₙ λ(n)² n^(-s) = ∏ₚ (1 + p^(-s)) / ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))`. -/
theorem LSeries_unitaryHeckeCoeff_sq_hasProd (hf : f ≠ 0) (α β : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → α p + β p = f.unitaryHeckeCoeff p ∧ α p * β p = 1) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦
        (1 + (p : ℂ) ^ (-s)) / symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)))
      (LSeries (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s) := by
  have ha := f.isHeckeEigensequence_unitaryHeckeCoeff h hf
  have hL := f.LSeriesSummable_unitaryHeckeCoeff_sq hs
  have hlocal (p : Nat.Primes) : ∑' e : ℕ, LSeries.term (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s
      (p ^ e) = (1 + (p : ℂ) ^ (-s)) / symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)) := by
    have key := f.symPowerEulerFactor_two_mul_tsum_unitaryHeckeCoeff_prime_pow_sq h hf p.prop
      (hαβ p p.prop).1 (hαβ p p.prop).2 hs
    have hx := (one_sub_ne_zero_and_one_add_ne_zero p.prop (zero_lt_one.trans hs)).2
    rw [eq_div_iff_mul_eq (left_ne_zero_of_mul (key ▸ hx)), mul_comm, ← key]
    simp only [TauCeti.LSeries.term_pow _ p.prop.ne_zero]
  have H := EulerProduct.eulerProduct_hasProd
    (f := LSeries.term (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s) (by simp [ha.apply_one])
    (TauCeti.LSeries.term_mul_of_coprime fun _ _ hmn ↦ by
      rw [ha.apply_mul_of_coprime hmn, mul_pow])
    hL.norm (LSeries.term_zero _ s)
  rwa [funext hlocal] at H

include h in
/-- **The adjoint Euler product at level one.** Under the hypotheses of
`CuspForm.LSeries_unitaryHeckeCoeff_sq_hasProd`, the Euler product
`∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹` of the finite adjoint function converges
for `Re s > 1`, to `ζ(2 s) / ζ(s) · ∑ₙ λ(n)² n^(-s)`. -/
theorem hasProd_inv_symPowerEulerFactor_two_unitaryHeckeCoeff (hf : f ≠ 0) (α β : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → α p + β p = f.unitaryHeckeCoeff p ∧ α p * β p = 1) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)))⁻¹)
      (riemannZeta (2 * s) / riemannZeta s * LSeries (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s) := by
  have hs₂ : 1 < (2 * s).re := by
    rw [show (2 * s).re = 2 * s.re by simp]
    linarith
  have H := ((riemannZeta_eulerProduct_hasProd hs₂).div₀ (riemannZeta_eulerProduct_hasProd hs)
    (riemannZeta_ne_zero_of_one_lt_re hs)).mul
      (f.LSeries_unitaryHeckeCoeff_sq_hasProd h hf α β hαβ hs)
  convert H using 1
  funext p
  obtain ⟨h₁, h₂⟩ := one_sub_ne_zero_and_one_add_ne_zero p.prop (zero_lt_one.trans hs)
  rw [neg_mul_eq_mul_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_nat_mul]
  generalize (p : ℂ) ^ (-s) = x at h₁ h₂ ⊢
  have h₃ : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    exact mul_ne_zero h₁ h₂
  by_cases hF : symPowerEulerFactor 2 (α p) (β p) x = 0
  · simp [hF]
  field_simp
  ring

include h in
/-- **The Rankin–Selberg identity at level one, for `Re s > 1`.** Under the hypotheses of
`CuspForm.LSeries_unitaryHeckeCoeff_sq_hasProd`,
`∑ₙ λ(n)² n^(-s) = ζ(s) A₁(s) / ζ(2 s)`, where
`A₁(s) = ∏ₚ ((1 - α_p² p^(-s))(1 - p^(-s))(1 - β_p² p^(-s)))⁻¹` is the Euler product of the finite
adjoint function. -/
theorem LSeries_unitaryHeckeCoeff_sq_eq_riemannZeta_mul_tprod_div (hf : f ≠ 0) (α β : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → α p + β p = f.unitaryHeckeCoeff p ∧ α p * β p = 1) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n ↦ f.unitaryHeckeCoeff n ^ 2) s =
      riemannZeta s *
          (∏' p : Nat.Primes, (symPowerEulerFactor 2 (α p) (β p) ((p : ℂ) ^ (-s)))⁻¹) /
        riemannZeta (2 * s) := by
  have hs₂ : 1 < (2 * s).re := by
    rw [show (2 * s).re = 2 * s.re by simp]
    linarith
  rw [(f.hasProd_inv_symPowerEulerFactor_two_unitaryHeckeCoeff h hf α β hαβ hs).tprod_eq]
  field_simp [riemannZeta_ne_zero_of_one_lt_re hs, riemannZeta_ne_zero_of_one_lt_re hs₂]

end CuspForm

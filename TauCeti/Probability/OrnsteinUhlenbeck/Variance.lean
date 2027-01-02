/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.StdGaussian
public import TauCeti.Probability.OrnsteinUhlenbeck.Hermite
import TauCeti.Probability.OrnsteinUhlenbeck.Mehler

/-!
# Decay of variance along the Ornstein–Uhlenbeck semigroup

For `f` square integrable under the standard Gaussian law `γ` on `EuclideanSpace ℝ ι`, write
`c_α = ∫ H_α f dγ` for its Hermite coefficients, where `H_α` is the multivariate Hermite polynomial
`TauCeti.Probability.hermiteProd α`. The normalized products `H_α / √(α!)` form a Hilbert basis of
`L²(γ)` (`TauCeti.stdGaussianHermiteBasis`), so Parseval's identity gives

  `∫ f² dγ = ∑_α c_α² / α!` and `Var_γ(f) = ∑_(α ≠ 0) c_α² / α!`,

the term `α = 0` being the square of the mean. The semigroup `P_t`, `t ≥ 0`, is symmetric on
`L²(γ)` and has `H_α` as an eigenfunction with eigenvalue `e^(-|α| t)`, so it multiplies `c_α` by
`e^(-|α| t)`. Every term of the variance with `α ≠ 0` therefore shrinks by at least `e^(-2t)`:

  `Var_γ(P_t f) ≤ e^(-2t) Var_γ(f)`.

This is the spectral-gap form of the Gaussian Poincaré inequality for the semigroup. The constant
is attained by linear functions, whose only nonzero coefficients have `|α| = 1`.

Both hypotheses are needed. For `t < 0` the semigroup is the dilation `f ↦ f (e^(-t) • ·)`, which
increases the variance of `x ↦ (x i)²`. Without square integrability the variance is Mathlib's junk
value `0`: for `f x = exp ((x i)² / 4)` it vanishes, while `P_1 f` is square integrable with
positive variance.

## Main statements

* `TauCeti.Probability.coeFn_stdGaussianHermiteBasis_eq_hermiteProd`: the vectors of the Hermite
  basis of `L²(γ)` are almost everywhere `H_α / √(α!)`.
* `TauCeti.Probability.hasSum_sq_integral_hermiteProd_mul`: Parseval's identity
  `∫ f² dγ = ∑_α c_α² / α!`.
* `TauCeti.Probability.hasSum_variance_stdGaussian`: `Var_γ(f) = ∑_(α ≠ 0) c_α² / α!`.
* `TauCeti.Probability.integral_hermiteProd_mul_ouSemigroup`: for `t ≥ 0`, the Hermite
  coefficients of `P_t f` are `e^(-|α| t) c_α`.
* `TauCeti.Probability.hasSum_variance_ouSemigroup`: for `t ≥ 0`,
  `Var_γ(P_t f) = ∑_(α ≠ 0) e^(-2|α| t) c_α² / α!`.
* `TauCeti.Probability.variance_ouSemigroup_le`: for `t ≥ 0`,
  `Var_γ(P_t f) ≤ e^(-2t) Var_γ(f)`.
* `TauCeti.Probability.variance_ouSemigroup_eq_zero_iff`: for `t ≥ 0`, `Var_γ(P_t f)` vanishes
  only if `Var_γ(f)` does.
* `TauCeti.Probability.variance_ouSemigroup_inner`: equality for linear functions, at every time.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Theorem 2.18 and Corollary 2.27.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  Propositions 11.33 and 11.37.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- **The Hermite basis vectors are the normalized Hermite products**: the `α`-th vector of
`TauCeti.stdGaussianHermiteBasis` is almost everywhere `H_α / √(α!)`, where `H_α` is
`TauCeti.Probability.hermiteProd α`, the eigenfunction of the Ornstein–Uhlenbeck semigroup. -/
theorem coeFn_stdGaussianHermiteBasis_eq_hermiteProd (𝕜 : Type*) [RCLike 𝕜] (α : ι → ℕ) :
    ⇑(stdGaussianHermiteBasis 𝕜 ι α) =ᵐ[stdGaussian (EuclideanSpace ℝ ι)]
      fun x ↦ algebraMap ℝ 𝕜 (hermiteProd α x / √(∏ i, ((α i).factorial : ℝ))) := by
  filter_upwards [coeFn_stdGaussianHermiteBasis 𝕜 ι α] with x hx
  rw [hx, hermiteProd_def, Real.sqrt_prod _ fun i _ ↦ by positivity, ← Finset.prod_div_distrib,
    map_prod]

/-- The coefficient of an `L²(γ)` class on the `α`-th Hermite basis vector is the Hermite
coefficient `∫ H_α f dγ` divided by `√(α!)`. -/
private theorem inner_stdGaussianHermiteBasis_toLp {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) (α : ι → ℕ) :
    ⟪stdGaussianHermiteBasis ℝ ι α, hf.toLp f⟫ =
      (∫ x, hermiteProd α x * f x ∂stdGaussian (EuclideanSpace ℝ ι)) /
        √(∏ i, ((α i).factorial : ℝ)) := by
  rw [L2.inner_def, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_stdGaussianHermiteBasis_eq_hermiteProd ℝ α, hf.coeFn_toLp] with x h1 h2
  rw [RCLike.inner_apply, conj_trivial, h1, h2, Algebra.algebraMap_self, RingHom.id_apply,
    mul_comm, mul_div_right_comm]

/-- **Parseval's identity for the Hermite expansion**: for `f` square integrable under the
standard Gaussian law, `∫ f² dγ` is the sum over all multi-indices `α` of
`(∫ H_α f dγ)² / α!`. -/
theorem hasSum_sq_integral_hermiteProd_mul {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    HasSum (fun α : ι → ℕ ↦ (∫ x, hermiteProd α x * f x ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 /
      ∏ i, ((α i).factorial : ℝ)) (∫ x, f x ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  have h := (stdGaussianHermiteBasis ℝ ι).hasSum_inner_mul_inner (hf.toLp f) (hf.toLp f)
  convert h using 1
  · funext α
    rw [real_inner_comm, inner_stdGaussianHermiteBasis_toLp hf, ← sq, div_pow,
      Real.sq_sqrt (by positivity)]
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, sq]

/-- **The variance in the Hermite expansion**: for `f` square integrable under the standard
Gaussian law, `Var_γ(f)` is the sum over the nonzero multi-indices `α` of `(∫ H_α f dγ)² / α!`. -/
theorem hasSum_variance_stdGaussian {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    HasSum (fun α : ι → ℕ ↦ if α = 0 then 0 else
      (∫ x, hermiteProd α x * f x ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 /
        ∏ i, ((α i).factorial : ℝ)) (variance f (stdGaussian (EuclideanSpace ℝ ι))) := by
  -- Removing the term `α = 0`, the square of the mean, from Parseval's identity.
  convert (hasSum_sq_integral_hermiteProd_mul hf).update 0 0 using 1
  · funext α
    rw [Function.update_apply]
  · simp [variance_eq_sub hf, neg_add_eq_sub]

/-- For `t ≥ 0` the Ornstein–Uhlenbeck semigroup multiplies the Hermite coefficient
`∫ H_α f dγ` of a square-integrable `f` by `e^(-|α| t)`. -/
theorem integral_hermiteProd_mul_ouSemigroup {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) (α : ι → ℕ) :
    ∫ x, hermiteProd α x * ouSemigroup t f x ∂stdGaussian (EuclideanSpace ℝ ι) =
      Real.exp (-(∑ i, (α i : ℝ)) * t) *
        ∫ x, hermiteProd α x * f x ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [integral_mul_ouSemigroup_comm ht (memLp_hermiteProd α ENNReal.ofNat_ne_top) hf,
    ← integral_const_mul]
  simp_rw [ouSemigroup_hermiteProd ht]
  congr 1 with x
  ring

/-- **The variance of `P_t f` in the Hermite expansion**: for `t ≥ 0` and `f` square integrable
under the standard Gaussian law, `Var_γ(P_t f)` is the sum over the nonzero multi-indices `α` of
`e^(-2|α| t) (∫ H_α f dγ)² / α!`. -/
theorem hasSum_variance_ouSemigroup {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    HasSum (fun α : ι → ℕ ↦ if α = 0 then 0 else
      Real.exp (-2 * (∑ i, (α i : ℝ)) * t) *
        ((∫ x, hermiteProd α x * f x ∂stdGaussian (EuclideanSpace ℝ ι)) ^ 2 /
          ∏ i, ((α i).factorial : ℝ)))
      (variance (ouSemigroup t f) (stdGaussian (EuclideanSpace ℝ ι))) := by
  convert hasSum_variance_stdGaussian (memLp_ouSemigroup ht one_le_two hf) using 3 with α
  rw [integral_hermiteProd_mul_ouSemigroup ht hf, mul_pow, ← Real.exp_natCast_mul, mul_div_assoc]
  congr 2
  ring

/-- **Decay of variance along the Ornstein–Uhlenbeck semigroup**: for `t ≥ 0` and `f` square
integrable under the standard Gaussian law `γ`, `Var_γ(P_t f) ≤ e^(-2t) Var_γ(f)`. Equality
holds for linear functions (`TauCeti.Probability.variance_ouSemigroup_inner`). -/
theorem variance_ouSemigroup_le {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    variance (ouSemigroup t f) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      Real.exp (-2 * t) * variance f (stdGaussian (EuclideanSpace ℝ ι)) := by
  refine hasSum_le (fun α ↦ ?_) (hasSum_variance_ouSemigroup ht hf)
    ((hasSum_variance_stdGaussian hf).mul_left _)
  split_ifs with hα
  · simp
  -- A nonzero multi-index has total degree at least `1`.
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hα
  have hdeg : (1 : ℝ) ≤ ∑ j, (α j : ℝ) :=
    (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hi)).trans
      (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (α j)) (Finset.mem_univ i))
  gcongr
  nlinarith

/-- For `t ≥ 0` and `f` square integrable under the standard Gaussian law, `P_t f` has variance
zero only if `f` does: a function that is not almost everywhere constant does not become almost
everywhere constant in finite time. -/
theorem variance_ouSemigroup_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : MemLp f 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    variance (ouSemigroup t f) (stdGaussian (EuclideanSpace ℝ ι)) = 0 ↔
      variance f (stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_antisymm ?_ (variance_nonneg _ _)⟩
  · have hP := hasSum_variance_ouSemigroup ht hf
    rw [h, hasSum_zero_iff_of_nonneg fun α ↦ by split_ifs <;> positivity] at hP
    refine (hasSum_variance_stdGaussian hf).unique ?_
    convert hasSum_zero with α
    have hα := congrFun hP α
    dsimp only [Pi.zero_apply] at hα
    split_ifs at hα ⊢ with h0
    · rfl
    · exact (mul_eq_zero.1 hα).resolve_left (Real.exp_pos _).ne'
  · simpa [h] using variance_ouSemigroup_le ht hf

/-- **Equality for linear functions**: for every real `t`, the Ornstein–Uhlenbeck semigroup
multiplies the variance of `x ↦ ⟪v, x⟫` under the standard Gaussian law by exactly `e^(-2t)`, so
the constant of `TauCeti.Probability.variance_ouSemigroup_le` cannot be lowered. -/
theorem variance_ouSemigroup_inner (t : ℝ) (v : EuclideanSpace ℝ ι) :
    variance (ouSemigroup t fun y ↦ ⟪v, y⟫) (stdGaussian (EuclideanSpace ℝ ι)) =
      Real.exp (-2 * t) * variance (fun y ↦ ⟪v, y⟫) (stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [show ouSemigroup t (fun y ↦ ⟪v, y⟫) = fun y ↦ Real.exp (-t) * ⟪v, y⟫ from
    funext (ouSemigroup_inner t v), variance_const_mul, ← Real.exp_natCast_mul]
  congr 2
  ring

end TauCeti.Probability

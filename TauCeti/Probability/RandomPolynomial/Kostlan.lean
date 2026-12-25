/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Calculus.ContDiff.MultiIndexMonomial
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy.Chart
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The covariance kernel of Kostlan polynomials

A Kostlan polynomial of degree `d` in `m` variables is `X t = ∑ⱼ aⱼ tʲ`, the sum running over
the multi-indices `j` with `|j| = j₁ + ⋯ + jₘ ≤ d`, with independent centred Gaussian coefficients
`aⱼ` of variance the multinomial coefficient `d! / (j₁! ⋯ jₘ! (d - |j|)!)`. By the multinomial
theorem its covariance kernel is `E X(s) X(t) = (1 + ⟨s, t⟩)^d`, which is invariant under the
orthogonal group. The multi-indices of degree at most `d` form the finite type
`TauCeti.MultiIndex m d`, and `tʲ` is `TauCeti.MultiIndex.monomial j t`. This file computes that
kernel and the covariances of the value and the gradient of `X` at a point, which are what the
Kac–Rice formula needs for systems of Kostlan polynomials (the Shub–Smale theorem).

At a point `t`, write `q = (1 + ‖t‖²)^d` for the variance of `X t`. The covariance of the
gradient conditioned on the value, `E ∇X ∇Xᵀ - E (X ∇X) E (X ∇X)ᵀ / q`, is
`q d M(t)` with `M(t) = ((1 + ‖t‖²) I - t tᵀ) / (1 + ‖t‖²)²`, the Fubini–Study metric of real
projective space in the affine chart `t ↦ [1 : t]`, `TauCeti.fubiniStudyMetric t`. This matrix is
positive definite with determinant `(1 + ‖t‖²)^{-(m+1)}`.

## Main definitions

* `TauCeti.kostlanWeight j`: the multinomial coefficient of `j₁, …, jₘ, d - |j|`.

## Main results

* `TauCeti.kostlanWeight_eq_factorial_div`: `wⱼ = d! / ((d - |j|)! j₁! ⋯ jₘ!)`.
* `TauCeti.sum_multinomial_mul_prod_pow`: the multinomial theorem
  `∑ⱼ wⱼ xʲ = (1 + x₁ + ⋯ + xₘ)^d` in this indexing, in any commutative semiring, and
  `TauCeti.sum_kostlanWeight_mul_prod_pow`, its real form with the Kostlan weights.
* `TauCeti.sum_kostlanWeight_mul_monomial_mul_monomial`: `∑ⱼ wⱼ sʲ tʲ = (1 + ⟨s, t⟩)^d`.
* `TauCeti.sum_kostlanWeight_mul_monomial_mul_fderiv` and
  `TauCeti.sum_kostlanWeight_mul_fderiv_mul_fderiv`: the first and mixed second derivatives of
  the kernel, as sums over the monomials.
* `TauCeti.sum_kostlanWeight_mul_fderiv_mul_fderiv_sub_div`: the conditional covariance of the
  gradient is `q d M(t)`.
* `TauCeti.covariance_sum_mul_monomial`: a random polynomial with coefficient law
  `N(μ, diag w)` has covariance `(1 + ⟨s, t⟩)^d`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer.
  Math. Soc. 32 (1995), §7.2.
* J.-M. Azaïs and M. Wschebor, *On the roots of a random system of equations. The theorem of
  Shub and Smale and some extensions*, Found. Comput. Math. 5 (2005), Theorem 3 and §5.1.
-/

public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace TauCeti

/-- The Kostlan weight of a multi-index `j` of degree at most `d`: the multinomial coefficient
`d! / (j₁! ⋯ jₘ! (d - |j|)!)` of the `m + 1` numbers `d - |j|, j₁, …, jₘ`. It is the variance of
the coefficient of `tʲ` in a Kostlan polynomial of degree `d`. -/
def kostlanWeight {m d : ℕ} (j : MultiIndex m d) : ℝ :=
  Nat.multinomial Finset.univ (Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ))

/-- The Kostlan weight of `j` is the multinomial coefficient of `d - |j|, j₁, …, jₘ`. -/
theorem kostlanWeight_def {m d : ℕ} (j : MultiIndex m d) :
    kostlanWeight j =
      Nat.multinomial Finset.univ (Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ)) :=
  (rfl)

/-- Kostlan weights are positive. -/
theorem kostlanWeight_pos {m d : ℕ} (j : MultiIndex m d) : 0 < kostlanWeight j := by
  rw [kostlanWeight_def]
  exact_mod_cast Nat.multinomial_pos _ _

private theorem sum_option_elim'_eq {m d : ℕ} (j : MultiIndex m d) :
    ∑ i : Option (Fin m), (Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ)) i = d := by
  rw [Fintype.sum_option]
  simp only [Option.elim'_none, Option.elim'_some]
  have := j.property
  omega

/-- The factorial form of the Kostlan weight: `wⱼ = d! / ((d - |j|)! j₁! ⋯ jₘ!)`. -/
theorem kostlanWeight_eq_factorial_div {m d : ℕ} (j : MultiIndex m d) :
    kostlanWeight j = (d.factorial : ℝ) /
      ((d - ∑ k, (j.val k : ℕ)).factorial * ∏ k, (j.val k : ℕ).factorial) := by
  have h := Nat.multinomial_spec (univ : Finset (Option (Fin m)))
    (Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ))
  rw [sum_option_elim'_eq, Fintype.prod_option] at h
  simp only [Option.elim'_none, Option.elim'_some] at h
  rw [eq_div_iff (by positivity), kostlanWeight_def, mul_comm]
  exact_mod_cast h

/-- **The multinomial theorem** indexed by multi-indices of degree at most `d`, in a commutative
semiring: with `wⱼ` the multinomial coefficient of `d - |j|, j₁, …, jₘ`,
`∑ⱼ wⱼ x₁ ^ j₁ ⋯ xₘ ^ jₘ = (1 + x₁ + ⋯ + xₘ)^d`. -/
theorem sum_multinomial_mul_prod_pow {R : Type*} [CommSemiring R] {m d : ℕ} (x : Fin m → R) :
    ∑ j : MultiIndex m d,
      (Nat.multinomial univ (Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ)) : R) *
        ∏ k, x k ^ (j.val k : ℕ) = (1 + ∑ k, x k) ^ d := by
  have h1 : 1 + ∑ k, x k = ∑ i : Option (Fin m), Option.elim' 1 x i := by
    rw [Fintype.sum_option]; rfl
  rw [h1, Finset.sum_pow_eq_sum_piAntidiag]
  symm
  have hle : ∀ κ ∈ piAntidiag (univ : Finset (Option (Fin m))) d,
      ∑ k, κ (some k) ≤ d := by
    intro κ hκ
    rw [mem_piAntidiag, Fintype.sum_option] at hκ
    omega
  have hinv : ∀ κ ∈ piAntidiag (univ : Finset (Option (Fin m))) d,
      (Option.elim' (d - ∑ k, κ (some k)) fun k ↦ κ (some k)) = κ := by
    intro κ hκ
    funext i
    cases i with
    | none =>
      simp only [Option.elim'_none]
      rw [mem_piAntidiag, Fintype.sum_option] at hκ
      omega
    | some k => rfl
  refine Finset.sum_bij'
    (fun κ hκ ↦ ⟨fun k ↦ ⟨κ (some k), Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k)).trans (hle κ hκ))⟩, hle κ hκ⟩)
    (fun j _ ↦ Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro j _
    simp only [mem_piAntidiag, sum_option_elim'_eq, ne_eq, mem_univ, implies_true, and_self]
  · exact hinv
  · intro j _
    rfl
  · intro κ hκ
    rw [Fintype.prod_option]
    simp only [Option.elim'_none, one_pow, one_mul, Option.elim'_some]
    rw [hinv κ hκ]

/-- **The multinomial theorem** with the Kostlan weights:
`∑ⱼ wⱼ x₁ ^ j₁ ⋯ xₘ ^ jₘ = (1 + x₁ + ⋯ + xₘ)^d`. -/
theorem sum_kostlanWeight_mul_prod_pow {m d : ℕ} (x : Fin m → ℝ) :
    ∑ j : MultiIndex m d, kostlanWeight j * ∏ k, x k ^ (j.val k : ℕ) = (1 + ∑ k, x k) ^ d := by
  simp only [kostlanWeight_def]
  exact sum_multinomial_mul_prod_pow x

variable {m d : ℕ}

/-- **The Kostlan kernel**: `∑ⱼ wⱼ sʲ tʲ = (1 + ⟨s, t⟩)^d`. -/
theorem sum_kostlanWeight_mul_monomial_mul_monomial (s t : EuclideanSpace ℝ (Fin m)) :
    ∑ j : MultiIndex m d, kostlanWeight j * j.monomial s * j.monomial t = (1 + ⟪s, t⟫) ^ d := by
  have h : ⟪s, t⟫ = ∑ k, s k * t k := by simp [PiLp.inner_apply, mul_comm]
  rw [h, ← sum_kostlanWeight_mul_prod_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [MultiIndex.monomial_apply, mul_assoc, ← Finset.prod_mul_distrib, mul_pow]

/-- The derivative of the Kostlan kernel in its second variable, along `v`:
`∑ⱼ wⱼ sʲ ∂ᵥ(tʲ) = d (1 + ⟨s, t⟩)^{d-1} ⟨s, v⟩`. -/
theorem sum_kostlanWeight_mul_monomial_mul_fderiv (s t v : EuclideanSpace ℝ (Fin m)) :
    ∑ j : MultiIndex m d, kostlanWeight j * j.monomial s * fderiv ℝ j.monomial t v =
      d * (1 + ⟪s, t⟫) ^ (d - 1) * ⟪s, v⟫ := by
  have hF : (fun t ↦ ∑ j : MultiIndex m d, kostlanWeight j * j.monomial s * j.monomial t) =
      fun t ↦ (1 + ⟪s, t⟫) ^ d := by
    funext t; exact sum_kostlanWeight_mul_monomial_mul_monomial s t
  have hL : HasFDerivAt
      (fun t ↦ ∑ j : MultiIndex m d, kostlanWeight j * j.monomial s * j.monomial t)
      (∑ j : MultiIndex m d, (kostlanWeight j * j.monomial s) • fderiv ℝ j.monomial t) t :=
    HasFDerivAt.fun_sum fun j _ ↦
      ((j.differentiable_monomial t).hasFDerivAt).const_mul (kostlanWeight j * j.monomial s)
  rw [hF] at hL
  have hR := (((innerSL ℝ s).hasFDerivAt (x := t)).const_add 1).pow d
  simp only [innerSL_apply_apply, nsmul_eq_mul] at hR
  have := congrArg (fun L ↦ L v) (hL.unique hR)
  simpa [mul_assoc] using this

/-- The mixed second derivative of the Kostlan kernel, along `u` in the first variable and `v`
in the second: `∑ⱼ wⱼ ∂ᵤ(sʲ) ∂ᵥ(tʲ) = d (1 + ⟨s, t⟩)^{d-1} ⟨u, v⟩ +
d (d - 1) (1 + ⟨s, t⟩)^{d-2} ⟨u, t⟩ ⟨s, v⟩`. -/
theorem sum_kostlanWeight_mul_fderiv_mul_fderiv (s t u v : EuclideanSpace ℝ (Fin m)) :
    ∑ j : MultiIndex m d, kostlanWeight j * fderiv ℝ j.monomial s u * fderiv ℝ j.monomial t v =
      d * (1 + ⟪s, t⟫) ^ (d - 1) * ⟪u, v⟫ +
        d * (d - 1 : ℕ) * (1 + ⟪s, t⟫) ^ (d - 2) * ⟪u, t⟫ * ⟪s, v⟫ := by
  have hG : (fun s ↦ ∑ j : MultiIndex m d,
      kostlanWeight j * j.monomial s * fderiv ℝ j.monomial t v) =
      fun s ↦ d * (1 + ⟪t, s⟫) ^ (d - 1) * ⟪v, s⟫ := by
    funext s
    rw [sum_kostlanWeight_mul_monomial_mul_fderiv, real_inner_comm s t, real_inner_comm s v]
  have hL : HasFDerivAt (fun s ↦ ∑ j : MultiIndex m d,
      kostlanWeight j * j.monomial s * fderiv ℝ j.monomial t v)
      (∑ j : MultiIndex m d, (kostlanWeight j * fderiv ℝ j.monomial t v) • fderiv ℝ j.monomial s)
      s := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have := ((j.differentiable_monomial s).hasFDerivAt).const_mul
      (kostlanWeight j * fderiv ℝ j.monomial t v)
    convert this using 2
    ring
  rw [hG] at hL
  have hP := (((innerSL ℝ t).hasFDerivAt (x := s)).const_add 1).pow (d - 1)
  simp only [innerSL_apply_apply, nsmul_eq_mul] at hP
  have hR := (hP.const_mul (d : ℝ)).fun_mul ((innerSL ℝ v).hasFDerivAt (x := s))
  simp only [innerSL_apply_apply] at hR
  have := congrArg (fun L ↦ L u) (hL.unique hR)
  simp only [sum_apply, smul_apply, smul_eq_mul,
    coe_innerSL_apply, add_apply] at this
  rw [show d - 1 - 1 = d - 2 by omega, real_inner_comm s t, real_inner_comm s v,
    real_inner_comm u v, real_inner_comm u t] at this
  rw [show (∑ j : MultiIndex m d, kostlanWeight j * fderiv ℝ j.monomial s u *
      fderiv ℝ j.monomial t v) = ∑ j : MultiIndex m d, kostlanWeight j *
      fderiv ℝ j.monomial t v * fderiv ℝ j.monomial s u from
    Finset.sum_congr rfl fun j _ ↦ by ring, this]
  ring

/-- **The conditional covariance of the gradient** of a Kostlan polynomial at `t`: with
`q = (1 + ‖t‖²)^d` the variance of the value, the covariance of the coordinate derivatives
`∂ₖ` and `∂ₗ` minus the part explained by the value, `E ∂ₖX ∂ₗX - E (X ∂ₖX) E (X ∂ₗX) / q`, is
`q d M(t)ₖₗ`, all three covariances written as sums over the monomials. -/
theorem sum_kostlanWeight_mul_fderiv_mul_fderiv_sub_div (t : EuclideanSpace ℝ (Fin m))
    (k l : Fin m) :
    (∑ j : MultiIndex m d, kostlanWeight j * fderiv ℝ j.monomial t (EuclideanSpace.single k 1) *
        fderiv ℝ j.monomial t (EuclideanSpace.single l 1)) -
      (∑ j : MultiIndex m d, kostlanWeight j * j.monomial t *
          fderiv ℝ j.monomial t (EuclideanSpace.single k 1)) *
        (∑ j : MultiIndex m d, kostlanWeight j * j.monomial t *
          fderiv ℝ j.monomial t (EuclideanSpace.single l 1)) /
        ∑ j : MultiIndex m d, kostlanWeight j * j.monomial t * j.monomial t =
      (1 + ‖t‖ ^ 2) ^ d * d * fubiniStudyMetric t k l := by
  rw [sum_kostlanWeight_mul_fderiv_mul_fderiv, sum_kostlanWeight_mul_monomial_mul_fderiv,
    sum_kostlanWeight_mul_monomial_mul_fderiv, sum_kostlanWeight_mul_monomial_mul_monomial,
    fubiniStudyMetric_apply, real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    PiLp.single_apply, conj_trivial, one_mul]
  have hc : 1 + ‖t‖ ^ 2 ≠ 0 := by positivity
  rcases d with _ | _ | d
  · simp
  · simp only [Nat.sub_self, pow_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    field_simp [hc]
    by_cases h : k = l
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hc]
    by_cases h : k = l
    · subst h; simp; ring
    · simp [h, Ne.symm h]; ring

/-- **The covariance of a Kostlan polynomial**: if the coefficient vector `a` has law
`N(μ, diag w)`, `w` the Kostlan weights (a Kostlan polynomial has `μ = 0`), then
`X t = ∑ⱼ aⱼ tʲ` has covariance `cov[X s, X t] = (1 + ⟨s, t⟩)^d`. -/
theorem covariance_sum_mul_monomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : EuclideanSpace ℝ (MultiIndex m d)} {a : Ω → EuclideanSpace ℝ (MultiIndex m d)}
    (ha : HasLaw a (multivariateGaussian μ (diagonal kostlanWeight)) P)
    (s t : EuclideanSpace ℝ (Fin m)) :
    cov[fun ω ↦ ∑ j, a ω j * j.monomial s, fun ω ↦ ∑ j, a ω j * j.monomial t; P] =
      (1 + ⟪s, t⟫) ^ d := by
  have hinner (x : EuclideanSpace ℝ (Fin m)) :
      (fun ω ↦ ∑ j, a ω j * j.monomial x) =
        fun ω ↦ ⟪WithLp.toLp 2 fun j : MultiIndex m d ↦ j.monomial x, a ω⟫ := by
    funext ω
    simp [PiLp.inner_apply]
  rw [hinner, hinner, ha.covariance_inner_multivariateGaussian
    (PosSemidef.diagonal fun j ↦ (kostlanWeight_pos j).le),
    ← sum_kostlanWeight_mul_monomial_mul_monomial]
  simp only [toLpLin_toLp, PiLp.inner_apply, mulVec_diagonal, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end TauCeti

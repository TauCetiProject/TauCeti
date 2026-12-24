/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.InnerProductSpace.FubiniStudy
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Data.Nat.Choose.Multinomial
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The covariance kernel of Kostlan polynomials

A Kostlan polynomial of degree `d` in `m` variables is `X t = ∑ⱼ aⱼ tʲ`, the sum running over
the multi-indices `j` with `|j| = j₁ + ⋯ + jₘ ≤ d`, with independent centred Gaussian coefficients
`aⱼ` of variance the multinomial coefficient `d! / (j₁! ⋯ jₘ! (d - |j|)!)`. By the multinomial
theorem its covariance kernel is `E X(s) X(t) = (1 + ⟨s, t⟩)^d`, which is invariant under the
orthogonal group. This file computes that kernel and the covariances of the value and the
gradient of `X` at a point, which are what the Kac–Rice formula needs for systems of Kostlan
polynomials (the Shub–Smale theorem).

At a point `t`, write `q = (1 + ‖t‖²)^d` for the variance of `X t`. The covariance of the
gradient conditioned on the value, `E ∇X ∇Xᵀ - E (X ∇X) E (X ∇X)ᵀ / q`, is
`q d M(t)` with `M(t) = ((1 + ‖t‖²) I - t tᵀ) / (1 + ‖t‖²)²`, the Fubini–Study metric of real
projective space in the affine chart `t ↦ [1 : t]`. This matrix is positive definite with
determinant `(1 + ‖t‖²)^{-(m+1)}`.

## Main definitions

* `TauCeti.MultiIndex m d`: the multi-indices `j : Fin m → ℕ` with `|j| ≤ d`.
* `TauCeti.kostlanWeight j`: the multinomial coefficient of `j₁, …, jₘ, d - |j|`.
* `TauCeti.MultiIndex.monomial j`: the monomial `t ↦ t₁ ^ j₁ ⋯ tₘ ^ jₘ` on `ℝᵐ`.
* `TauCeti.fubiniStudyMetric t`: the matrix `M(t)`.

## Main results

* `TauCeti.sum_kostlanWeight_mul_prod_pow`: the multinomial theorem
  `∑ⱼ wⱼ xʲ = (1 + x₁ + ⋯ + xₘ)^d` in this indexing.
* `TauCeti.sum_kostlanWeight_mul_monomial_mul_monomial`: `∑ⱼ wⱼ sʲ tʲ = (1 + ⟨s, t⟩)^d`.
* `TauCeti.sum_kostlanWeight_mul_monomial_mul_fderiv` and
  `TauCeti.sum_kostlanWeight_mul_fderiv_mul_fderiv`: the first and mixed second derivatives of
  the kernel, as sums over the monomials.
* `TauCeti.sum_kostlanWeight_mul_fderiv_mul_fderiv_sub_div`: the conditional covariance of the
  gradient is `q d M(t)`.
* `TauCeti.posDef_fubiniStudyMetric` and `TauCeti.det_fubiniStudyMetric`.
* `TauCeti.fubiniStudyMetric_apply_eq_fubiniStudyHermitian`: `M(t)` is `π` times the homogeneous
  form `TauCeti.fubiniStudyHermitian` at `(1, t)`, on the lifts of the coordinate vectors.
* `TauCeti.covariance_sum_mul_monomial`: a random polynomial with coefficient law
  `N(0, diag w)` has covariance `(1 + ⟨s, t⟩)^d`.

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

/-- The multi-indices `j : Fin m → ℕ` of total degree `|j| = j₁ + ⋯ + jₘ ≤ d`, each entry stored
in `Fin (d + 1)` so that the type is finite. -/
abbrev MultiIndex (m d : ℕ) : Type := {j : Fin m → Fin (d + 1) // ∑ k, (j k : ℕ) ≤ d}

/-- The Kostlan weight of a multi-index `j` of degree at most `d`: the multinomial coefficient
`d! / (j₁! ⋯ jₘ! (d - |j|)!)` of the `m + 1` numbers `d - |j|, j₁, …, jₘ`. It is the variance of
the coefficient of `tʲ` in a Kostlan polynomial of degree `d`. -/
def kostlanWeight {m d : ℕ} (j : MultiIndex m d) : ℝ :=
  Nat.multinomial Finset.univ (Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ))

/-- Kostlan weights are positive. -/
theorem kostlanWeight_pos {m d : ℕ} (j : MultiIndex m d) : 0 < kostlanWeight j := by
  unfold kostlanWeight
  exact_mod_cast Nat.multinomial_pos _ _

private theorem sum_option_elim'_eq {m d : ℕ} (j : MultiIndex m d) :
    ∑ i : Option (Fin m), (Option.elim' (d - ∑ k, (j.val k : ℕ)) fun k ↦ (j.val k : ℕ)) i = d := by
  rw [Fintype.sum_option]
  simp only [Option.elim'_none, Option.elim'_some]
  have := j.property
  omega

/-- **The multinomial theorem** indexed by multi-indices of degree at most `d`:
`∑ⱼ wⱼ x₁ ^ j₁ ⋯ xₘ ^ jₘ = (1 + x₁ + ⋯ + xₘ)^d`. -/
theorem sum_kostlanWeight_mul_prod_pow {m d : ℕ} (x : Fin m → ℝ) :
    ∑ j : MultiIndex m d, kostlanWeight j * ∏ k, x k ^ (j.val k : ℕ) = (1 + ∑ k, x k) ^ d := by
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
    simp only [Option.elim'_none, one_pow, one_mul, Option.elim'_some, kostlanWeight]
    rw [hinv κ hκ]

variable {m d : ℕ}

/-- The monomial `t ↦ t₁ ^ j₁ ⋯ tₘ ^ jₘ` of a multi-index. -/
def MultiIndex.monomial (j : MultiIndex m d) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ k, t k ^ (j.val k : ℕ)

/-- The defining formula of `TauCeti.MultiIndex.monomial`. -/
theorem MultiIndex.monomial_apply (j : MultiIndex m d) (t : EuclideanSpace ℝ (Fin m)) :
    j.monomial t = ∏ k, t k ^ (j.val k : ℕ) := (rfl)

/-- Monomials are smooth. -/
theorem MultiIndex.contDiff_monomial (j : MultiIndex m d) {n : WithTop ℕ∞} :
    ContDiff ℝ n j.monomial := by
  unfold MultiIndex.monomial
  fun_prop

/-- Monomials are differentiable. -/
theorem MultiIndex.differentiable_monomial (j : MultiIndex m d) :
    Differentiable ℝ j.monomial :=
  (j.contDiff_monomial (n := 1)).differentiable one_ne_zero

/-- **The Kostlan kernel**: `∑ⱼ wⱼ sʲ tʲ = (1 + ⟨s, t⟩)^d`. -/
theorem sum_kostlanWeight_mul_monomial_mul_monomial (s t : EuclideanSpace ℝ (Fin m)) :
    ∑ j : MultiIndex m d, kostlanWeight j * j.monomial s * j.monomial t = (1 + ⟪s, t⟫) ^ d := by
  have h : ⟪s, t⟫ = ∑ k, s k * t k := by simp [PiLp.inner_apply, mul_comm]
  rw [h, ← sum_kostlanWeight_mul_prod_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [MultiIndex.monomial, mul_assoc, ← Finset.prod_mul_distrib, mul_pow]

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
  have hR := (hP.const_mul (d : ℝ)).mul ((innerSL ℝ v).hasFDerivAt (x := s))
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

section FubiniStudy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Fubini–Study metric of real projective space in the affine chart `t ↦ [1 : t]`:
the matrix `((1 + ‖t‖²) I - t tᵀ) / (1 + ‖t‖²)²`. -/
def fubiniStudyMetric (t : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  ((1 + ‖t‖ ^ 2) ^ 2)⁻¹ • ((1 + ‖t‖ ^ 2) • (1 : Matrix ι ι ℝ) - vecMulVec t.ofLp t.ofLp)

/-- The entries of `TauCeti.fubiniStudyMetric`. -/
theorem fubiniStudyMetric_apply (t : EuclideanSpace ℝ ι) (k l : ι) :
    fubiniStudyMetric t k l =
      ((1 + ‖t‖ ^ 2) * (if k = l then 1 else 0) - t k * t l) / (1 + ‖t‖ ^ 2) ^ 2 := by
  simp only [fubiniStudyMetric, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    vecMulVec_apply, smul_eq_mul]
  ring

/-- The determinant of the Fubini–Study metric in the affine chart is
`(1 + ‖t‖²)^{-(n+1)}`, `n` being the dimension. -/
theorem det_fubiniStudyMetric (t : EuclideanSpace ℝ ι) :
    (fubiniStudyMetric t).det = ((1 + ‖t‖ ^ 2) ^ (Fintype.card ι + 1))⁻¹ := by
  set c := 1 + ‖t‖ ^ 2 with hc
  have hc0 : c ≠ 0 := by positivity
  have h : c • (1 : Matrix ι ι ℝ) - vecMulVec t.ofLp t.ofLp =
      c • (1 - vecMulVec (c⁻¹ • t.ofLp) t.ofLp) := by
    rw [smul_sub, ← smul_vecMulVec, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  rw [fubiniStudyMetric, ← hc, h, det_smul, det_smul, det_one_sub_vecMulVec, dotProduct_smul,
    EuclideanSpace.dotProduct_ofLp_self, smul_eq_mul, show ‖t‖ ^ 2 = c - 1 by rw [hc]; ring,
    inv_pow, ← pow_mul, pow_succ]
  field_simp
  ring

/-- The Fubini–Study metric in the affine chart is positive definite. -/
theorem posDef_fubiniStudyMetric (t : EuclideanSpace ℝ ι) : (fubiniStudyMetric t).PosDef := by
  refine PosDef.smul ?_ (by positivity)
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · refine IsHermitian.ext fun i j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply,
      smul_eq_mul, star_trivial]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, mul_comm]
  · have hcs := dotProduct_sq_le_dotProduct_self_mul_dotProduct_self t.ofLp x
    have hx0 : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dotProduct_self_star_nonneg x)
      (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
    rw [EuclideanSpace.dotProduct_ofLp_self] at hcs
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, op_smul_eq_mul]
    rw [dotProduct_comm x t.ofLp]
    nlinarith

/-- `TauCeti.fubiniStudyMetric` is `π` times the homogeneous Fubini–Study form
`TauCeti.fubiniStudyHermitian` at the point `(1, t)` of `ℝ^{m+1}`, evaluated on the lifts
`(0, eₖ)` and `(0, eₗ)` of the coordinate vectors of the affine chart. -/
theorem fubiniStudyMetric_apply_eq_fubiniStudyHermitian {m : ℕ} (t : EuclideanSpace ℝ (Fin m))
    (k l : Fin m) :
    fubiniStudyMetric t k l = Real.pi * fubiniStudyHermitian ℝ
      (WithLp.toLp 2 (Fin.cons 1 t.ofLp : Fin (m + 1) → ℝ))
      (EuclideanSpace.single k.succ 1) (EuclideanSpace.single l.succ 1) := by
  have hnorm : ‖(WithLp.toLp 2 (Fin.cons 1 t.ofLp : Fin (m + 1) → ℝ))‖ ^ 2 = 1 + ‖t‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp
  rw [fubiniStudyMetric_apply, fubiniStudyHermitian_apply, hnorm,
    show ‖(WithLp.toLp 2 (Fin.cons 1 t.ofLp : Fin (m + 1) → ℝ))‖ ^ 4 = (1 + ‖t‖ ^ 2) ^ 2 by
      rw [← hnorm]; ring]
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    PiLp.single_apply, Fin.succ_inj, conj_trivial, one_mul, Fin.cons_succ,
    RCLike.ofReal_real_eq_id, id_eq]
  field_simp [Real.pi_ne_zero]
  rcases eq_or_ne k l with rfl | h
  · simp
  · simp [h, Ne.symm h]

end FubiniStudy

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
`N(0, diag w)`, `w` the Kostlan weights, then `X t = ∑ⱼ aⱼ tʲ` has covariance
`cov[X s, X t] = (1 + ⟨s, t⟩)^d`. -/
theorem covariance_sum_mul_monomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : Ω → EuclideanSpace ℝ (MultiIndex m d)}
    (ha : HasLaw a (multivariateGaussian 0 (diagonal kostlanWeight)) P)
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

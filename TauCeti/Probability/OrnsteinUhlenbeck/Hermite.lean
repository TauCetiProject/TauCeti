/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic
public import TauCeti.Probability.OrnsteinUhlenbeck.Generator
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.FDeriv.Pi.Basic
import TauCeti.Analysis.Calculus.FDeriv.Pi.SeparatedProduct
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Distributions.Gaussian.Hermite.Rotation
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# The Hermite polynomials are eigenfunctions of the Ornstein–Uhlenbeck semigroup

For a multi-index `α : ι → ℕ` the multivariate Hermite polynomial on `EuclideanSpace ℝ ι` is
`H_α x = ∏ i, Heₐᵢ(x i)`, a product of probabilists' Hermite polynomials `Heₙ = hermite n` in
the separate coordinates; its total degree is `|α| = ∑ i, α i`. This file proves that `H_α` is an
eigenfunction of the Ornstein–Uhlenbeck generator `L f = Δ f - ⟪x, ∇ f⟫`, with eigenvalue `-|α|`,
and of the Ornstein–Uhlenbeck semigroup at every time `t ≥ 0`, with eigenvalue `e^(-|α| t)`.
After normalization by `√(α!)` the `H_α` are the vectors of the Hermite basis of `L²` of the
standard Gaussian law (`TauCeti.gaussianHermitePiBasis`, stated for the product of real
Gaussians), which is how these eigenvalues enter the spectral analysis of the semigroup.

The generator acts on a product of functions of distinct coordinates factor by factor, so
`L H_α = -|α| H_α` reduces to the Hermite differential equation `Heₙ'' - X Heₙ' = -n Heₙ`. The
semigroup statement is proved without the generator: the standard Gaussian law on
`EuclideanSpace ℝ ι` is a product of standard real Gaussians, so `P_t H_α x` factors over the
coordinates into the one-dimensional averages `E Heₙ(e^(-t) a + √(1 - e^(-2t)) Z) = e^(-n t) Heₙ(a)`
of `TauCeti.integral_aeval_hermite_mul_add_mul_gaussianReal`.

For `t < 0` the semigroup statement fails: there `P_t H_α x = H_α (e^(-t) • x)`, and for instance
`He₂(e^(1/2) · 0.7) ≠ e · He₂(0.7)`.

## Main definitions

* `TauCeti.Probability.hermiteProd`: the multivariate Hermite polynomial `H_α`.

## Main statements

* `TauCeti.Probability.ouGenerator_hermiteProd`: `L H_α = -|α| H_α`.
* `TauCeti.Probability.ouSemigroup_hermiteProd`: for `t ≥ 0`, `P_t H_α = e^(-|α| t) H_α`.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), Exercise 11.10,
  Propositions 11.33 and 11.37.
* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Example 8.13.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Function InnerProductSpace Laplacian
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The multivariate Hermite polynomial `H_α x = ∏ i, Heₐᵢ(x i)` of multi-index `α`, a product of
probabilists' Hermite polynomials in the separate coordinates. -/
noncomputable def hermiteProd (α : ι → ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∏ i, aeval (x i) (hermite (α i))

/-- The multivariate Hermite polynomial is the product of the one-variable Hermite polynomials of
the coordinates. -/
theorem hermiteProd_def (α : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    hermiteProd α x = ∏ i, aeval (x i) (hermite (α i)) := (rfl)

/-- The multivariate Hermite polynomial of multi-index `0` is the constant `1`. -/
@[simp]
theorem hermiteProd_zero : hermiteProd (0 : ι → ℕ) = fun _ ↦ 1 := by
  ext x
  simp [hermiteProd_def]

/-- The multivariate Hermite polynomial is the separated product `z ↦ ∏ i, Heₐᵢ(z i)` on `ι → ℝ`,
read in the coordinates of `EuclideanSpace ℝ ι` through `WithLp.ofLp`. The `CoeFun` instance of
`PiLp` elaborates `y i` as `y.ofLp i`, so the two sides agree on unfolding `Function.comp`. -/
private theorem hermiteProd_eq_comp (α : ι → ℕ) :
    hermiteProd α = (fun z : ι → ℝ ↦ ∏ i, aeval (z i) (hermite (α i))) ∘ WithLp.ofLp :=
  (rfl)

private theorem contDiff_prod_aeval_hermite (α : ι → ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ι → ℝ ↦ ∏ i, aeval (z i) (hermite (α i))) :=
  contDiff_prod fun i _ ↦ (contDiff_aeval _ _).comp (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i)

/-- The multivariate Hermite polynomials are smooth. -/
theorem contDiff_hermiteProd (α : ι → ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (hermiteProd α) := by
  rw [hermiteProd_eq_comp]
  exact (contDiff_prod_aeval_hermite α).comp PiLp.contDiff_ofLp

/-- The multivariate Hermite polynomials have temperate growth. -/
theorem hasTemperateGrowth_hermiteProd (α : ι → ℕ) : (hermiteProd α).HasTemperateGrowth := by
  rw [show hermiteProd α = fun x ↦ ∏ i, aeval (x i) (hermite (α i)) from
    funext (hermiteProd_def α)]
  exact Function.HasTemperateGrowth.prod _ fun i _ ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasTemperateGrowth.aeval _

/-- The multivariate Hermite polynomials have finite moments of every order under the standard
Gaussian law. -/
theorem memLp_hermiteProd (α : ι → ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (hermiteProd α) p (stdGaussian (EuclideanSpace ℝ ι)) :=
  (hasTemperateGrowth_hermiteProd α).memLp_of_isGaussian _ hp

/-- The Laplacian of a multivariate Hermite polynomial, differentiating each factor twice in
turn. -/
private theorem laplacian_hermiteProd [DecidableEq ι] (α : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    Δ (hermiteProd α) x = ∑ i, aeval (x i) (derivative (derivative (hermite (α i)))) *
      ∏ j ∈ Finset.univ.erase i, aeval (x j) (hermite (α j)) := by
  rw [hermiteProd_eq_comp, Function.comp_def,
    laplacian_comp_ofLp_apply (fun z : ι → ℝ ↦ ∏ i, aeval (z i) (hermite (α i)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fderiv_prod_comp_eval_apply_single_single_self
      (φ := fun j y ↦ aeval y (hermite (α j))) (fun j ↦ (contDiff_aeval _ _).contDiffAt) i,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
  congr 1
  · have hd (q : ℤ[X]) : deriv (fun y : ℝ ↦ aeval y q) = fun y ↦ aeval y (derivative q) :=
      funext fun _ ↦ Polynomial.deriv_aeval _
    simp only [hd]
  · exact Finset.prod_congr rfl fun j hj ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The derivative of a multivariate Hermite polynomial at `x` in the direction `x`. -/
private theorem fderiv_hermiteProd_apply_self [DecidableEq ι] (α : ι → ℕ)
    (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (hermiteProd α) x x = ∑ i, x i * aeval (x i) (derivative (hermite (α i))) *
      ∏ j ∈ Finset.univ.erase i, aeval (x j) (hermite (α j)) := by
  have hD := (hasFDerivAt_prod_comp_eval (φ := fun j y ↦ aeval y (hermite (α j)))
      (y := x.ofLp) fun j ↦ Polynomial.hasDerivAt_aeval _ _).comp x (PiLp.hasFDerivAt_ofLp 2 x)
  rw [hermiteProd_eq_comp, hD.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.coe_continuousLinearEquiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The Hermite polynomials are eigenfunctions of the Ornstein–Uhlenbeck generator**:
`L H_α = -|α| H_α`, where `|α| = ∑ i, α i`. -/
theorem ouGenerator_hermiteProd (α : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    ouGenerator (hermiteProd α) x = -(∑ i, (α i : ℝ)) * hermiteProd α x := by
  classical
  rw [ouGenerator_eq_laplacian_sub_fderiv, laplacian_hermiteProd, fderiv_hermiteProd_apply_self,
    ← Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hermiteProd_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hode := congrArg (aeval (x i)) (hermite_ode (α i))
  simp only [map_add, map_sub, map_mul, map_natCast, aeval_X, map_zero, nsmul_eq_mul]
    at hode
  linear_combination (∏ j ∈ Finset.univ.erase i, aeval (x j) (hermite (α j))) * hode

/-- **The Hermite polynomials are eigenfunctions of the Ornstein–Uhlenbeck semigroup**: for
`t ≥ 0`, `P_t H_α = e^(-|α| t) H_α`, where `|α| = ∑ i, α i`. -/
theorem ouSemigroup_hermiteProd {t : ℝ} (ht : 0 ≤ t) (α : ι → ℕ) (x : EuclideanSpace ℝ ι) :
    ouSemigroup t (hermiteProd α) x = Real.exp (-(∑ i, (α i : ℝ)) * t) * hermiteProd α x := by
  have hρσ : Real.exp (-t) ^ 2 + √(1 - Real.exp (-2 * t)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))), ← Real.exp_natCast_mul]
    norm_num
  rw [ouSemigroup_def, integral_ouKernel_eq_integral_stdGaussian, ← map_pi_eq_stdGaussian,
    integral_map (f := fun z ↦ hermiteProd α (Real.exp (-t) • x + √(1 - Real.exp (-2 * t)) • z))
      (by fun_prop)
      ((contDiff_hermiteProd α (n := 0)).continuous.comp (by fun_prop)).aestronglyMeasurable]
  -- `simp` also reduces the projection `(toLp 2 z).ofLp i` to `z i`, so the integrand is now
  -- visibly the separated product `∏ i, f i (z i)`.
  simp only [hermiteProd_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  -- The standard Gaussian is a product measure, so the integral factors over the coordinates.
  rw [integral_fintype_prod_eq_prod
    (fun i z ↦ aeval (Real.exp (-t) * x i + √(1 - Real.exp (-2 * t)) * z) (hermite (α i)))]
  simp_rw [integral_aeval_hermite_mul_add_mul_gaussianReal hρσ]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp_rw [← Real.exp_natCast_mul, ← Real.exp_sum, neg_mul, Finset.sum_mul, ←
    Finset.sum_neg_distrib, mul_neg]

end TauCeti.Probability

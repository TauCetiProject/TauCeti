/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.LinearAlgebra.Matrix.CondNegSemidef
import Mathlib.Analysis.InnerProductSpace.Completion
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.PositiveDefinite.Kernel.Schoenberg
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Powers of distances are conditionally negative semidefinite

For `0 ≤ α ≤ 2` and a map `f` into a real inner product space, the kernel
`(a, b) ↦ ‖f a - f b‖ ^ α` is conditionally negative semidefinite. For `α = 0` the kernel is
constant, and for `α = 2` this is the real form of `Matrix.condNegSemidef_sq_norm_sub`. For
`0 < α < 2` it follows from the integral representation

  `∫_{u > 0} u^(-1-α) (1 - exp (-(s u)²)) du = C_α s ^ α`,  `C_α = Γ(1 - α/2) / α > 0`,

for `s ≥ 0` (`TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow` at exponent `2`),
which writes `‖f a - f b‖ ^ α` as an average, with positive weights, of the kernels
`1 - exp (-u² ‖f a - f b‖²)`; each of these is conditionally negative semidefinite because the
Gaussian kernel `exp (-u² ‖f a - f b‖²)` is positive semidefinite.

Through the increments of a centred process with stationary increments, this is the fact that
the covariance `(|s| ^ α + |t| ^ α - |s - t| ^ α) / 2` of fractional Brownian motion with Hurst
index `α / 2` is positive semidefinite.

## Main statements

* `Matrix.condNegSemidef_norm_sub_rpow`: `‖f a - f b‖ ^ α` is conditionally negative
  semidefinite for `0 ≤ α ≤ 2`.
* `TauCeti.posSemidef_exp_neg_mul_norm_sub_rpow`: on a real inner product space, the powered
  exponential kernel `exp (-c ‖s - t‖ ^ α)` is positive semidefinite for `c ≥ 0`, `0 ≤ α ≤ 2`.
* `TauCeti.posSemidef_mul_exp_neg_mul_abs_sub`: the exponential covariance is positive semidefinite.

## References

* I. J. Schoenberg, *Metric spaces and positive definite functions*, Trans. Amer. Math. Soc. 44
  (1938), 522–536.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge Tracts in
  Mathematics 192, Cambridge University Press, 2012, proof of Proposition D.1.3, p. 216.
-/

public section

open MeasureTheory Real Set
open scoped ComplexOrder

namespace TauCeti

variable {α : ℝ}

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `0 < α < 2`, the quadratic form of `‖pᵢ - pⱼ‖ ^ α` is nonpositive on coefficients summing
to zero: it is an average, against `u^(-1-α) du / C_α`, of the quadratic forms of
`1 - exp (-u² ‖pᵢ - pⱼ‖²)`, which are nonpositive since the Gaussian kernel is positive
semidefinite. -/
private theorem sum_sum_mul_norm_sub_rpow_mul_nonpos_of_lt_two (p : ι → E) {x : ι → ℝ}
    (hx : ∑ i, x i = 0) (hα0 : 0 < α) (hα2 : α < 2) :
    ∑ i, ∑ j, x i * ‖p i - p j‖ ^ α * x j ≤ 0 := by
  have hxx : ∑ i, ∑ j, x i * x j = 0 := by
    simp [← Finset.mul_sum, hx]
  set C := Real.Gamma (1 - α / 2) / α with hCdef
  have hC : 0 < C := gamma_one_sub_div_div_pos hα0 hα2
  set g : ι → ι → ℝ → ℝ := fun i j u =>
    x i * (u ^ (-(α + 1)) * (1 - exp (-(‖p i - p j‖ * u) ^ (2 : ℝ)))) * x j
  have hg (i j : ι) : IntegrableOn (g i j) (Ioi 0) :=
    ((integrableOn_rpow_neg_mul_one_sub_exp_neg_mul_rpow (norm_nonneg _) hα0 hα2).const_mul
      (x i)).mul_const (x j)
  have hrep (i j : ι) : x i * ‖p i - p j‖ ^ α * x j = C⁻¹ * ∫ u in Ioi 0, g i j u := by
    simp only [g, integral_mul_const, integral_const_mul,
      integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow (norm_nonneg _) hα0 hα2, ← hCdef]
    field_simp
  have hpt (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : ∑ i, ∑ j, g i j u ≤ 0 := by
    have hQ := ((posSemidef_iff_finite_sum).1
      (posSemidef_exp_neg_mul_sq_norm (V := E) (sq_nonneg u))).2 p x
    simp only [star_trivial] at hQ
    have hsum : ∑ i, ∑ j, g i j u = u ^ (-(α + 1)) * ((∑ i, ∑ j, x i * x j) -
        ∑ i, ∑ j, x i * exp (-(u ^ 2 * ‖p i - p j‖ ^ 2)) * x j) := by
      simp only [g, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [rpow_two, mul_pow, mul_comm (‖p i - p j‖ ^ 2)]
      ring
    rw [hsum, hxx, zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg (le_of_lt hu) _) (neg_nonpos.2 hQ)
  calc ∑ i, ∑ j, x i * ‖p i - p j‖ ^ α * x j
      = C⁻¹ * ∫ u in Ioi 0, ∑ i, ∑ j, g i j u := by
        simp only [hrep, ← Finset.mul_sum]
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg i j]
        simp only [integral_finsetSum _ fun j _ => hg _ j]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hC.le)
        (setIntegral_nonpos measurableSet_Ioi hpt)

/-- The real form, for `α = 2`, of `Matrix.condNegSemidef_sq_norm_sub`. -/
private theorem sum_sum_mul_norm_sub_rpow_two_mul_nonpos (p : ι → E) {x : ι → ℝ}
    (hx : ∑ i, x i = 0) : ∑ i, ∑ j, x i * ‖p i - p j‖ ^ (2 : ℝ) * x j ≤ 0 := by
  have h := (Matrix.condNegSemidef_iff_finite_sum.1 (Matrix.condNegSemidef_sq_norm_sub p)).2 id
    (fun i => (x i : ℂ)) (by exact_mod_cast hx)
  simp only [Matrix.of_apply, id, Complex.star_def, Complex.conj_ofReal] at h
  simp only [rpow_two]
  exact_mod_cast h

end TauCeti

namespace Matrix

open TauCeti

/-- For `0 ≤ α ≤ 2` and a map `f` into a real inner product space, the kernel
`(a, b) ↦ ‖f a - f b‖ ^ α` is conditionally negative semidefinite: for every finite family of
points `aᵢ` and real coefficients `xᵢ` with `∑ᵢ xᵢ = 0`,
`∑ᵢ ∑ⱼ xᵢ xⱼ ‖f aᵢ - f aⱼ‖ ^ α ≤ 0`. -/
theorem condNegSemidef_norm_sub_rpow {n E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : n → E) {α : ℝ} (hα0 : 0 ≤ α) (hα2 : α ≤ 2) :
    CondNegSemidef (of fun a b => ‖f a - f b‖ ^ α) := by
  refine condNegSemidef_iff_finite_sum.2
    ⟨fun a b => by simp [norm_sub_rev], fun {ι : Type} _ v x hx => ?_⟩
  simp only [of_apply, star_trivial]
  rcases hα0.eq_or_lt with rfl | hα0
  · simp [← Finset.mul_sum, hx]
  rcases hα2.lt_or_eq with hα2 | rfl
  · exact sum_sum_mul_norm_sub_rpow_mul_nonpos_of_lt_two _ hx hα0 hα2
  · exact sum_sum_mul_norm_sub_rpow_two_mul_nonpos _ hx

end Matrix

namespace TauCeti

/-- On a real inner product space, whose norm may be a seminorm, the powered exponential kernel
`exp (-c ‖s - t‖ ^ α)` is positive semidefinite for `c ≥ 0` and `0 ≤ α ≤ 2`. The case `α = 1` is the
exponential covariance. -/
theorem posSemidef_exp_neg_mul_norm_sub_rpow {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c α : ℝ} (hc : 0 ≤ c) (hα₀ : 0 ≤ α) (hα₂ : α ≤ 2) :
    (Matrix.of fun s t : E ↦ Real.exp (-(c * ‖s - t‖ ^ α))).PosSemidef := by
  -- The norm of `s - t` is that of its class in the separation quotient.
  have hN := Matrix.condNegSemidef_norm_sub_rpow (SeparationQuotient.mk (X := E)) hα₀ hα₂
  have h := ((Matrix.condNegSemidef_map_ofReal_iff.2 hN).posSemidef_cexp_neg_mul hc).map_re
  convert h using 1
  ext s t
  simp [← SeparationQuotient.mk_sub, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]

/-- The exponential covariance `σ² exp (-α |s - t|)` is positive semidefinite for `σ², α ≥ 0`. -/
theorem posSemidef_mul_exp_neg_mul_abs_sub {σsq α : ℝ} (hσ : 0 ≤ σsq) (hα : 0 ≤ α) :
    (Matrix.of fun s t : ℝ ↦ σsq * Real.exp (-α * |s - t|)).PosSemidef := by
  convert (posSemidef_exp_neg_mul_norm_sub_rpow (E := ℝ) hα zero_le_one one_le_two).smul hσ using 1
  ext s t
  simp

end TauCeti

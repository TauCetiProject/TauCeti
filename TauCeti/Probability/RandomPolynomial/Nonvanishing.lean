/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Random linear combinations with no zeros

Let `a` be a Gaussian coefficient vector with covariance `S`, and consider the random
function `x ↦ ∑ i, a i * φ i x`. If the functions `φ i` are constant on a set `B`, with value
vector `v`, and the variance `v ⬝ᵥ S *ᵥ v` of `∑ i, a i * v i` is positive, then this random
function almost surely has no zero in `B`, so its mean number of zeros in `B` is `0`.

This is the degenerate case of the zero counts of random linear combinations: it covers a
random polynomial of degree `0`, a random trigonometric sum whose frequencies all vanish, and,
taking `B` a single point, the fact that a fixed point is almost surely not a zero.

## Main results

* `TauCeti.ae_forall_mem_sum_mul_ne_zero`: almost surely the combination does not vanish on `B`.
* `TauCeti.lintegral_encard_zeros_eq_zero_of_eqOn`: its mean number of zeros in `B` is `0`.
* `TauCeti.lintegral_encard_zeros_singleton_eq_zero`: a point where the value vector has
  positive variance carries mean number of zeros `0`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*,
  Bull. Amer. Math. Soc. (N.S.) 32 (1995), 1–37.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace TauCeti

variable {Ω ι X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι] [DecidableEq ι]
  {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {a : Ω → EuclideanSpace ℝ ι} {φ : ι → X → ℝ}
  {B : Set X} {v : ι → ℝ}

/-- If the functions `φ i` take the constant values `v i` on `B` and `∑ i, a i * v i` has
positive variance, then almost surely `∑ i, a i * φ i x` vanishes at no point of `B`. -/
theorem ae_forall_mem_sum_mul_ne_zero (hS : S.PosSemidef)
    (ha : HasLaw a (multivariateGaussian m S) P) (hφ : ∀ i, B.EqOn (φ i) fun _ ↦ v i)
    (hv : 0 < v ⬝ᵥ S *ᵥ v) : ∀ᵐ ω ∂P, ∀ x ∈ B, ∑ i, a ω i * φ i x ≠ 0 := by
  have h := Probability.ae_inner_ne_multivariateGaussian hS m (t := WithLp.toLp 2 v)
    (by simpa using hv.ne') 0
  rw [← ha.map_eq] at h
  filter_upwards [ae_of_ae_map ha.aemeasurable h] with ω hω x hx
  simpa [PiLp.inner_apply, hφ _ hx, mul_comm] using hω

/-- If the functions `φ i` take the constant values `v i` on `B` and `∑ i, a i * v i` has
positive variance, then the mean number of zeros of `∑ i, a i * φ i x` in `B` is `0`. -/
theorem lintegral_encard_zeros_eq_zero_of_eqOn (hS : S.PosSemidef)
    (ha : HasLaw a (multivariateGaussian m S) P) (hφ : ∀ i, B.EqOn (φ i) fun _ ↦ v i)
    (hv : 0 < v ⬝ᵥ S *ᵥ v) :
    ∫⁻ ω, {x ∈ B | ∑ i, a ω i * φ i x = 0}.encard ∂P = 0 := by
  rw [lintegral_congr_ae (g := fun _ ↦ 0), lintegral_zero]
  filter_upwards [ae_forall_mem_sum_mul_ne_zero hS ha hφ hv] with ω hω
  simpa [Set.eq_empty_iff_forall_notMem] using hω

/-- A point `x` at which the value vector `(φ i x)ᵢ` has positive variance carries mean number of
zeros `0`. For the almost-sure statement, apply `TauCeti.ae_forall_mem_sum_mul_ne_zero` with
`B = {x}`. -/
theorem lintegral_encard_zeros_singleton_eq_zero (hS : S.PosSemidef)
    (ha : HasLaw a (multivariateGaussian m S) P) {x : X}
    (hx : 0 < (φ · x) ⬝ᵥ S *ᵥ (φ · x)) :
    ∫⁻ ω, {y ∈ ({x} : Set X) | ∑ i, a ω i * φ i y = 0}.encard ∂P = 0 :=
  lintegral_encard_zeros_eq_zero_of_eqOn hS ha (by simp) hx

end TauCeti

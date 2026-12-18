/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.LinearForm
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Fischer
import TauCeti.RingTheory.MvPolynomial.JetPairing.LineRestriction
import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# The Fischer pairing on homogeneous polynomials

Powers of linear forms represent evaluation up to a factorial in the Fischer pairing,
by the line restriction formula `MvPolynomial.jetPairing_linearForm_pow`. Multiples of
the squared radius pair to zero against harmonic polynomials.
-/

public section

namespace MvPolynomial

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- Multiplication by the squared radius is adjoint to the Laplacian. -/
theorem fischerRe_normSq_mul_left {K : Type*} [RCLike K] (p q : MvPolynomial ι K) :
    fischerRe (normSq ι K * p) q = fischerRe p (laplacian q) := by
  simp only [normSq_def, Finset.sum_mul, sq, mul_assoc, map_sum, LinearMap.sum_apply,
    fischerRe_X_mul_left, laplacian_apply]

/-- Pairing a power of a real linear form with a homogeneous polynomial of the same
degree gives the factorial of the degree times the value at the defining vector. -/
theorem IsHomogeneous.fischerRe_linearForm_pow {p : MvPolynomial ι ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) (x : EuclideanSpace ℝ ι) :
    fischerRe (linearForm x ^ k) p = k.factorial * eval (fun i ↦ x i) p := by
  have hc : MvPowerSeries.homogeneousComponentPolynomial k (p : MvPowerSeries ι ℝ) = p := by
    rw [← coe_inj, MvPowerSeries.coe_homogeneousComponentPolynomial,
      ← coe_homogeneousComponent, homogeneousComponent_eq_self hp]
  rw [fischerRe_apply, linearForm_def]
  simp only [map_pow, map_sum, map_mul, map_C, map_X, starRingEnd_apply, star_trivial,
    jetPairing_linearForm_pow, MvPowerSeries.coeff_substLine, hc, RCLike.re_to_real]

end MvPolynomial

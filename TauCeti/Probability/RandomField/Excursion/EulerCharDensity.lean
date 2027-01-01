/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# The Euler characteristic densities

The Euler characteristic densities of a standard Gaussian field are

`ρ₀(x) = Ψ(x) = P(N(0, 1) ≥ x)` and `ρ_k(x) = (2π)^(-(k + 1)/2) H_{k-1}(x) e^(-x²/2)` for `k ≥ 1`,

with `H_k` the probabilists' Hermite polynomials (`Polynomial.hermite`). For an isotropic Gaussian
field with unit variance and unit second spectral moment, the mean Euler characteristic of the
excursion set above `u` of a box `R` is `∑_k V_k(R) ρ_k(u)`, with `V_k` the intrinsic volumes. So
`ρ_k(u)` is the contribution of the `k`-dimensional faces per unit of the intrinsic volume
`V_k(R)`, that is per unit of `k`-volume of the `k`-faces through one vertex; each of these stands
for its `2^(n-k)` parallel translates, which together contribute its volume times `ρ_k(u)`.

## Main definitions

* `TauCeti.eulerCharDensity k x`: the Euler characteristic density `ρ_k(x)`.

## Main results

* `TauCeti.eulerCharDensity_zero` and `TauCeti.eulerCharDensity_succ`: the two cases of the
  definition.
* `TauCeti.eulerCharDensity_zero_zero`, `TauCeti.eulerCharDensity_one` and
  `TauCeti.eulerCharDensity_two`: `ρ₀(0) = 1/2`, `ρ₁(x) = e^(-x²/2)/(2π)` and
  `ρ₂(x) = x e^(-x²/2)/(2π)^(3/2)`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  Springer, 2007, (12.4.2) in Theorem 12.4.1, p. 315, where `ρ₀` is written with `H_{-1}`, and
  Corollary 11.7.3, (11.7.12), p. 293, for the cube.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Set

namespace TauCeti

/-- The **Euler characteristic densities**: `ρ₀(x) = Ψ(x)`, the standard Gaussian tail, and
`ρ_k(x) = (2π)^(-(k + 1)/2) H_{k-1}(x) e^(-x²/2)` for `k ≥ 1`, with `H_{k-1}` the probabilists'
Hermite polynomial. -/
noncomputable def eulerCharDensity (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then (gaussianReal 0 1).real (Ici x)
  else (2 * Real.pi) ^ (-((k : ℝ) + 1) / 2) * aeval x (hermite (k - 1)) * Real.exp (-x ^ 2 / 2)

/-- `ρ₀` is the standard Gaussian tail `Ψ(x) = P(N(0, 1) ≥ x)`. -/
@[simp]
theorem eulerCharDensity_zero (x : ℝ) : eulerCharDensity 0 x = (gaussianReal 0 1).real (Ici x) :=
  by simp [eulerCharDensity]

/-- `ρ_{k+1}(x) = (2π)^(-(k + 2)/2) H_k(x) e^(-x²/2)`. -/
theorem eulerCharDensity_succ (k : ℕ) (x : ℝ) :
    eulerCharDensity (k + 1) x =
      (2 * Real.pi) ^ (-((k : ℝ) + 2) / 2) * aeval x (hermite k) * Real.exp (-x ^ 2 / 2) := by
  simp only [eulerCharDensity, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_succ,
    add_assoc, one_add_one_eq_two]

/-- `ρ₀(0) = Ψ(0) = 1/2`. -/
theorem eulerCharDensity_zero_zero : eulerCharDensity 0 0 = 2⁻¹ := by
  rw [eulerCharDensity_zero, measureReal_def, Probability.gaussianReal_zero_Ici_zero one_ne_zero]
  simp

/-- `ρ₁(x) = e^(-x²/2)/(2π)`, the density of the upcrossings of the level `x` by a stationary
Gaussian process with unit variance and unit second spectral moment. -/
theorem eulerCharDensity_one (x : ℝ) :
    eulerCharDensity 1 x = Real.exp (-x ^ 2 / 2) / (2 * Real.pi) := by
  have h := eulerCharDensity_succ 0 x
  rw [zero_add] at h
  rw [h]
  norm_num [Real.rpow_neg_one, div_eq_inv_mul]

/-- `ρ₂(x) = x e^(-x²/2)/(2π)^(3/2)`. -/
theorem eulerCharDensity_two (x : ℝ) :
    eulerCharDensity 2 x = x * Real.exp (-x ^ 2 / 2) / (2 * Real.pi) ^ (3 / 2 : ℝ) := by
  rw [eulerCharDensity_succ, hermite_one, aeval_X]
  have h : -((1 : ℕ) + 2 : ℝ) / 2 = -(3 / 2) := by norm_num
  rw [h, Real.rpow_neg (by positivity)]
  ring

end TauCeti

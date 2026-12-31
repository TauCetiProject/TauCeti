/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.OddSkewOrthogonal
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Pfaffian

/-!
# The Hermite ensemble at `β = 1` with an odd number of particles is Pfaffian

For an odd number `n = 2m + 1` of particles, the density of the Hermite beta ensemble at `β = 1`,
the law of the unordered eigenvalues of the Gaussian orthogonal ensemble of size `n`, is
`pf [K(xᵢ, xⱼ)] / n!` for the matrix kernel `K` of the skew-orthogonal Hermite functions for an odd
number of points at the scale of the ensemble. With `φₖ` the Hermite functions at this scale, `Kₙ`
the Hermite kernel of the ensemble at `β = 2` and `ε` the mean primitive, its upper right entry is

`K(x, y)₀₁ = Kₙ(x, y) + (n / 2) φₙ₋₁(x) (ε φₙ)(y) + φₙ₋₁(x) / ∫ φₙ₋₁`.

The first two terms are the formula for an even number of particles, that is for
`TauCeti.Probability.goeKernel`. As in that case, the `k`-point correlation functions of the
ensemble are the Pfaffians `pf [K(yᵢ, yⱼ)]` at `k` points, `K(x, x)₀₁` is the density of particles,
and the probability that no particle lies in a window `B` is the Fredholm Pfaffian of `K` on `B`.

## Main definitions

* `TauCeti.Probability.goeOddKernel m`: the matrix kernel of the ensemble of `2m + 1` particles.

## Main results

* `TauCeti.Probability.kernelPfaffian_goeOddKernel`: the density is `pf [K(xᵢ, xⱼ)] / (2m + 1)!`.
* `TauCeti.Probability.isConsistentDensity_hermiteBetaEnsemble_one_odd`,
  `TauCeti.Probability.sum_map_comp_hermiteBetaEnsemble_one_odd`: the correlation functions.
* `TauCeti.Probability.lintegral_particleCount_hermiteBetaEnsemble_one_odd`: the density of
  particles.
* `TauCeti.Probability.measureReal_hermiteBetaEnsemble_one_odd_particleCount_eq_zero`: gap
  probabilities.
* `TauCeti.Probability.goeOddKernel_apply_zero_one` and its companions: the entries of the kernel.

## References

* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 7.
* P. J. Forrester and A. Mays, *A method to calculate correlation functions for `β = 1` random
  matrices of odd size*, J. Stat. Phys. 134 (2009), 443–462.
-/

public section

noncomputable section

open MeasureTheory Matrix Real
open scoped ENNReal Nat

namespace TauCeti.Probability

variable {m k : ℕ}

/-! ### The kernel -/

/-- The **matrix kernel of the Gaussian orthogonal ensemble** of odd size `2m + 1`: the kernel of
the skew-orthogonal Hermite functions for an odd number of points, at the scale
`φₖ = TauCeti.Probability.hermiteEnsembleFunction (2 * m + 1) k` of the ensemble. -/
def goeOddKernel (m : ℕ) : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  oddSkewHermiteKernel √((2 * m + 1 : ℕ) / 2) m

/-- The defining formula of `TauCeti.Probability.goeOddKernel`. -/
theorem goeOddKernel_def (m : ℕ) :
    goeOddKernel m = oddSkewHermiteKernel √((2 * m + 1 : ℕ) / 2) m :=
  (rfl)

/-- The entries of the odd GOE kernel are measurable. -/
theorem measurable_goeOddKernel (m : ℕ) (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ goeOddKernel m p.1 p.2 σ τ :=
  measurable_oddSkewHermiteKernel _ m σ τ

/-- The odd GOE kernel is skew: `K(y, x)ᵀ = -K(x, y)`. -/
theorem goeOddKernel_transpose (m : ℕ) (x y : ℝ) :
    (goeOddKernel m y x)ᵀ = -goeOddKernel m x y := by
  rw [goeOddKernel_def, oddSkewHermiteKernel_transpose]

/-- **The upper right entry of the odd GOE kernel** of size `n = 2m + 1` is the Hermite kernel plus
two rank-one terms: `K(x, y)₀₁ = Kₙ(x, y) + (n / 2) φₙ₋₁(x) (ε φₙ)(y) + φₙ₋₁(x) / ∫ φₙ₋₁`. -/
theorem goeOddKernel_apply_zero_one (m : ℕ) (x y : ℝ) :
    goeOddKernel m x y 0 1 = hermiteKernel (2 * m + 1) x y +
      (2 * m + 1 : ℕ) / 2 * hermiteEnsembleFunction (2 * m + 1) (2 * m) x *
        meanPrimitive (hermiteEnsembleFunction (2 * m + 1) (2 * m + 1)) y +
      hermiteEnsembleFunction (2 * m + 1) (2 * m) x /
        ∫ t, hermiteEnsembleFunction (2 * m + 1) (2 * m) t := by
  rw [goeOddKernel_def, oddSkewHermiteKernel_apply_zero_one, mul_self_sqrt (by positivity),
    hermiteKernel_eq_sum]
  simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction]

/-- **The upper left entry of the odd GOE kernel** of size `n = 2m + 1` is
`K(x, y)₀₀ = ∑_{k < n} φₖ(x) φ'ₖ(y) + (n / 2) φₙ₋₁(x) φₙ(y)`. -/
theorem goeOddKernel_apply_zero_zero (m : ℕ) (x y : ℝ) :
    goeOddKernel m x y 0 0 =
      ∑ k ∈ Finset.range (2 * m + 1), hermiteEnsembleFunction (2 * m + 1) k x *
        deriv (hermiteEnsembleFunction (2 * m + 1) k) y +
      (2 * m + 1 : ℕ) / 2 * hermiteEnsembleFunction (2 * m + 1) (2 * m) x *
        hermiteEnsembleFunction (2 * m + 1) (2 * m + 1) y := by
  rw [goeOddKernel_def, oddSkewHermiteKernel_apply_zero_zero, mul_self_sqrt (by positivity)]
  simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction]

/-- **The lower right entry of the odd GOE kernel** of size `n = 2m + 1` is
`K(x, y)₁₁ = ∑_{k < n} (ε φₖ)(x) φₖ(y) + (n / 2) (ε φₙ₋₁)(x) (ε φₙ)(y)
+ ((ε φₙ₋₁)(x) - (ε φₙ₋₁)(y)) / ∫ φₙ₋₁ - sign(x - y) / 2`. -/
theorem goeOddKernel_apply_one_one (m : ℕ) (x y : ℝ) :
    goeOddKernel m x y 1 1 = ∑ k ∈ Finset.range (2 * m + 1),
        meanPrimitive (hermiteEnsembleFunction (2 * m + 1) k) x *
          hermiteEnsembleFunction (2 * m + 1) k y +
      (2 * m + 1 : ℕ) / 2 * meanPrimitive (hermiteEnsembleFunction (2 * m + 1) (2 * m)) x *
        meanPrimitive (hermiteEnsembleFunction (2 * m + 1) (2 * m + 1)) y +
      (meanPrimitive (hermiteEnsembleFunction (2 * m + 1) (2 * m)) x -
        meanPrimitive (hermiteEnsembleFunction (2 * m + 1) (2 * m)) y) /
          (∫ t, hermiteEnsembleFunction (2 * m + 1) (2 * m) t) -
      (SignType.sign (x - y) : ℝ) / 2 := by
  rw [goeOddKernel_def, oddSkewHermiteKernel_apply_one_one, mul_self_sqrt (by positivity)]
  simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction]

/-- **The lower left entry of the odd GOE kernel** is the negative of the upper right one with the
variables exchanged. -/
theorem goeOddKernel_apply_one_zero (m : ℕ) (x y : ℝ) :
    goeOddKernel m x y 1 0 = -goeOddKernel m y x 0 1 := by
  rw [goeOddKernel_def, oddSkewHermiteKernel_apply_one_zero]

/-- **The lower right entry of the odd GOE kernel is a primitive of the upper right one**, apart
from its jump on the diagonal: `K(x, y)₁₁ = ∫_y^x K(t, y)₀₁ dt - sign(x - y) / 2`. -/
theorem goeOddKernel_apply_one_one_eq_integral (m : ℕ) (x y : ℝ) :
    goeOddKernel m x y 1 1 =
      (∫ t in y..x, goeOddKernel m t y 0 1) - (SignType.sign (x - y) : ℝ) / 2 := by
  rw [goeOddKernel_def, oddSkewHermiteKernel_apply_one_one_eq_integral]

/-- The odd GOE kernel of size `2m + 1` is a Pfaffian projection kernel of rank `2m + 1`. -/
theorem isPfaffianProjectionKernel_goeOddKernel (m : ℕ) :
    IsPfaffianProjectionKernel (goeOddKernel m) volume (2 * m + 1) :=
  isPfaffianProjectionKernel_oddSkewHermiteKernel (sqrt_pos.2 (by positivity)) m

/-- The odd GOE kernel of size `2m + 1` has vanishing Pfaffians at more than `2m + 1` points. -/
theorem kernelPfaffian_goeOddKernel_eq_zero_of_lt (hk : 2 * m + 1 < k) (x : Fin k → ℝ) :
    kernelPfaffian (goeOddKernel m) x = 0 :=
  kernelPfaffian_oddSkewHermiteKernel_eq_zero_of_lt _ hk x

/-! ### The density -/

/-- **The Hermite ensemble at `β = 1` with an odd number of particles is Pfaffian**: for `2m + 1`
particles, its density times `(2m + 1)!` is the Pfaffian `pf [K(xᵢ, xⱼ)]` of the odd GOE kernel. -/
theorem kernelPfaffian_goeOddKernel (m : ℕ) (x : Fin (2 * m + 1) → ℝ) :
    kernelPfaffian (goeOddKernel m) x = (2 * m + 1)! * hermiteBetaPDFReal 1 (2 * m + 1) x := by
  obtain ⟨a, ha⟩ := exists_kernelPfaffian_oddSkewHermiteKernel_eq √((2 * m + 1 : ℕ) / 2) m
  have h := det_hermiteEnsembleFunction_mul_sign_det_vandermonde (n := 2 * m + 1)
  simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction] at h
  exact (isPfaffianProjectionKernel_goeOddKernel m).kernelPfaffian_eq_factorial_mul
    (by rw [← volume_pi, integral_hermiteBetaPDFReal one_pos])
    (fun x ↦ by rw [goeOddKernel_def, ha, mul_assoc, h, ← mul_assoc]) x

/-- The Pfaffians of the odd GOE kernel are nonnegative. -/
theorem kernelPfaffian_goeOddKernel_nonneg (m : ℕ) (y : Fin k → ℝ) :
    0 ≤ kernelPfaffian (goeOddKernel m) y := by
  rcases le_or_gt k (2 * m + 1) with hk | hk
  · exact (isPfaffianProjectionKernel_goeOddKernel m).kernelPfaffian_nonneg (fun x ↦ by
      rw [kernelPfaffian_goeOddKernel]
      exact mul_nonneg (Nat.cast_nonneg _) (hermiteBetaPDFReal_nonneg 1 _ x)) hk y
  · exact (kernelPfaffian_goeOddKernel_eq_zero_of_lt hk y).ge

/-! ### Correlation functions and gap probabilities -/

/-- The Hermite ensemble of `2m + 1` particles at `β = 1` has the consistent densities
`pf [K(yᵢ, yⱼ)]` for the odd GOE kernel `K`. -/
theorem isConsistentDensity_hermiteBetaEnsemble_one_odd (m : ℕ) :
    IsConsistentDensity (hermiteBetaEnsemble 1 (2 * m + 1)) volume
      fun _ y ↦ ENNReal.ofReal (kernelPfaffian (goeOddKernel m) y) :=
  (isPfaffianProjectionKernel_goeOddKernel m).isConsistentDensity_hermiteBetaEnsemble
    (measurable_goeOddKernel m) (fun _ hk ↦ kernelPfaffian_goeOddKernel_eq_zero_of_lt hk)
    (kernelPfaffian_goeOddKernel m)

/-- **The correlation functions of the Hermite ensemble at `β = 1` with an odd number of particles
are Pfaffians.** For `2m + 1` particles, the sum over the injective choices `a` of `k` labels of the
laws of the particles `x ∘ a` has density `pf [K(yᵢ, yⱼ)]` for the odd GOE kernel `K`. -/
theorem sum_map_comp_hermiteBetaEnsemble_one_odd (m k : ℕ) :
    ∑ a : Fin k ↪ Fin (2 * m + 1), (hermiteBetaEnsemble 1 (2 * m + 1)).map (fun x ↦ x ∘ a) =
      volume.withDensity fun y : Fin k → ℝ ↦
        ENNReal.ofReal (kernelPfaffian (goeOddKernel m) y) := by
  simpa only [volume_pi] using (isConsistentDensity_hermiteBetaEnsemble_one_odd m).sum_map_comp k

/-- **The density of particles of the Hermite ensemble at `β = 1` with an odd number of
particles.** For `2m + 1` particles, the expected number of particles in a measurable window `B` is
the integral over `B` of the diagonal `K(x, x)₀₁` of the odd GOE kernel `K`. -/
theorem lintegral_particleCount_hermiteBetaEnsemble_one_odd (m : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ x, particleCount x B ∂hermiteBetaEnsemble 1 (2 * m + 1) =
      ∫⁻ y in B, ENNReal.ofReal (goeOddKernel m y y 0 1) := by
  rw [(isConsistentDensity_hermiteBetaEnsemble_one_odd m).lintegral_particleCount hB]
  simp only [kernelPfaffian_fin_one]

/-- **Gap probabilities of the Hermite ensemble at `β = 1` with an odd number of particles.** For
`2m + 1` particles, no particle lies in the measurable window `B` with probability the Fredholm
Pfaffian of the odd GOE kernel on `B`. -/
theorem measureReal_hermiteBetaEnsemble_one_odd_particleCount_eq_zero (m : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (hermiteBetaEnsemble 1 (2 * m + 1)).real {x | particleCount x B = 0} =
      fredholmPfaffian (goeOddKernel m) (volume.restrict B) := by
  have := isProbabilityMeasure_hermiteBetaEnsemble one_pos (2 * m + 1)
  exact (isConsistentDensity_hermiteBetaEnsemble_one_odd m
    ).measureReal_particleCount_eq_zero_eq_fredholmPfaffian
      (fun _ ↦ kernelPfaffian_goeOddKernel_nonneg m) hB

end TauCeti.Probability

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.SkewOrthogonal
public import TauCeti.Probability.Pfaffian.Ensemble
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Sign

/-!
# The Hermite ensemble at `β = 1` is Pfaffian

The Hermite beta ensemble at `β = 1`, the law of the unordered eigenvalues of the Gaussian
orthogonal ensemble, has density proportional to `exp (-(n / 4) ∑ᵢ xᵢ²) ∏_{i<j} |xᵢ - xⱼ|`. For an
even number `n = 2m` of particles the absolute value of the Vandermonde determinant is the
determinant itself times `pf [sign(xⱼ - xᵢ)]`, and the density becomes `pf [K(xᵢ, xⱼ)] / n!` for the
matrix kernel `K` of the skew-orthogonal Hermite functions at the scale of the ensemble.

The `k`-point correlation functions of the ensemble are therefore the Pfaffians `pf [K(yᵢ, yⱼ)]` at
`k` points, and the probability that no particle lies in a window `B` is the Fredholm Pfaffian of
`K` on `B`. With `φₖ` the Hermite functions at the scale of the ensemble, `Kₙ` the Hermite kernel of
the ensemble at `β = 2` and `ε` the mean primitive, the upper right entry of `K` is

`K(x, y)₀₁ = Kₙ(x, y) + (n / 2) φₙ₋₁(x) (ε φₙ)(y)`,

and its diagonal is the density of particles.

## Main definitions

* `TauCeti.Probability.goeKernel m`: the matrix kernel of the ensemble of `2m` particles.

## Main results

* `TauCeti.Probability.kernelPfaffian_goeKernel`: the density is `pf [K(xᵢ, xⱼ)] / (2m)!`.
* `TauCeti.Probability.isConsistentDensity_hermiteBetaEnsemble_one`,
  `TauCeti.Probability.sum_map_comp_hermiteBetaEnsemble_one`: the correlation functions.
* `TauCeti.Probability.lintegral_particleCount_hermiteBetaEnsemble_one`: the density of particles.
* `TauCeti.Probability.measureReal_hermiteBetaEnsemble_one_particleCount_eq_zero`: gap
  probabilities.
* `TauCeti.Probability.goeKernel_apply_zero_one` and its companions: the entries of the kernel.

## References

* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier (2004),
  Chapter 7.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
* C. A. Tracy and H. Widom, *On orthogonal and symplectic matrix ensembles*,
  Comm. Math. Phys. 177 (1996), 727–754.
-/

public section

noncomputable section

open MeasureTheory Matrix Real
open scoped ENNReal Nat

namespace TauCeti.Probability

variable {m k : ℕ}

/-! ### The kernel -/

/-- The **matrix kernel of the Gaussian orthogonal ensemble** of size `2m`: the kernel of the
skew-orthogonal Hermite functions `φ'₂ₖ`, `φ₂ₖ`, `k < m`, at the scale
`φₖ = TauCeti.Probability.hermiteEnsembleFunction (2 * m) k` of the ensemble. -/
def goeKernel (m : ℕ) : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
  skewHermiteKernel √((2 * m : ℕ) / 2) m

/-- The defining formula of `TauCeti.Probability.goeKernel`. -/
theorem goeKernel_def (m : ℕ) : goeKernel m = skewHermiteKernel √((2 * m : ℕ) / 2) m :=
  (rfl)

/-- The entries of the GOE kernel are measurable. -/
theorem measurable_goeKernel (m : ℕ) (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ goeKernel m p.1 p.2 σ τ :=
  measurable_skewHermiteKernel _ m σ τ

/-- The scale of the ensemble turns the coefficient `c √m` of the rank-one terms into `m`. -/
private theorem sqrt_two_mul_div_two_mul_sqrt (m : ℕ) : √((2 * m : ℕ) / 2) * √(m : ℝ) = m := by
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero,
    mul_self_sqrt (Nat.cast_nonneg m)]

/-- **The upper right entry of the GOE kernel** of size `n = 2m` is the Hermite kernel plus a
rank-one term: `K(x, y)₀₁ = Kₙ(x, y) + (n / 2) φₙ₋₁(x) (ε φₙ)(y)`. -/
theorem goeKernel_apply_zero_one (m : ℕ) (x y : ℝ) :
    goeKernel m x y 0 1 = hermiteKernel (2 * m) x y +
      m * hermiteEnsembleFunction (2 * m) (2 * m - 1) x *
        meanPrimitive (hermiteEnsembleFunction (2 * m) (2 * m)) y := by
  rw [goeKernel_def, skewHermiteKernel_apply_zero_one, sqrt_two_mul_div_two_mul_sqrt,
    hermiteKernel_eq_sum]
  simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction]

/-- **The upper left entry of the GOE kernel** of size `n = 2m` is
`K(x, y)₀₀ = ∑_{k < n} φₖ(x) φ'ₖ(y) + (n / 2) φₙ₋₁(x) φₙ(y)`. -/
theorem goeKernel_apply_zero_zero (m : ℕ) (x y : ℝ) :
    goeKernel m x y 0 0 = ∑ k ∈ Finset.range (2 * m), hermiteEnsembleFunction (2 * m) k x *
        deriv (hermiteEnsembleFunction (2 * m) k) y +
      m * hermiteEnsembleFunction (2 * m) (2 * m - 1) x *
        hermiteEnsembleFunction (2 * m) (2 * m) y := by
  rw [goeKernel_def, skewHermiteKernel_apply_zero_zero, sqrt_two_mul_div_two_mul_sqrt]
  simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction]

/-- **The lower right entry of the GOE kernel** of size `n = 2m` is
`K(x, y)₁₁ = ∑_{k < n} (ε φₖ)(x) φₖ(y) + (n / 2) (ε φₙ₋₁)(x) (ε φₙ)(y) - sign(x - y) / 2`. -/
theorem goeKernel_apply_one_one (m : ℕ) (x y : ℝ) :
    goeKernel m x y 1 1 = ∑ k ∈ Finset.range (2 * m),
        meanPrimitive (hermiteEnsembleFunction (2 * m) k) x * hermiteEnsembleFunction (2 * m) k y +
      m * meanPrimitive (hermiteEnsembleFunction (2 * m) (2 * m - 1)) x *
        meanPrimitive (hermiteEnsembleFunction (2 * m) (2 * m)) y -
      (SignType.sign (x - y) : ℝ) / 2 := by
  rw [goeKernel_def, skewHermiteKernel_apply_one_one, sqrt_two_mul_div_two_mul_sqrt]
  simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction]

/-- **The lower left entry of the GOE kernel** of size `n = 2m` is the negative of the upper right
one with the variables exchanged: `K(x, y)₁₀ = -Kₙ(x, y) - (n / 2) (ε φₙ)(x) φₙ₋₁(y)`. -/
theorem goeKernel_apply_one_zero (m : ℕ) (x y : ℝ) :
    goeKernel m x y 1 0 = -(hermiteKernel (2 * m) x y +
      m * meanPrimitive (hermiteEnsembleFunction (2 * m) (2 * m)) x *
        hermiteEnsembleFunction (2 * m) (2 * m - 1) y) := by
  rw [goeKernel_def, skewHermiteKernel_apply_one_zero, ← goeKernel_def, goeKernel_apply_zero_one,
    hermiteKernel_comm]
  ring

/-- **The lower right entry of the GOE kernel is a primitive of the upper right one**, apart from
its jump on the diagonal: `K(x, y)₁₁ = ∫_y^x K(t, y)₀₁ dt - sign(x - y) / 2`. -/
theorem goeKernel_apply_one_one_eq_integral (m : ℕ) (x y : ℝ) :
    goeKernel m x y 1 1 =
      (∫ t in y..x, goeKernel m t y 0 1) - (SignType.sign (x - y) : ℝ) / 2 := by
  rw [goeKernel_def, skewHermiteKernel_apply_one_one_eq_integral]

/-- The GOE kernel is skew: `K(y, x)ᵀ = -K(x, y)`. -/
theorem goeKernel_transpose (m : ℕ) (x y : ℝ) : (goeKernel m y x)ᵀ = -goeKernel m x y := by
  rw [goeKernel_def, skewHermiteKernel_transpose]

/-- The GOE kernel of size `2m` is a Pfaffian projection kernel of rank `2m`. -/
theorem isPfaffianProjectionKernel_goeKernel (m : ℕ) :
    IsPfaffianProjectionKernel (goeKernel m) volume (2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- There are no functions, so the kernel does not depend on the scale.
    have h : goeKernel 0 = skewHermiteKernel 1 0 := by
      ext x y σ τ
      simp [goeKernel_def, skewHermiteKernel_def, correctedPairKernel_def, Matrix.mul_apply]
    rw [h]
    exact isPfaffianProjectionKernel_skewHermiteKernel one_pos 0
  · exact isPfaffianProjectionKernel_skewHermiteKernel (sqrt_pos.2 (by positivity)) m

/-- The GOE kernel of size `2m` has vanishing Pfaffians at more than `2m` points. -/
theorem kernelPfaffian_goeKernel_eq_zero_of_lt (hk : 2 * m < k) (x : Fin k → ℝ) :
    kernelPfaffian (goeKernel m) x = 0 :=
  kernelPfaffian_skewHermiteKernel_eq_zero_of_card_lt _ (by simpa using hk) x

/-! ### The density -/

/-- **The Hermite ensemble at `β = 1` is Pfaffian**: for an even number `2m` of particles, its
density times `(2m)!` is the Pfaffian `pf [K(xᵢ, xⱼ)]` of the GOE kernel. -/
theorem kernelPfaffian_goeKernel (m : ℕ) (x : Fin (2 * m) → ℝ) :
    kernelPfaffian (goeKernel m) x = (2 * m)! * hermiteBetaPDFReal 1 (2 * m) x := by
  -- The Pfaffian is a multiple of the density.
  obtain ⟨b, hb⟩ : ∃ b : ℝ, ∀ x : Fin (2 * m) → ℝ,
      kernelPfaffian (goeKernel m) x = b * hermiteBetaPDFReal 1 (2 * m) x := by
    obtain ⟨a, ha⟩ := exists_kernelPfaffian_skewHermiteKernel_eq √((2 * m : ℕ) / 2) m
    refine ⟨a * ((∏ i : Fin (2 * m), √(√((2 * m : ℕ) / 2)) / √((i : ℕ)! * √π)) *
      ∏ j : Fin (2 * m), √(2 * m : ℕ) ^ (j : ℕ)) * hermiteBetaPartition 1 (2 * m), fun x ↦ ?_⟩
    have he : ∏ j, rexp (-((2 * m : ℕ) * x j ^ 2 / 4)) =
        rexp (-(1 * (2 * m : ℕ) / 4) * ∑ i, x i ^ 2) := by
      rw [← exp_sum, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
    have hdet := det_hermiteEnsembleFunction x
    simp only [hermiteEnsembleFunction_eq_dilatedHermiteFunction] at hdet
    rw [goeKernel_def, ha, hdet, he, hermiteBetaPDFReal_def, hermiteBetaWeight_eq, rpow_one,
      ← det_vandermonde_mul_pfaffian_of_sign_sub (even_two_mul m) x]
    rw [mul_assoc (a * _) (hermiteBetaPartition 1 (2 * m)),
      mul_inv_cancel_left₀ (hermiteBetaPartition_pos one_pos (2 * m)).ne']
    ring
  -- Gaudin's lemma for Pfaffians evaluates the total mass, which fixes the constant.
  have hi : Integrable (fun x : Fin (2 * m) → ℝ ↦ kernelPfaffian (goeKernel m) x)
      (Measure.pi fun _ ↦ volume) := by
    simp_rw [hb, ← volume_pi]
    exact (integrable_hermiteBetaPDFReal 1 (2 * m)).const_mul b
  have h := (isPfaffianProjectionKernel_goeKernel m).integral_kernelPfaffian hi le_rfl
  simp_rw [hb, ← volume_pi, integral_const_mul, integral_hermiteBetaPDFReal one_pos, mul_one,
    Nat.descFactorial_self] at h
  rw [hb, h]

/-- The Pfaffians of the GOE kernel are nonnegative. -/
theorem kernelPfaffian_goeKernel_nonneg (m : ℕ) (y : Fin k → ℝ) :
    0 ≤ kernelPfaffian (goeKernel m) y := by
  rcases le_or_gt k (2 * m) with hk | hk
  · exact (isPfaffianProjectionKernel_goeKernel m).kernelPfaffian_nonneg (fun x ↦ by
      rw [kernelPfaffian_goeKernel]
      exact mul_nonneg (Nat.cast_nonneg _) (hermiteBetaPDFReal_nonneg 1 _ x)) hk y
  · exact (kernelPfaffian_goeKernel_eq_zero_of_lt hk y).ge

/-! ### Correlation functions and gap probabilities -/

/-- The Hermite ensemble of `2m` particles at `β = 1` has the consistent densities
`pf [K(yᵢ, yⱼ)]` for the GOE kernel `K`. -/
theorem isConsistentDensity_hermiteBetaEnsemble_one (m : ℕ) :
    IsConsistentDensity (hermiteBetaEnsemble 1 (2 * m)) volume
      fun _ y ↦ ENNReal.ofReal (kernelPfaffian (goeKernel m) y) := by
  have hcard : Fintype.card (Fin (2 * m)) = 2 * m := Fintype.card_fin _
  have h := (hcard.symm ▸ isPfaffianProjectionKernel_goeKernel m :
    IsPfaffianProjectionKernel (goeKernel m) volume (Fintype.card (Fin (2 * m)))
    ).isConsistentDensity (measurable_goeKernel m) (kernelPfaffian_goeKernel_nonneg m)
    fun k hk x ↦ kernelPfaffian_goeKernel_eq_zero_of_lt (hcard ▸ hk) x
  convert h using 1
  have hf : ((2 * m)! : ℝ≥0∞) ≠ 0 := by exact_mod_cast (2 * m).factorial_ne_zero
  rw [hcard, hermiteBetaEnsemble_def, ← volume_pi, ← withDensity_smul _
    (measurable_kernelPfaffian (measurable_goeKernel m)).ennreal_ofReal]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, kernelPfaffian_goeKernel, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.inv_mul_cancel_left hf (ENNReal.natCast_ne_top _),
    hermiteBetaPDF_def]

/-- **The correlation functions of the Hermite ensemble at `β = 1` are Pfaffians.** For `2m`
particles, the sum over the injective choices `a` of `k` labels of the laws of the particles
`x ∘ a` has density `pf [K(yᵢ, yⱼ)]` for the GOE kernel `K`. -/
theorem sum_map_comp_hermiteBetaEnsemble_one (m k : ℕ) :
    ∑ a : Fin k ↪ Fin (2 * m), (hermiteBetaEnsemble 1 (2 * m)).map (fun x ↦ x ∘ a) =
      volume.withDensity fun y : Fin k → ℝ ↦ ENNReal.ofReal (kernelPfaffian (goeKernel m) y) := by
  simpa only [volume_pi] using (isConsistentDensity_hermiteBetaEnsemble_one m).sum_map_comp k

/-- **The density of particles of the Hermite ensemble at `β = 1`.** For `2m` particles, the
expected number of particles in a measurable window `B` is the integral over `B` of the diagonal
`K(x, x)₀₁` of the GOE kernel `K`. -/
theorem lintegral_particleCount_hermiteBetaEnsemble_one (m : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    ∫⁻ x, particleCount x B ∂hermiteBetaEnsemble 1 (2 * m) =
      ∫⁻ y in B, ENNReal.ofReal (goeKernel m y y 0 1) := by
  rw [(isConsistentDensity_hermiteBetaEnsemble_one m).lintegral_particleCount hB]
  simp only [kernelPfaffian_fin_one]

/-- **Gap probabilities of the Hermite ensemble at `β = 1`.** For `2m` particles, no particle lies
in the measurable window `B` with probability the Fredholm Pfaffian of the GOE kernel on `B`. -/
theorem measureReal_hermiteBetaEnsemble_one_particleCount_eq_zero (m : ℕ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (hermiteBetaEnsemble 1 (2 * m)).real {x | particleCount x B = 0} =
      fredholmPfaffian (goeKernel m) (volume.restrict B) := by
  have := isProbabilityMeasure_hermiteBetaEnsemble one_pos (2 * m)
  exact (isConsistentDensity_hermiteBetaEnsemble_one m
    ).measureReal_particleCount_eq_zero_eq_fredholmPfaffian
      (fun _ ↦ kernelPfaffian_goeKernel_nonneg m) hB

end TauCeti.Probability

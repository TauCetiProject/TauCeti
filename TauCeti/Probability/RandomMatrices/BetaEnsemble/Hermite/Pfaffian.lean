/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.SkewOrthogonal
public import TauCeti.Probability.Pfaffian.Ensemble
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Determinantal
import TauCeti.Analysis.Calculus.Deriv.AffineProfile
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

About a point `a` and with a step `h`, the kernel is rescaled to `D K(a + h x, a + h y) D` with
`D = diag(h, 1)`: the Jacobian `hᵏ` of the change of variables is distributed over the two sides of
the kernel, which is the normalization in which the kernel has a scaling limit.

## Main definitions

* `TauCeti.Probability.goeKernel m`: the matrix kernel of the ensemble of `2m` particles.
* `TauCeti.Probability.goeRescaledKernel m a h`: the kernel rescaled about `a` with step `h`.

## Main results

* `TauCeti.Probability.kernelPfaffian_goeKernel`: the density is `pf [K(xᵢ, xⱼ)] / (2m)!`.
* `TauCeti.Probability.isConsistentDensity_hermiteBetaEnsemble_one`,
  `TauCeti.Probability.sum_map_comp_hermiteBetaEnsemble_one`: the correlation functions.
* `TauCeti.Probability.lintegral_particleCount_hermiteBetaEnsemble_one`: the density of particles.
* `TauCeti.Probability.measureReal_hermiteBetaEnsemble_one_particleCount_eq_zero`: gap
  probabilities.
* `TauCeti.Probability.measureReal_hermiteBetaEnsemble_one_forall_mem`: the probability that all
  particles lie in a set, as an integral of the Pfaffian of the kernel.
* `TauCeti.Probability.goeKernel_apply_zero_one` and its companions: the entries of the kernel.
* `TauCeti.Probability.hasDerivAt_goeKernel_zero_one`,
  `TauCeti.Probability.hasDerivAt_goeRescaledKernel_zero_one`: the upper left entry of the kernel,
  and of the rescaled kernel, is the derivative of the upper right one in the second variable.
* `TauCeti.Probability.goeKernel_apply_one_one_eq_integral`: the lower right entry of the kernel is
  a primitive of the upper right one in the first variable, minus `sign(x - y) / 2`.
* `TauCeti.Probability.goeRescaledKernel_apply_one_one_eq_integral`: the same for the rescaled
  kernel with step `h`, where the subtracted term is `sign(h (x - y)) / 2`.
* `TauCeti.Probability.exists_forall_norm_goeRescaledKernel_le`: the rescaled kernel is bounded on
  compact sets.
* `TauCeti.Probability.kernelPfaffian_goeRescaledKernel`: the Pfaffians of the rescaled kernel.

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

/-- **The upper left entry of the GOE kernel is the derivative of the upper right one** in the
second variable. -/
theorem hasDerivAt_goeKernel_zero_one (m : ℕ) (x y : ℝ) :
    HasDerivAt (fun y ↦ goeKernel m x y 0 1) (goeKernel m x y 0 0) y := by
  rw [goeKernel_def]
  exact hasDerivAt_skewHermiteKernel_zero_one _ m x y

/-- The upper right entry of the GOE kernel is continuous. -/
theorem continuous_goeKernel_zero_one (m : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ goeKernel m p.1 p.2 0 1 := by
  rw [goeKernel_def]
  exact continuous_skewHermiteKernel_zero_one _ m

/-- The upper left entry of the GOE kernel is continuous. -/
theorem continuous_goeKernel_zero_zero (m : ℕ) :
    Continuous fun p : ℝ × ℝ ↦ goeKernel m p.1 p.2 0 0 := by
  rw [goeKernel_def]
  exact continuous_skewHermiteKernel_zero_zero _ m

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

/-- The probability that all `2m` particles of the Hermite ensemble at `β = 1` lie in a set `B` is
the integral over `B²ᵐ` of `pf [K(xᵢ, xⱼ)] / (2m)!` for the GOE kernel `K`. -/
theorem measureReal_hermiteBetaEnsemble_one_forall_mem (m : ℕ) (B : Set ℝ) :
    (hermiteBetaEnsemble 1 (2 * m)).real {x | ∀ i, x i ∈ B} = ((2 * m)! : ℝ)⁻¹ *
      ∫ x : Fin (2 * m) → ℝ, kernelPfaffian (goeKernel m) x
        ∂Measure.pi fun _ ↦ volume.restrict B := by
  have hset : {x : Fin (2 * m) → ℝ | ∀ i, x i ∈ B} = Set.univ.pi fun _ ↦ B := by ext; simp
  have hf : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- `withDensity_apply'` holds for every set, so that `B` need not be measurable.
  rw [hset, hermiteBetaEnsemble_def, funext (hermiteBetaPDF_def 1 (2 * m)), measureReal_def,
    withDensity_apply', ← integral_eq_lintegral_of_nonneg_ae
      (.of_forall (hermiteBetaPDFReal_nonneg 1 _))
      (measurable_hermiteBetaPDFReal 1 _).aestronglyMeasurable, volume_pi, Measure.restrict_pi_pi]
  simp only [kernelPfaffian_goeKernel, integral_const_mul, inv_mul_cancel_left₀ hf]

/-! ### The rescaled kernel -/

/-- The **rescaled matrix kernel of the GOE** of size `2m`, about the point `a` with step `h`:
`D K(a + h x, a + h y) D`, where `K` is the GOE kernel and `D = diag(h, 1)`. For `h > 0` its
Pfaffians are the correlation functions of the rescaled eigenvalues `(λᵢ - a) / h`. -/
def goeRescaledKernel (m : ℕ) (a h x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![h, 1] * goeKernel m (a + h * x) (a + h * y) * diagonal ![h, 1]

/-- The defining formula of `TauCeti.Probability.goeRescaledKernel`. -/
theorem goeRescaledKernel_def (m : ℕ) (a h x y : ℝ) : goeRescaledKernel m a h x y =
    diagonal ![h, 1] * goeKernel m (a + h * x) (a + h * y) * diagonal ![h, 1] :=
  (rfl)

/-- The entries of the rescaled GOE kernel. -/
theorem goeRescaledKernel_apply (m : ℕ) (a h x y : ℝ) (σ τ : Fin 2) :
    goeRescaledKernel m a h x y σ τ =
      ![h, 1] σ * goeKernel m (a + h * x) (a + h * y) σ τ * ![h, 1] τ := by
  rw [goeRescaledKernel_def, mul_diagonal, diagonal_mul]

/-- The rescaled GOE kernel is skew. -/
theorem goeRescaledKernel_transpose (m : ℕ) (a h x y : ℝ) :
    (goeRescaledKernel m a h y x)ᵀ = -goeRescaledKernel m a h x y := by
  simp only [goeRescaledKernel_def, transpose_mul, diagonal_transpose, goeKernel_transpose,
    Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

/-- The lower left entry of the rescaled GOE kernel is the negative of the upper right one with the
variables exchanged. -/
@[simp]
theorem goeRescaledKernel_apply_one_zero (m : ℕ) (a h x y : ℝ) :
    goeRescaledKernel m a h x y 1 0 = -goeRescaledKernel m a h y x 0 1 := by
  have := congrFun₂ (goeRescaledKernel_transpose m a h x y) 1 0
  rw [transpose_apply, Matrix.neg_apply] at this
  rw [this, neg_neg]

/-- The upper left entry of the rescaled GOE kernel is the derivative of the upper right one in the
second variable. -/
theorem hasDerivAt_goeRescaledKernel_zero_one (m : ℕ) (a h x y : ℝ) :
    HasDerivAt (fun y ↦ goeRescaledKernel m a h x y 0 1) (goeRescaledKernel m a h x y 0 0) y := by
  simp only [goeRescaledKernel_apply, cons_val_zero, cons_val_one, mul_one]
  refine ((hasDerivAt_goeKernel_zero_one m (a + h * x) (a + h * y)).comp_const_add_mul.const_mul
    h).congr_deriv ?_
  simp only [smul_eq_mul]
  ring

/-- The upper right entry of the rescaled GOE kernel is continuous. -/
theorem continuous_goeRescaledKernel_zero_one (m : ℕ) (a h : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ goeRescaledKernel m a h p.1 p.2 0 1 := by
  simp only [goeRescaledKernel_apply]
  exact (((continuous_goeKernel_zero_one m).comp (f := fun p : ℝ × ℝ ↦ (a + h * p.1, a + h * p.2))
    (by fun_prop)).const_mul _).mul_const _

/-- The upper left entry of the rescaled GOE kernel is continuous. -/
theorem continuous_goeRescaledKernel_zero_zero (m : ℕ) (a h : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ goeRescaledKernel m a h p.1 p.2 0 0 := by
  simp only [goeRescaledKernel_apply]
  exact (((continuous_goeKernel_zero_zero m).comp (f := fun p : ℝ × ℝ ↦ (a + h * p.1, a + h * p.2))
    (by fun_prop)).const_mul _).mul_const _

/-- **The lower right entry of the rescaled GOE kernel is a primitive of the upper right one** in
the first variable, apart from its jump `-sign(h (x - y)) / 2` on the diagonal. The step `h` is an
arbitrary real number; for `h > 0` the jump is `-sign(x - y) / 2`. -/
theorem goeRescaledKernel_apply_one_one_eq_integral (m : ℕ) (a h x y : ℝ) :
    goeRescaledKernel m a h x y 1 1 =
      (∫ t in y..x, goeRescaledKernel m a h t y 0 1) - (SignType.sign (h * (x - y)) : ℝ) / 2 := by
  simp only [goeRescaledKernel_apply, cons_val_zero, cons_val_one, mul_one, one_mul]
  rw [goeKernel_apply_one_one_eq_integral, add_sub_add_left_eq_sub, ← mul_sub,
    intervalIntegral.integral_const_mul]
  exact congrArg (· - _) (intervalIntegral.smul_integral_comp_add_mul
    (fun t ↦ goeKernel m t (a + h * y) 0 1) _ _).symm

/-- The entries of the rescaled GOE kernel have a common bound on `[-R, R]²`, for every real step
`h`. -/
theorem exists_forall_norm_goeRescaledKernel_le (m : ℕ) (a h R : ℝ) :
    ∃ C, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R, ∀ σ τ,
      ‖goeRescaledKernel m a h x y σ τ‖ ≤ C := by
  suffices key : ∀ σ τ, ∃ C, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R,
      ‖goeRescaledKernel m a h x y σ τ‖ ≤ C by
    choose C hC using key
    obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin 2 × Fin 2 ↦ C p.1 p.2
    exact ⟨M, fun x hx y hy σ τ ↦ (hC σ τ x hx y hy).trans (hM (σ, τ))⟩
  intro σ τ
  have hc {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
      ∃ C, ∀ x ∈ Set.Icc (-R) R, ∀ y ∈ Set.Icc (-R) R, ‖f (x, y)‖ ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
      (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨C, fun x hx y hy ↦ hC (x, y) ⟨hx, hy⟩⟩
  obtain ⟨C, hC⟩ := hc (continuous_goeRescaledKernel_zero_one m a h)
  fin_cases σ <;> fin_cases τ
  · exact hc (continuous_goeRescaledKernel_zero_zero m a h)
  · exact ⟨C, hC⟩
  · exact ⟨C, fun x hx y hy ↦ by simpa using hC y hy x hx⟩
  · refine ⟨C * (2 * R) + 1 / 2, fun x hx y hy ↦ ?_⟩
    simp only [Fin.mk_one, goeRescaledKernel_apply_one_one_eq_integral]
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC x hx y hy)
    refine (norm_sub_le _ _).trans (add_le_add ?_ (abs_sign_div_two_le _))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
      hC t (Set.uIcc_subset_Icc hy hx (Set.uIoc_subset_uIcc ht)) y hy).trans ?_
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (by linarith [abs_le.2 hx, abs_le.2 hy])) hC0

/-- The entries of the rescaled GOE kernel are measurable. -/
theorem measurable_goeRescaledKernel (m : ℕ) (a h : ℝ) (σ τ : Fin 2) :
    Measurable fun p : ℝ × ℝ ↦ goeRescaledKernel m a h p.1 p.2 σ τ := by
  simp only [goeRescaledKernel_apply]
  exact (((measurable_goeKernel m σ τ).comp (f := fun p : ℝ × ℝ ↦ (a + h * p.1, a + h * p.2))
    (by fun_prop)).const_mul _).mul_const _

/-- The Pfaffians of the rescaled GOE kernel at `k` points are `hᵏ` times those of the GOE
kernel. -/
theorem kernelPfaffian_goeRescaledKernel (m : ℕ) (a h : ℝ) (x : Fin k → ℝ) :
    kernelPfaffian (goeRescaledKernel m a h) x =
      h ^ k * kernelPfaffian (goeKernel m) fun i ↦ a + h * x i := by
  have hK : goeRescaledKernel m a h = fun x y ↦
      diagonal ![h, 1] * goeKernel m (a + h * x) (a + h * y) * diagonal ![h, 1] :=
    funext₂ (goeRescaledKernel_def m a h)
  rw [hK, kernelPfaffian_diagonal_mul_mul_diagonal (fun _ ↦ ![h, 1])
    fun x y ↦ goeKernel m (a + h * x) (a + h * y),
    kernelPfaffian_comp (goeKernel m) fun x ↦ a + h * x]
  simp [Function.comp_def]

/-- For a step `h ≥ 0`, the Pfaffians of the rescaled GOE kernel are nonnegative. -/
theorem kernelPfaffian_goeRescaledKernel_nonneg (m : ℕ) (a : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (x : Fin k → ℝ) : 0 ≤ kernelPfaffian (goeRescaledKernel m a h) x := by
  rw [kernelPfaffian_goeRescaledKernel]
  exact mul_nonneg (pow_nonneg hh k) (kernelPfaffian_goeKernel_nonneg m _)

end TauCeti.Probability

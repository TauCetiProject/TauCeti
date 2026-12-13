/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Bochner.BochnerTheorem
public import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.PositiveDefinite.Strict
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The Bochner measure of a Gaussian

This file identifies the measure in Bochner's theorem for the Gaussian positive-definite
function

`a ↦ exp (-c ‖a‖²)`.

With the Fourier convention `exp (-2πi⟪a, q⟫)`, its representing measure is the image of the
standard Gaussian under the dilation

`q ↦ (√(2c) / (2π)) q`.

The endpoint `c = 0` is included: the dilation is then constant, so its image is the Dirac mass at
the origin, representing the constant function `1`.

For `c > 0` the dilation is a homeomorphism, so the representing measure charges every nonempty
open set; by the strict form of Bochner's theorem the Gaussian kernel `exp (-c ‖a - b‖²)` is then
strictly positive definite, on every real inner product space (finite sets of points span
finite-dimensional subspaces). For `c = 0` it is the constant kernel `1`, which is not strictly
positive definite on a nonzero space.

## Main declarations

* `TauCeti.integral_fourierAtom_map_smul_stdGaussian`: the Fourier transform of the dilated
  standard Gaussian.
* `TauCeti.map_smul_stdGaussian_eq_bochnerMeasure_cexp_neg_mul_sq_norm`: identification with the
  canonical measure chosen by Bochner's theorem.
* `TauCeti.map_smul_stdGaussian_eq_bochnerMeasure_cexp_neg_sq_norm`: the specialization `c = 1`.
* `TauCeti.posDef_cexp_neg_mul_sq_norm`, `TauCeti.posDef_exp_neg_mul_sq_norm`: for `c > 0` the
  complex and real Gaussian kernels `exp (-c ‖a - b‖²)` are strictly positive definite.

## References

* W. Rudin, *Fourier Analysis on Groups* (1962), Chapter 1.
* H. Wendland, *Scattered Data Approximation*, Cambridge University Press (2005), Theorem 6.10,
  p. 74.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Complex
open scoped ComplexOrder

namespace TauCeti

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Fourier-convention transform of the standard Gaussian dilated by `√(2c) / (2π)` is
`a ↦ exp (-c ‖a‖²)`. -/
theorem integral_fourierAtom_map_smul_stdGaussian {c : ℝ} (hc : 0 ≤ c) (a : V) :
    ∫ q, fourierAtom a q
        ∂(stdGaussian V).map ((Real.sqrt (2 * c) / (2 * Real.pi)) • ·) =
      Complex.exp (-(c * ‖a‖ ^ 2 : ℝ)) := by
  have hscale :
      (Real.sqrt (2 * c) / (2 * Real.pi)) * (-2 * Real.pi) = -Real.sqrt (2 * c) := by
    field_simp [Real.pi_ne_zero]
  rw [integral_fourierAtom_eq_charFun_neg_two_pi_smul,
    MeasureTheory.charFun_map_smul, smul_smul, hscale, neg_smul, charFun_neg,
    charFun_stdGaussian_sqrt_smul hc]
  simp only [← Complex.exp_conj, map_neg, Complex.conj_ofReal]

/-- The Bochner measure of `a ↦ exp (-c ‖a‖²)` is the standard Gaussian dilated by
`√(2c) / (2π)`. -/
theorem map_smul_stdGaussian_eq_bochnerMeasure_cexp_neg_mul_sq_norm {c : ℝ} (hc : 0 ≤ c) :
    (stdGaussian V).map ((Real.sqrt (2 * c) / (2 * Real.pi)) • ·) =
      bochnerMeasure (fun a : V => Complex.exp (-(c * ‖a‖ ^ 2 : ℝ))) :=
  eq_bochnerMeasure _ fun a => (integral_fourierAtom_map_smul_stdGaussian hc a).symm

/-- The Bochner measure of the Gaussian acceptance example `a ↦ exp (-‖a‖²)` is the standard
Gaussian dilated by `√2 / (2π)`. -/
theorem map_smul_stdGaussian_eq_bochnerMeasure_cexp_neg_sq_norm :
    (stdGaussian V).map ((Real.sqrt 2 / (2 * Real.pi)) • ·) =
      bochnerMeasure (fun a : V => Complex.exp (-(‖a‖ ^ 2 : ℝ))) := by
  simpa only [one_mul, mul_one] using
    (map_smul_stdGaussian_eq_bochnerMeasure_cexp_neg_mul_sq_norm (V := V) (c := 1) zero_le_one)

end FiniteDimensional

/-! ### Strict positive definiteness -/

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The Gaussian kernel is strictly positive definite**: for `c > 0` the kernel
`(a, b) ↦ exp (-c ‖a - b‖²)` is strictly positive definite on every real inner product space.
Wendland, *Scattered Data Approximation*, Theorem 6.10. For `c = 0` it is the constant kernel `1`,
which is not strictly positive definite unless the space is zero. -/
theorem posDef_cexp_neg_mul_sq_norm {c : ℝ} (hc : 0 < c) :
    Matrix.PosDef fun a b : V => Complex.exp (-(c * ‖a - b‖ ^ 2 : ℝ)) := by
  -- Finitely many points lie in a finite-dimensional subspace, where the kernel is the Gaussian
  -- kernel of the subspace.
  refine (Matrix.posDef_iff_submatrix_of_forall_finset
    (fun W : {W : Submodule ℝ V // FiniteDimensional ℝ W} ↦ ((↑) : W.val → V))
    (fun _ ↦ Subtype.val_injective)
    (fun s ↦ ⟨⟨Submodule.span ℝ s, .span_of_finite ℝ s.finite_toSet⟩,
      fun x hx ↦ ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩⟩)).2 fun W ↦ ?_
  have := W.property
  let _ : MeasurableSpace W.val := borel W.val
  have : BorelSpace W.val := ⟨rfl⟩
  -- On the subspace, the Bochner measure of the kernel, the standard Gaussian dilated by
  -- `r = √(2c) / (2π) ≠ 0`, charges every nonempty open set, so strict Bochner applies.
  set r := Real.sqrt (2 * c) / (2 * Real.pi)
  have hr : r ≠ 0 := by positivity
  have : ((stdGaussian W.val).map (r • ·)).IsOpenPosMeasure :=
    (continuous_const_smul _).isOpenPosMeasure_map fun v ↦ ⟨_, smul_inv_smul₀ hr v⟩
  have h := Measure.posDef_of_interior_support_nonempty ((stdGaussian W.val).map (r • ·))
    (by rw [Measure.support_eq_univ, interior_univ]; exact Set.univ_nonempty)
  simp only [r, integral_fourierAtom_map_smul_stdGaussian hc.le] at h
  refine (congrArg Matrix.PosDef ?_).mpr h
  ext a b
  -- The kernel is a bare function rather than a `Matrix.of` term, so `Matrix.submatrix_apply`
  -- does not match; the submatrix entry is the kernel at the coerced points by definition.
  change Complex.exp (-(c * ‖(a : V) - b‖ ^ 2 : ℝ)) = _
  rw [← Submodule.coe_sub, Submodule.norm_coe]

/-- For `c > 0` the real Gaussian kernel `(a, b) ↦ exp (-c ‖a - b‖²)` is strictly positive
definite on every real inner product space. This is the real form of
`posDef_cexp_neg_mul_sq_norm`. -/
theorem posDef_exp_neg_mul_sq_norm {c : ℝ} (hc : 0 < c) :
    Matrix.PosDef fun a b : V => Real.exp (-(c * ‖a - b‖ ^ 2)) := by
  refine (posDef_ofReal_iff fun v : V ↦ Real.exp (-(c * ‖v‖ ^ 2))).1 ?_
  simpa only [Complex.ofReal_exp, Complex.ofReal_neg] using posDef_cexp_neg_mul_sq_norm (V := V) hc

end General

end TauCeti

end

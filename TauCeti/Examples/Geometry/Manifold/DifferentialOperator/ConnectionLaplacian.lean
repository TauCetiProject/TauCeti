/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Differential
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Circle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian

/-!
# Checks for the connection Laplacian and the two symbol conventions

Concrete computations testing the sign conventions of the rough Laplacian
`∇*∇ σ = -tr_g ∇²σ` (`CovariantDerivative.roughLaplacian`) and of the geometric and Fourier
principal symbols of differential operators.

* **The rough Laplacian of the circle.** On the unit circle `S¹ ⊂ ℂ` with its round metric, take
  the canonical flat connection `∇ = d` on the trivial line bundle
  (`CovariantDerivative.trivial`). In the angle `z = e^(ix)`, the Fourier mode `e^(ikx) = z ^ k`
  has real part `cos (kx)` and imaginary part `sin (kx)`, and both are eigenfunctions of `∇*∇`
  with eigenvalue `k²`: `∇*∇ cos (kx) = k² cos (kx)` and `∇*∇ sin (kx) = k² sin (kx)`
  (`roughLaplacian_trivial_cos`, `roughLaplacian_trivial_sin`). Since `∇*∇ = -Δ` on functions
  (`CovariantDerivative.roughLaplacian_trivial`), this is `Δ (L (z ^ k)) = -k² L (z ^ k)` for
  real-linear forms `L` (`TauCeti.laplaceBeltrami_clm_pow_coe_circle`). The modes `k = 0, 1, 2`
  have eigenvalues `0, 1, 4` (`roughLaplacian_trivial_cos_zero`, `roughLaplacian_trivial_cos_one`,
  `roughLaplacian_trivial_cos_two`): the rough Laplacian is nonnegative, unlike `Δ`, and kills
  only the constants among these modes.
* **The geometric and Fourier symbols of `∂²`.** On the real line, the geometric principal symbol
  of `∂²`, defined by iterated commutators with multiplication operators
  (`TauCeti.smoothPrincipalSymbol`), is `ξ ↦ ξ(1)²` (`smoothPrincipalSymbol_deriv_sq`), so at the
  covector `ξ = 2 dx` it is `4` (`smoothPrincipalSymbol_deriv_sq_of_apply_one_eq_two`). In the
  Fourier convention `σ_F(∂ⱼ) = i ξⱼ`, the operator `∂² = Δ` on `ℝ¹` is the quantization of the
  classical symbol `-(‖ξ‖²)`, the negative of `TauCeti.ClassicalSymbol.negLaplacian`
  (`quantizeSchwartzValue_neg_negLaplacian_one`), whose principal symbol is `-‖ξ‖²`
  (`coefficient_principal_neg_negLaplacian_one`). At `ξ = 2` it is `-4`
  (`coefficient_principal_neg_negLaplacian_one_two`): an operator of order `2` gains the factor
  `i² = -1` in passing from the geometric to the Fourier convention.

## References

* P. B. Gilkey, *The spectral geometry of operators of Dirac and Laplace type*, in Handbook of
  Global Analysis, Elsevier, 2008, §2 (the rough Laplacian and the leading symbol).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, second edition, Springer
  (2001), Chapter I, §1 (the symbol of a differential operator in the Fourier convention).
-/

public section

noncomputable section

open Metric CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold SchwartzMap

namespace TauCeti.ConnectionLaplacianExample

attribute [local instance] finrank_real_complex_fact'

/-! ### The rough Laplacian of the circle -/

section Circle

/-- **The Fourier modes of the circle are eigenfunctions of the rough Laplacian.** For the flat
connection `d` on the trivial line bundle of the unit circle and a real-linear form `L` on `ℂ`,
`∇*∇ (L (z ^ k)) = k² L (z ^ k)`. -/
theorem roughLaplacian_trivial_clm_pow_coe (L : ℂ →L[ℝ] ℝ) (k : ℕ) (z : sphere (0 : ℂ) 1) :
    (trivial ℝ).roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1))
        (fun q : sphere (0 : ℂ) 1 ↦ L ((q : ℂ) ^ k)) z =
      (k ^ 2 : ℝ) * L ((z : ℂ) ^ k) := by
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun q : sphere (0 : ℂ) 1 ↦ L ((q : ℂ) ^ k) :=
    (L.contDiff.comp (contDiff_id.pow k)).contMDiff.comp contMDiff_coe_sphere
  rw [roughLaplacian_trivial hf, laplaceBeltrami_clm_pow_coe_circle, neg_mul, neg_neg]

/-- At the point `z = e^(ix)` of the circle, the real part of `z ^ k` is `cos (kx)`. -/
theorem re_pow_eq_cos (k : ℕ) {x : ℝ} {z : sphere (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (x * Complex.I)) : ((z : ℂ) ^ k).re = Real.cos (k * x) := by
  rw [hz, ← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- At the point `z = e^(ix)` of the circle, the imaginary part of `z ^ k` is `sin (kx)`. -/
theorem im_pow_eq_sin (k : ℕ) {x : ℝ} {z : sphere (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (x * Complex.I)) : ((z : ℂ) ^ k).im = Real.sin (k * x) := by
  rw [hz, ← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

/-- **`∇*∇ cos (kx) = k² cos (kx)`** on the circle, for the flat connection `d` on the trivial line
bundle: the function `cos (kx)` is the real part of `z ^ k` at `z = e^(ix)`. -/
theorem roughLaplacian_trivial_cos (k : ℕ) {x : ℝ} {z : sphere (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (x * Complex.I)) :
    (trivial ℝ).roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1))
        (fun q : sphere (0 : ℂ) 1 ↦ ((q : ℂ) ^ k).re) z =
      (k ^ 2 : ℝ) * Real.cos (k * x) := by
  rw [← re_pow_eq_cos k hz]
  exact roughLaplacian_trivial_clm_pow_coe Complex.reCLM k z

/-- **`∇*∇ sin (kx) = k² sin (kx)`** on the circle, for the flat connection `d` on the trivial line
bundle: the function `sin (kx)` is the imaginary part of `z ^ k` at `z = e^(ix)`. -/
theorem roughLaplacian_trivial_sin (k : ℕ) {x : ℝ} {z : sphere (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (x * Complex.I)) :
    (trivial ℝ).roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1))
        (fun q : sphere (0 : ℂ) 1 ↦ ((q : ℂ) ^ k).im) z =
      (k ^ 2 : ℝ) * Real.sin (k * x) := by
  rw [← im_pow_eq_sin k hz]
  exact roughLaplacian_trivial_clm_pow_coe Complex.imCLM k z

/-- The mode `k = 0` is the constant `1`, with eigenvalue `0`: `∇*∇ 1 = 0`. -/
theorem roughLaplacian_trivial_cos_zero {x : ℝ} {z : sphere (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (x * Complex.I)) :
    (trivial ℝ).roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1))
        (fun q : sphere (0 : ℂ) 1 ↦ ((q : ℂ) ^ 0).re) z = 0 := by
  simpa using roughLaplacian_trivial_cos 0 hz

/-- The mode `k = 1` has eigenvalue `1`: `∇*∇ cos x = cos x`. -/
theorem roughLaplacian_trivial_cos_one {x : ℝ} {z : sphere (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (x * Complex.I)) :
    (trivial ℝ).roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1))
        (fun q : sphere (0 : ℂ) 1 ↦ ((q : ℂ) ^ 1).re) z = Real.cos x := by
  simpa using roughLaplacian_trivial_cos 1 hz

/-- The mode `k = 2` has eigenvalue `4`: `∇*∇ cos (2x) = 4 cos (2x)`. -/
theorem roughLaplacian_trivial_cos_two {x : ℝ} {z : sphere (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (x * Complex.I)) :
    (trivial ℝ).roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1))
        (fun q : sphere (0 : ℂ) 1 ↦ ((q : ℂ) ^ 2).re) z = 4 * Real.cos (2 * x) := by
  rw [roughLaplacian_trivial_cos 2 hz]
  norm_num

end Circle

/-! ### The geometric and Fourier symbols of `∂²` -/

section Symbol

/-- The operator `∂²` on the smooth functions of the real line, as the coordinate monomial `∂^2` in
the direction `1`. -/
theorem multiIndexDeriv_lineDerivation_one_single_two_apply (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    multiIndexDeriv (fun _ : Unit ↦ lineDerivation ℝ (1 : ℝ))
        (fun _ _ ↦ commute_lineDerivation _ _) (Pi.single () 2) f =
      lineDerivation ℝ (1 : ℝ) (lineDerivation ℝ (1 : ℝ) f) := by
  rw [multiIndexDeriv_single, pow_two]
  rfl

/-- **The geometric principal symbol of `∂²`** on the real line is `ξ ↦ ξ(1)²`. -/
theorem smoothPrincipalSymbol_deriv_sq (x : ℝ) (ξ : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) :
    smoothPrincipalSymbol 𝓘(ℝ, ℝ) BoundarylessManifold.isInteriorPoint
      ⟨multiIndexDeriv (fun _ : Unit ↦ lineDerivation ℝ (1 : ℝ))
          (fun _ _ ↦ commute_lineDerivation _ _) (Pi.single () 2),
        multiIndexDeriv_mem_differentialOperators _ _ _⟩ ξ = ξ 1 ^ 2 := by
  rw [smoothPrincipalSymbol_multiIndexDeriv]
  simp only [Finset.univ_unique, Finset.prod_singleton, Pi.single_eq_same]
  rfl

/-- At the covector `ξ = 2 dx` the geometric principal symbol of `∂²` is `4`. -/
theorem smoothPrincipalSymbol_deriv_sq_of_apply_one_eq_two (x : ℝ)
    {ξ : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ} (hξ : ξ 1 = 2) :
    smoothPrincipalSymbol 𝓘(ℝ, ℝ) BoundarylessManifold.isInteriorPoint
      ⟨multiIndexDeriv (fun _ : Unit ↦ lineDerivation ℝ (1 : ℝ))
          (fun _ _ ↦ commute_lineDerivation _ _) (Pi.single () 2),
        multiIndexDeriv_mem_differentialOperators _ _ _⟩ ξ = 4 := by
  rw [smoothPrincipalSymbol_deriv_sq, hξ]
  norm_num

open Laplacian in
/-- On `ℝ¹`, the operator `∂² = Δ` is the quantization of the classical symbol `-(‖ξ‖²)`, the
negative of `TauCeti.ClassicalSymbol.negLaplacian`. -/
theorem quantizeSchwartzValue_neg_negLaplacian_one (u : 𝓢(CoordinateSpace 1, ℂ))
    (x : CoordinateSpace 1) :
    quantizeSchwartzValue (-ClassicalSymbol.negLaplacian 1 ℂ).toSymbol.coefficient u x =
      Δ u x := by
  rw [ClassicalSymbol.toSymbol_neg, Symbol.coefficient_neg,
    ← neg_one_smul ℂ (ClassicalSymbol.negLaplacian 1 ℂ).toSymbol.coefficient,
    quantizeSchwartzValue_smul_left, ClassicalSymbol.quantizeSchwartzValue_negLaplacian,
    neg_one_smul, neg_neg]

/-- **The Fourier principal symbol of `∂²`** on `ℝ¹` is `-‖ξ‖²`. -/
theorem coefficient_principal_neg_negLaplacian_one (x : CoordinateSpace 1)
    {ξ : CoordinateSpace 1} (hξ : ξ ≠ 0) :
    (-ClassicalSymbol.negLaplacian 1 ℂ).principal.coefficient (x, ξ) =
      -(‖ξ‖ ^ 2 • ContinuousLinearMap.id ℂ ℂ) := by
  rw [ClassicalSymbol.principal_neg, HomogeneousSymbol.coefficient_neg, Pi.neg_apply,
    ClassicalSymbol.principal_negLaplacian]
  simp [hξ]

/-- At the frequency `ξ = 2` the Fourier principal symbol of `∂²` is `-4`. -/
theorem coefficient_principal_neg_negLaplacian_one_two (x : CoordinateSpace 1) :
    (-ClassicalSymbol.negLaplacian 1 ℂ).principal.coefficient
        (x, EuclideanSpace.single 0 (2 : ℝ)) =
      -((4 : ℝ) • ContinuousLinearMap.id ℂ ℂ) := by
  rw [coefficient_principal_neg_negLaplacian_one x (by simp), PiLp.norm_single]
  norm_num

end Symbol

end TauCeti.ConnectionLaplacianExample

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
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.ExternalTensor

import TauCeti.Analysis.Complex.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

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
* **The shifted connection Laplacian of a product of circles.** On `S¹ × S¹` with the product
  metric, take the external tensor product `d ⊠ d` of the flat connections on the trivial line
  bundles of the factors. Its rough Laplacian is `∇₁*∇₁ ⊗ 1 + 1 ⊗ ∇₂*∇₂`
  (`CovariantDerivative.roughLaplacian_externalTensor_tmul`), so the mode
  `L (z ^ k) ⊗ L' (w ^ l)` has eigenvalue `k² + l²`
  (`roughLaplacian_externalTensor_trivial_clm_pow_coe`), and for the shifted Laplacians
  `Lᵢ = 1 + ∇ᵢ*∇ᵢ` of the factors the shifted Laplacian of the product is
  `1 + ∇*∇ = L₁ ⊗ 1 + 1 ⊗ L₂ - 1`, with eigenvalue `(1 + k²) + (1 + l²) - 1`
  (`add_roughLaplacian_externalTensor_trivial_clm_pow_coe`). At the mode `(1, 2)`, with
  eigensection `cos x ⊗ cos (2y)`, this is `2 + 5 - 1 = 6`
  (`add_roughLaplacian_externalTensor_trivial_re_pow_one_two`), and not the value `7` of
  `L₁ ⊗ 1 + 1 ⊗ L₂` wherever the eigensection does not vanish, for instance at `(1, 1)`
  (`add_roughLaplacian_externalTensor_trivial_re_pow_one_two_ne_seven`).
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
* M. Berger, P. Gauduchon, E. Mazet, *Le spectre d'une variété riemannienne*, Lecture Notes in
  Mathematics 194, Springer (1971), Chapter III (the spectrum of a Riemannian product).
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
  rw [roughLaplacian_trivial (contMDiff_clm_pow_coe_circle L k), laplaceBeltrami_clm_pow_coe_circle,
    neg_mul, neg_neg]

/-- **`∇*∇ cos (kx) = k² cos (kx)`** on the circle, for the flat connection `d` on the trivial line
bundle: the function `cos (kx)` is the real part of `z ^ k` at `z = e^(ix)`. -/
theorem roughLaplacian_trivial_cos (k : ℕ) {x : ℝ} {z : sphere (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (x * Complex.I)) :
    (trivial ℝ).roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1))
        (fun q : sphere (0 : ℂ) 1 ↦ ((q : ℂ) ^ k).re) z =
      (k ^ 2 : ℝ) * Real.cos (k * x) := by
  rw [← Complex.re_exp_ofReal_mul_I_pow, ← hz]
  exact roughLaplacian_trivial_clm_pow_coe Complex.reCLM k z

/-- **`∇*∇ sin (kx) = k² sin (kx)`** on the circle, for the flat connection `d` on the trivial line
bundle: the function `sin (kx)` is the imaginary part of `z ^ k` at `z = e^(ix)`. -/
theorem roughLaplacian_trivial_sin (k : ℕ) {x : ℝ} {z : sphere (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (x * Complex.I)) :
    (trivial ℝ).roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1))
        (fun q : sphere (0 : ℂ) 1 ↦ ((q : ℂ) ^ k).im) z =
      (k ^ 2 : ℝ) * Real.sin (k * x) := by
  rw [← Complex.im_exp_ofReal_mul_I_pow, ← hz]
  exact roughLaplacian_trivial_clm_pow_coe Complex.imCLM k z

/-- The mode `k = 0` is the constant `1`, with eigenvalue `0`: `∇*∇ 1 = 0`. -/
theorem roughLaplacian_trivial_cos_zero (z : sphere (0 : ℂ) 1) :
    (trivial ℝ).roughLaplacian (leviCivitaConnection (𝓡 1) (sphere (0 : ℂ) 1))
        (fun q : sphere (0 : ℂ) 1 ↦ ((q : ℂ) ^ 0).re) z = 0 := by
  simpa using roughLaplacian_trivial_clm_pow_coe Complex.reCLM 0 z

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

/-! ### The shifted connection Laplacian of a product of circles -/

section Torus

open scoped TauCeti TensorProduct

/-- **Products of Fourier modes on the torus are eigensections of the rough Laplacian.** On the
product `S¹ × S¹` of two unit circles with the product metric, take the external tensor product of
the flat connections `d` on the trivial line bundles of the factors. For real-linear forms `L` and
`L'` on `ℂ`, the section `(z, w) ↦ L (z ^ k) ⊗ L' (w ^ l)` of the external tensor product bundle
satisfies `∇*∇ (L (z ^ k) ⊗ L' (w ^ l)) = (k² + l²) L (z ^ k) ⊗ L' (w ^ l)`. -/
theorem roughLaplacian_externalTensor_trivial_clm_pow_coe (L L' : ℂ →L[ℝ] ℝ) (k l : ℕ)
    (p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    ((trivial (I := 𝓡 1) (M := sphere (0 : ℂ) 1) ℝ).externalTensor
        (trivial (I := 𝓡 1) (M := sphere (0 : ℂ) 1) ℝ)).roughLaplacian
        (leviCivitaConnection ((𝓡 1).prod (𝓡 1)) (sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1))
        (fun q ↦ (L ((q.1 : ℂ) ^ k) ⊗ₜ[ℝ] L' ((q.2 : ℂ) ^ l) :
          ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
            (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) q)) p =
      ((k ^ 2 + l ^ 2 : ℝ)) •
        (L ((p.1 : ℂ) ^ k) ⊗ₜ[ℝ] L' ((p.2 : ℂ) ^ l) :
          ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
            (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) p) :=
  roughLaplacian_externalTensor_tmul_of_eq_smul _ _
    (Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, contMDiff_clm_pow_coe_circle L k⟩)
    (Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, contMDiff_clm_pow_coe_circle L' l⟩)
    (roughLaplacian_trivial_clm_pow_coe L k p.1) (roughLaplacian_trivial_clm_pow_coe L' l p.2)

/-- **The shifted connection Laplacian of the torus.** In the setting of
`roughLaplacian_externalTensor_trivial_clm_pow_coe`, the shifted connection Laplacian `1 + ∇*∇`
of the product has the eigenvalue `(1 + k²) + (1 + l²) - 1` at the mode `(k, l)`: the sum of the
eigenvalues of the shifted Laplacians `Lᵢ = 1 + ∇ᵢ*∇ᵢ` of the factors, minus `1`, as for
`L₁ ⊗ 1 + 1 ⊗ L₂ - 1`. -/
theorem add_roughLaplacian_externalTensor_trivial_clm_pow_coe (L L' : ℂ →L[ℝ] ℝ) (k l : ℕ)
    (p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    (L ((p.1 : ℂ) ^ k) ⊗ₜ[ℝ] L' ((p.2 : ℂ) ^ l) :
        ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
          (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) p) +
      ((trivial (I := 𝓡 1) (M := sphere (0 : ℂ) 1) ℝ).externalTensor
          (trivial (I := 𝓡 1) (M := sphere (0 : ℂ) 1) ℝ)).roughLaplacian
          (leviCivitaConnection ((𝓡 1).prod (𝓡 1)) (sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1))
          (fun q ↦ (L ((q.1 : ℂ) ^ k) ⊗ₜ[ℝ] L' ((q.2 : ℂ) ^ l) :
            ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
              (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) q)) p =
      (((1 + k ^ 2) + (1 + l ^ 2) - 1 : ℝ)) •
        (L ((p.1 : ℂ) ^ k) ⊗ₜ[ℝ] L' ((p.2 : ℂ) ^ l) :
          ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
            (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) p) := by
  rw [roughLaplacian_externalTensor_trivial_clm_pow_coe]
  module

/-- **The eigenvalue `6` at the mode `(1, 2)`.** On `S¹ × S¹`, the shifted connection Laplacian
`1 + ∇*∇` of the external tensor product of the trivial line bundles has the eigenvalue
`2 + 5 - 1 = 6` at the mode `(1, 2)`, with eigensection `(z, w) ↦ Re z ⊗ Re (w ²)`, that is
`cos x ⊗ cos (2 y)` at `(z, w) = (e^(ix), e^(iy))`. Here `2` and `5` are the eigenvalues of
`L = 1 + ∇*∇` on the factors at the modes `1` and `2`. -/
theorem add_roughLaplacian_externalTensor_trivial_re_pow_one_two
    (p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1) :
    (((p.1 : ℂ) ^ 1).re ⊗ₜ[ℝ] ((p.2 : ℂ) ^ 2).re :
        ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
          (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) p) +
      ((trivial (I := 𝓡 1) (M := sphere (0 : ℂ) 1) ℝ).externalTensor
          (trivial (I := 𝓡 1) (M := sphere (0 : ℂ) 1) ℝ)).roughLaplacian
          (leviCivitaConnection ((𝓡 1).prod (𝓡 1)) (sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1))
          (fun q ↦ (((q.1 : ℂ) ^ 1).re ⊗ₜ[ℝ] ((q.2 : ℂ) ^ 2).re :
            ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
              (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) q)) p =
      (6 : ℝ) •
        (((p.1 : ℂ) ^ 1).re ⊗ₜ[ℝ] ((p.2 : ℂ) ^ 2).re :
          ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
            (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) p) := by
  have h := add_roughLaplacian_externalTensor_trivial_clm_pow_coe Complex.reCLM Complex.reCLM 1 2 p
  simp only [Complex.reCLM_apply] at h
  rw [h]
  norm_num

/-- **Not `7`.** At every point `(z, w)` of `S¹ × S¹` where the eigensection
`(z, w) ↦ Re z ⊗ Re (w ²)` of `add_roughLaplacian_externalTensor_trivial_re_pow_one_two` does not
vanish, for instance at `(1, 1)`, the operator `1 + ∇*∇` does not multiply it by `7`. The value `7`
would come from adding the shifted Laplacians `L₁ ⊗ 1 + 1 ⊗ L₂` of the factors without
subtracting `1`. -/
theorem add_roughLaplacian_externalTensor_trivial_re_pow_one_two_ne_seven
    {p : sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1} (h₁ : ((p.1 : ℂ) ^ 1).re ≠ 0)
    (h₂ : ((p.2 : ℂ) ^ 2).re ≠ 0) :
    (((p.1 : ℂ) ^ 1).re ⊗ₜ[ℝ] ((p.2 : ℂ) ^ 2).re :
        ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
          (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) p) +
      ((trivial (I := 𝓡 1) (M := sphere (0 : ℂ) 1) ℝ).externalTensor
          (trivial (I := 𝓡 1) (M := sphere (0 : ℂ) 1) ℝ)).roughLaplacian
          (leviCivitaConnection ((𝓡 1).prod (𝓡 1)) (sphere (0 : ℂ) 1 × sphere (0 : ℂ) 1))
          (fun q ↦ (((q.1 : ℂ) ^ 1).re ⊗ₜ[ℝ] ((q.2 : ℂ) ^ 2).re :
            ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
              (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) q)) p ≠
      (7 : ℝ) •
        (((p.1 : ℂ) ^ 1).re ⊗ₜ[ℝ] ((p.2 : ℂ) ^ 2).re :
          ExternalTensor ℝ (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ)
            (Bundle.Trivial (sphere (0 : ℂ) 1) ℝ) p) := by
  obtain ⟨z, w⟩ := p
  intro h
  rw [add_roughLaplacian_externalTensor_trivial_re_pow_one_two] at h
  -- Pairing with `v ⊗ w ↦ v * w` turns `6 • (a ⊗ b) = 7 • (a ⊗ b)` into `6 a b = 7 a b`.
  have h' := congrArg (ExternalTensor.liftMul (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ)) h
  simp only [map_smul, ExternalTensor.liftMul_tmul, ContinuousLinearMap.id_apply,
    smul_eq_mul] at h'
  exact mul_ne_zero h₁ h₂ (by linarith)

end Torus

/-! ### The geometric and Fourier symbols of `∂²` -/

section Symbol

/-- The operator `∂²` on the smooth functions of the real line, as the coordinate monomial `∂^2` in
the direction `1`. -/
theorem multiIndexDeriv_lineDerivation_one_single_two_apply (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    multiIndexDeriv (fun _ : Unit ↦ lineDerivation ℝ (1 : ℝ))
        (fun _ _ ↦ commute_lineDerivation _ _) (Pi.single () 2) f =
      lineDerivation ℝ (1 : ℝ) (lineDerivation ℝ (1 : ℝ) f) := by
  rw [multiIndexDeriv_single, pow_two, mul_apply_eq_comp, Derivation.coeFn_coe]

/-- **The geometric principal symbol of `∂²`** on the real line is `ξ ↦ ξ(1)²`. -/
theorem smoothPrincipalSymbol_deriv_sq (x : ℝ) (ξ : TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) :
    smoothPrincipalSymbol 𝓘(ℝ, ℝ) BoundarylessManifold.isInteriorPoint
      ⟨multiIndexDeriv (fun _ : Unit ↦ lineDerivation ℝ (1 : ℝ))
          (fun _ _ ↦ commute_lineDerivation _ _) (Pi.single () 2),
        multiIndexDeriv_mem_differentialOperators _ _ _⟩ ξ = ξ 1 ^ 2 := by
  rw [smoothPrincipalSymbol_multiIndexDeriv]
  simp only [Finset.univ_unique, Finset.prod_singleton, Pi.single_eq_same]
  -- The `1` in the statement is the unit vector of `TangentSpace 𝓘(ℝ, ℝ) x`, whose `One` instance
  -- is defined as `(1 : ℝ)`; `rfl` unfolds it to the direction `(1 : ℝ)` of `lineDerivation`.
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
  rw [ClassicalSymbol.toSymbol_neg, Symbol.coefficient_neg, quantizeSchwartzValue_neg_left,
    ClassicalSymbol.quantizeSchwartzValue_negLaplacian, neg_neg]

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

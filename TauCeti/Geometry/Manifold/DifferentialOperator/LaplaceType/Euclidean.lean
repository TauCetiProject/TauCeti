/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Basic
import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates

/-!
# The Laplacian of a Euclidean space in coordinates

Let `F` be a finite-dimensional real inner product space, a Riemannian manifold for its flat
metric, and let `b` be an orthonormal basis of `F`. On the smooth functions `C^∞(F)` the
Laplace–Beltrami operator `Δ = div ∘ grad` (`TauCeti.smoothLaplaceBeltrami`) is the sum

`Δ = ∑ᵢ ∂ᵢ²`

of the squares of the partial derivatives `∂ᵢ f = df(bᵢ)` along the basis vectors
(`TauCeti.lineDerivation`). So `-∑ᵢ ∂ᵢ²` is of Laplace type with constant `1`
(`TauCeti.IsLaplaceType`), with Fourier principal symbol `ξ ↦ ‖ξ‖²`.

For a Haar measure `μ` on `F`, such as Lebesgue measure, the formal transpose of `∂ᵢ` is `-∂ᵢ`,
since `∫ (∂ᵢ f) g dμ = -∫ f (∂ᵢ g) dμ` for compactly supported `f` or `g`. Hence `-Δ` is the
operator `D*D` of the gradient `D f = (∂₁ f, …, ∂ₙ f)`:

`∑ᵢ ∂ᵢ* ∂ᵢ = -Δ`

(`TauCeti.sum_formalTranspose_lineDerivation_mul_lineDerivation`). On the real line this is the
statement that `D = ∂ₓ` has `D*D = -∂ₓ²` for the density `dx`, the model of the operators `D*D`
of Dirac type.

## Main results

* `TauCeti.smoothLaplaceBeltrami_eq_sum_lineDerivation_sq`: `Δ = ∑ᵢ ∂ᵢ²` for an orthonormal
  basis.
* `TauCeti.isLaplaceType_neg_sum_lineDerivation_sq`: `-∑ᵢ ∂ᵢ²` is of Laplace type with
  constant `1`.
* `TauCeti.sum_formalTranspose_lineDerivation_mul_lineDerivation`: `∑ᵢ ∂ᵢ* ∂ᵢ = -Δ` for every
  Haar measure.

## References

* P. B. Gilkey, *The spectral geometry of operators of Dirac and Laplace type*, in Handbook of
  Global Analysis, Elsevier, 2008, §2.
-/

public section

open MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)

/-- **The Euclidean Laplacian in coordinates.** For an orthonormal basis `b` of a
finite-dimensional inner product space, the Laplace–Beltrami operator of the flat metric is the
sum `Δ = ∑ᵢ ∂ᵢ²` of the squares of the partial derivatives along the basis vectors. -/
theorem smoothLaplaceBeltrami_eq_sum_lineDerivation_sq :
    smoothLaplaceBeltrami 𝓘(ℝ, F) F =
      ∑ i, (lineDerivation ℝ (b i) : Module.End ℝ C^∞⟮𝓘(ℝ, F), F; ℝ⟯) ^ 2 := by
  refine LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ ?_
  rw [smoothLaplaceBeltrami_apply,
    Manifold.laplaceBeltrami_eq_laplacian (f.contMDiff.contDiff.of_le (by simp)),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, LinearMap.sum_apply,
    ContMDiffMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lineDerivation_pow_apply]
  -- Both sides evaluate the second derivative on the pair `(bᵢ, bᵢ)`.
  congr 1
  ext j
  fin_cases j <;> rfl

/-- For every finite family `v` of directions in a normed space `E`, the sum `∑ᵢ ∂ᵢ²` of the
squares of the derivatives along the `vᵢ` is a differential operator of order at most two. -/
theorem sum_lineDerivation_sq_mem_differentialOperators_two {𝕜 E : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (v : ι → E) :
    ∑ i, (lineDerivation 𝕜 (v i) : Module.End 𝕜 C^∞⟮𝓘(𝕜, E), E; 𝕜⟯) ^ 2 ∈
      differentialOperators 𝕜 C^∞⟮𝓘(𝕜, E), E; 𝕜⟯ C^∞⟮𝓘(𝕜, E), E; 𝕜⟯ C^∞⟮𝓘(𝕜, E), E; 𝕜⟯ 2 :=
  Submodule.sum_mem _ fun i _ ↦ by
    simpa using SetLike.pow_mem_graded 2 (lineDerivation 𝕜 (v i)).mem_differentialOperators_one

/-- The negative `-∑ᵢ ∂ᵢ²` of the sum of the squares of the partial derivatives along an
orthonormal basis is of Laplace type with constant `1`: it is `-Δ`. -/
theorem isLaplaceType_neg_sum_lineDerivation_sq :
    IsLaplaceType (-⟨_, sum_lineDerivation_sq_mem_differentialOperators_two b⟩) 1 := by
  convert isLaplaceType_neg_smoothLaplaceBeltrami (I := 𝓘(ℝ, F)) (M := F) using 3
  exact (smoothLaplaceBeltrami_eq_sum_lineDerivation_sq b).symm

/-- **`-Δ = D*D` for the gradient.** For every Haar measure `μ`, the sum `∑ᵢ ∂ᵢ* ∂ᵢ` over an
orthonormal basis, where `∂ᵢ*` is the formal transpose of `∂ᵢ` for `μ`, is the negative `-Δ` of
the Laplace–Beltrami operator. -/
theorem sum_formalTranspose_lineDerivation_mul_lineDerivation [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    ∑ i, (lineDerivation ℝ (b i) : Module.End ℝ C^∞⟮𝓘(ℝ, F), F; ℝ⟯).formalTranspose μ *
      lineDerivation ℝ (b i) = -smoothLaplaceBeltrami 𝓘(ℝ, F) F := by
  rw [smoothLaplaceBeltrami_eq_sum_lineDerivation_sq b, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.formalTranspose_lineDerivation, pow_two]
  exact neg_mul (lineDerivation ℝ (b i) : Module.End ℝ C^∞⟮𝓘(ℝ, F), F; ℝ⟯) _

end TauCeti

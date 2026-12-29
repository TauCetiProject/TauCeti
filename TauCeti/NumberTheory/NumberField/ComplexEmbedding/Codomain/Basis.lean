/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Codomain

/-!
# The basis of a complex fibre given by a basis of the module

For a basis `b` of an `𝓞 K`-module `E` and a complex embedding `σ` of `K`, the vectors `1 ⊗ bᵢ`
form a basis over `ℂ` of the complex fibre `Codomain σ ⊗[𝓞 K] E`, in which the coordinates of
`1 ⊗ x` are the images under `σ` of the coordinates of `x` in `b`.

## Main definitions

* `NumberField.ComplexEmbedding.Codomain.fiberBasis`: the basis `(1 ⊗ bᵢ)ᵢ` of the complex fibre;
  `fiberBasis_repr_one_tmul` gives the coordinates of `1 ⊗ x`.
-/

public noncomputable section

open scoped TensorProduct
open Module

namespace NumberField.ComplexEmbedding.Codomain

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module (𝓞 K) E] (σ : K →+* ℂ)

/-- The basis `(1 ⊗ bᵢ)ᵢ` over `ℂ` of the complex fibre `Codomain σ ⊗[𝓞 K] E` at `σ`, for a basis
`b` of `E`: Mathlib's `Basis.baseChange`, with its coefficients moved to `ℂ` by `Codomain.equiv`. -/
def fiberBasis (b : Basis ι (𝓞 K) E) : Basis ι ℂ (Codomain σ ⊗[𝓞 K] E) :=
  (b.baseChange (Codomain σ)).mapCoeffs (equiv σ).toRingEquiv fun c u ↦ by
    rw [← algebraMap_smul (Codomain σ)]
    exact congrArg (· • u) (algebraMap_equiv σ c)

/-- The vectors of `fiberBasis σ b` are the `1 ⊗ bᵢ`. -/
@[simp]
theorem fiberBasis_apply (b : Basis ι (𝓞 K) E) (i : ι) : fiberBasis σ b i = 1 ⊗ₜ b i := by
  rw [fiberBasis, Basis.mapCoeffs_apply, Basis.baseChange_apply]

/-- The coordinates of `1 ⊗ x` in `fiberBasis σ b` are the images under `σ` of the coordinates of
`x` in `b`. -/
@[simp]
theorem fiberBasis_repr_one_tmul (b : Basis ι (𝓞 K) E) (x : E) :
    ⇑((fiberBasis σ b).repr (1 ⊗ₜ x)) = fun i ↦ σ (b.repr x i) := by
  ext i
  simp only [fiberBasis, Basis.mapCoeffs_repr, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
    Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  exact equiv_algebraMap_ringOfIntegers σ _

end NumberField.ComplexEmbedding.Codomain

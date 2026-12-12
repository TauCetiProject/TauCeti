/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Gram.TightFrame
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.JetInverse

/-!
# A tight frame of integral vectors for the multi-place Gram matrix

Let `Φ` be a finite family of places, `μ : Φ → YoungDiagram`, and let
`G = prodGramMatrix` be the multi-place Gram matrix of the Weyl modules, with Hermitian form
`⟨η, ξ⟩_G = η* G ξ`, and `H = ∏ τ, hookNumber (μ τ)` the product of the hook numbers. There are
integral coordinate vectors `η_T`, one for each tensor index `T` (a family of column-strict
fillings), such that

* `∑ T, ⟨η_T, ξ⟩_G • η_T = H² • ξ` for every complex vector `ξ`, and
* `⟨η_T, η_T⟩_G ≤ H²` for every `T`.

This is the general tight frame
`Matrix.exists_int_tight_frame_of_transpose_mul_self_mul_eq_smul_one`
(`TauCeti/LinearAlgebra/Matrix/Gram/TightFrame.lean`) for the factorisation `G = ιᵀ ι` through the
multi-place tensor embedding `ι` (`TauCeti.DualWeylModule.prodGramMatrix_eq_transpose_mul_self`) and
the cleared inverse `G * D = H • 1`, with `D` the Kronecker product of the jet-pairing matrices
(`TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_jetPairingMatrix`): `η_T` is the column `T`
of `D ιᵀ`.

## Main results

* `TauCeti.DualWeylModule.exists_tightFrame_prodGramMatrix`: the tight frame.

## Provenance

Adapted from `New.GL.exists_tightFrame` in `src/Lib/GLn/SchurModule/GramMatrix.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), there
for the Weyl Gram matrix of a single family of rows. The matrix argument is main's
`TauCeti/LinearAlgebra/Matrix/Gram/TightFrame.lean`, which adapts the same declaration.
-/

public section

open Matrix

namespace TauCeti

namespace DualWeylModule

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ} {μ : Φ → YoungDiagram}

/-- **A tight frame of integral vectors** (Integral representations of general linear groups,
§2.2 (d)). Let `H = ∏ τ, hookNumber (μ τ)` and `G = prodGramMatrix`. There are integral vectors
`η T`, one for each family `T` of column-strict fillings, with
`∑ T, (η T)* G ξ • η T = H² • ξ` for every complex vector `ξ`, and `(η T)ᵀ G (η T) ≤ H²`. -/
theorem exists_tightFrame_prodGramMatrix (hN : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    ∃ η : (∀ τ, ColumnStrictFilling (N τ) (μ τ)) → (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℤ,
      (∀ ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ,
        ∑ T, (star (Int.cast ∘ η T) ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ ξ) • (Int.cast ∘ η T) =
          ((∏ τ, hookNumber ℤ (μ τ) (hN τ) (hμ τ) : ℤ) : ℂ) ^ 2 • ξ) ∧
      ∀ T, η T ⬝ᵥ prodGramMatrix ℤ N μ *ᵥ η T ≤ (∏ τ, hookNumber ℤ (μ τ) (hN τ) (hμ τ)) ^ 2 := by
  classical
  set ι := prodTensorEmbedding ℤ N μ
  set D := kroneckerPi fun τ ↦ jetPairingMatrix ℤ (N τ) (μ τ) (hμ τ)
  have hG : ιᵀ * ι = prodGramMatrix ℤ N μ := (prodGramMatrix_eq_transpose_mul_self μ).symm
  have h : ιᵀ * ι * D = (∏ τ, hookNumber ℤ (μ τ) (hN τ) (hμ τ)) • 1 := by
    rw [hG]
    exact prodGramMatrix_mul_kroneckerPi_jetPairingMatrix hN hμ
  refine ⟨fun T ↦ (D * ιᵀ).col T, fun ξ ↦ ?_, fun T ↦ ?_⟩
  · have hξ := sum_star_dotProduct_mulVec_smul_intCast_col h ξ
    rw [hG, prodGramMatrix_map] at hξ
    simpa [Function.comp_def, col_apply] using hξ
  · simpa only [hG] using col_dotProduct_mulVec_col_le_sq h T

end DualWeylModule

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
import TauCeti.Analysis.Matrix.DualBounds
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Defs

/-!
# Reading the size of a vector from its pairings with a dual weight

Let `A` be an integer matrix pairing a vector space with coordinates indexed by
`∀ τ, BoundedSSYT (N τ) (μ' τ)` with the coordinates of the Weyl module of `μ`, for instance the
invariant pairing of dual weights `TauCeti.DualWeylModule.exists_int_dualPairing`. If pairing with
each vector is the Hermitian product, for the Gram matrix of `μ'`, with a vector of the same norm,
and the `σ`-conjugate of the pairing of `ζ` with every `u` is at most `K` times the norm of
`σ ∘ u`, then `σ ∘ ζ` has norm at most `K`. This reads the size of the values of an algebraic form
from its pairings with class forms of the dual weight.

## Main results

* `TauCeti.DualWeylModule.norm_ofCoords_comp_le_of_forall_norm_dotProduct_map_mulVec_le`: size
  from pairings.

## Provenance

This follows `New.Data.weylNormSq_le_of_dualPairing` of
`src/New/Determinant/AuxiliaryForms/SpanningForms.lean` in the community Riemann hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`,
Apache 2.0, descending from grh-lean, Copyright 2026 Anthropic, PBC), stated here for any integer
pairing.
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ μ' : Φ → YoungDiagram}

/-- **Size from pairings.** Let pairing by the integer matrix `A` with every vector `v` be the
Hermitian product, for the Gram matrix of `μ'`, with a vector `v'` of the same norm as `v`. If, for
an automorphism `σ` of `ℂ` and `K ≥ 0`, the `σ`-conjugate of the pairing of `ζ` with every `u` has
absolute value at most `K` times the norm of `σ ∘ u`, then `σ ∘ ζ` has norm at most `K`. -/
theorem norm_ofCoords_comp_le_of_forall_norm_dotProduct_map_mulVec_le
    {A : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℤ}
    (hA : ∀ v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ, ∃ v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ,
      star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ v' = star v ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ v ∧
      ∀ u, u ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ v = star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ u)
    (σ : ℂ ≃+* ℂ) {ζ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hζ : ∀ u : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ,
      ‖σ (u ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ ζ)‖ ≤ K * ‖WeylCoord.ofCoords (N := N) (σ ∘ u)‖) :
    ‖WeylCoord.ofCoords (N := N) (σ ∘ ζ)‖ ≤ K := by
  classical
  obtain ⟨w, hw, hpair⟩ := hA (σ ∘ ζ)
  have hH : (prodGramMatrix ℂ N μ').IsSymm := isSymm_prodGramMatrix μ'
  have hre {ν : Φ → YoungDiagram} (u : (∀ τ, BoundedSSYT (N τ) (ν τ)) → ℂ) :
      ‖WeylCoord.ofCoords (N := N) u‖ ^ 2 = (star u ⬝ᵥ prodGramMatrix ℂ N ν *ᵥ u).re := by
    rw [WeylCoord.norm_sq_eq, WeylCoord.toCoords_apply]
  have hAP : (A.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = A.map (Int.castRingHom ℂ) :=
    map_map_intCastRingHom _ A
  -- Pairing `σ ∘ ζ` with every `u` is the Hermitian product with `w`, so the pairing matrix
  -- sends `σ ∘ ζ` to the Gram matrix of `μ'` applied to `star w`.
  have hy : A.map (Int.castRingHom ℂ) *ᵥ (σ ∘ ζ) = prodGramMatrix ℂ N μ' *ᵥ star w := by
    funext i
    have h := hpair (Pi.single i 1)
    rwa [hH.dotProduct_mulVec_comm (x := star w), single_one_dotProduct,
      single_one_dotProduct] at h
  have h := re_dotProduct_comp_le_of_mulVec_eq_of_forall_norm_map_dotProduct_le
    (A.map (Int.castRingHom ℚ)) (G := prodGramMatrix ℂ N μ) σ ζ (star w) (hAP ▸ hy)
    (by rw [star_star, hH.dotProduct_mulVec_comm (x := w), hw]) (K := K) fun v ↦ by
      rw [hAP, hH.dotProduct_mulVec_comm (x := σ ∘ v), ← hre, Real.sqrt_sq (norm_nonneg _)]
      exact hζ v
  rw [← hre] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hK two_ne_zero).1 h

end TauCeti.DualWeylModule

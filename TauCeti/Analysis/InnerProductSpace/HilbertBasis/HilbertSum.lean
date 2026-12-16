/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.HilbertSum
import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis

/-!
# Countable Hilbert sums of copies of a Hilbert space

A Hilbert space is isometrically isomorphic to the Hilbert sum of countably infinitely many
copies of itself precisely when it is zero or infinite-dimensional. Such an identification lets
one realize countable amplification as an endomorphism of the algebra of bounded operators.
-/

public section

open Cardinal
open scoped lp

namespace TauCeti

/-- A Hilbert space absorbs countable amplification exactly in dimension zero or infinite
dimension. No separability assumption is needed. -/
theorem nonempty_linearIsometryEquiv_lp_nat_self_iff {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Nonempty (H ≃ₗᵢ[𝕜] ℓ²(ℕ, H)) ↔ Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 H
  let c := (b.tensorProduct (default : HilbertBasis ℕ 𝕜 ℓ²(ℕ, 𝕜))).mapₗᵢ
    (TensorProduct.lpTensorCompletionEquiv 𝕜 ℕ H)
  rw [b.nonempty_linearIsometryEquiv_iff_mk_eq c, mk_prod, mk_nat, eq_comm,
    b.subsingleton_iff_isEmpty, ← b.infinite_iff_not_finiteDimensional]
  simp [mul_eq_left_iff, aleph0_le_mk_iff, mk_eq_zero_iff, or_comm]

end TauCeti

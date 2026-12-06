/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.FinitePlace.PadicEmbedding
import TauCeti.NumberTheory.NumberField.AutomorphismAction

/-!
# Precomposition of a prime-adic embedding

The finite prime of an embedding pulled back by an automorphism is acted on by the
inverse automorphism. This identifies the primes of an orbit of embeddings with a
Galois orbit of prime ideals.
-/

public section

open NumberField
open scoped Pointwise

namespace RingHom

/-- Precomposing with a field automorphism pulls back the induced prime ideal. -/
theorem asIdeal_padicPrime_comp_algEquiv {K E F : Type*} [CommSemiring K] [Field E] [NumberField E]
    [Algebra K E] [NormedDivisionRing F] (σ : E →+* F) (p : ℕ) [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] (g : E ≃ₐ[K] E) :
    ((σ.comp g.toRingHom).padicPrime p).asIdeal = g⁻¹ • (σ.padicPrime p).asIdeal := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  simp only [mem_padicPrime_iff, RingHom.comp_apply, RingOfIntegers.coe_eq_algebraMap,
    algebraMap_smul_eq_apply]
  rfl

end RingHom

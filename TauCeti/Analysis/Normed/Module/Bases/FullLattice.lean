/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.IntegralScalars
import TauCeti.Analysis.Normed.Module.Bases.CoordinateLattice

/-!
# Determinant bounds for full lattices over the integral scalars of a place

Let `place : 𝕜 →+* K` be a ring homomorphism from a field `𝕜` into an ultrametric normed field `K`,
with valuation ring `𝒪 = place.integralScalarSubring` of elements `a ∈ 𝕜` satisfying
`‖place a‖ ≤ 1`. Every full `𝒪`-lattice `L` in a `𝕜`-vector space `E` is the coordinate-integral
submodule of a finite `𝕜`-basis (`RingHom.exists_basis_coordinateIntegralSubmodule_eq`), bridging
the basis-dependent coordinate-lattice determinant bound to arbitrary full `𝒪`-lattices:

* `RingHom.norm_det_le_inv_of_comp_preserves_fullLattice`: if `Λ` has determinant norm at least
  `c > 0` and `Λ ∘ T` preserves `L` on `Z`, then `‖place (det T)‖ ≤ c⁻¹`.

## Attribution

Adapted from `New.Data.IsComparisonOperator.norm_padic_det_liftCompression_le` in
`src/New/OneLift/LiftVolumeHeight.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from `lsernau/grh-lean`, Copyright 2026 Anthropic, PBC).
-/

public section

open Module TauCeti

namespace RingHom

variable {𝕜 E K : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [NormedField K] [IsUltrametricDist K]

/-- If an auxiliary operator `Λ` with determinant norm at least `c > 0` clears `T` into a full
`place.integralScalarSubring`-lattice `L` on `Z`, then `‖place (det T)‖ ≤ c⁻¹`. -/
theorem norm_det_le_inv_of_comp_preserves_fullLattice (place : 𝕜 →+* K)
    (L : Submodule place.integralScalarSubring E) [L.IsFullLattice 𝕜]
    (Z : Submodule 𝕜 E) (T Λ : Module.End 𝕜 Z) {c : ℝ} (hc : 0 < c)
    (hdet : c ≤ ‖place (LinearMap.det Λ)‖)
    (hcomp : ∀ z : Z, (z : E) ∈ L → ((Λ (T z) : Z) : E) ∈ L) :
    ‖place (LinearMap.det T)‖ ≤ c⁻¹ := by
  obtain ⟨b, hb⟩ := place.exists_basis_coordinateIntegralSubmodule_eq L
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b
  refine place.norm_det_le_inv_of_comp_preserves_coordinateIntegralLattice b Z T Λ hc hdet
    fun z hz ↦ ?_
  rw [mem_coordinateIntegralLattice, ← mem_coordinateIntegralSubmodule, hb] at hz ⊢
  exact hcomp z hz

end RingHom

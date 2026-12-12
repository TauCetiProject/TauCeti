/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.FrobeniusSchur.External
public import TauCeti.RepresentationTheory.Compact.FrobeniusSchur.InvariantTensors

/-!
# Signed invariant-tensor counts for compact product groups

The difference between the dimensions of symmetric and alternating invariant tensors of an
external tensor product is the product of the corresponding differences for its two factors.
This reads the external-product indicator identity through the existing invariant-tensor formula.
-/

public section

open TauCeti

namespace ContRepresentation

variable {G H V W : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (σ : ContRepresentation ℂ G V) (τ : ContRepresentation ℂ H W)
  (hσ : Continuous σ) (hτ : Continuous τ)

/-- The signed count of symmetric and alternating invariant tensors multiplies under external
tensor products of finite-dimensional continuous representations of compact groups. -/
theorem sub_finrank_invariants_squares_externalTensor (hσ : Continuous σ) (hτ : Continuous τ) :
    (Module.finrank ℂ (symmetricSquare (σ.externalTensor τ)).invariants : ℂ) -
        (Module.finrank ℂ (exteriorSquare (σ.externalTensor τ)).invariants : ℂ) =
      ((Module.finrank ℂ (symmetricSquare σ).invariants : ℂ) -
        (Module.finrank ℂ (exteriorSquare σ).invariants : ℂ)) *
      ((Module.finrank ℂ (symmetricSquare τ).invariants : ℂ) -
        (Module.finrank ℂ (exteriorSquare τ).invariants : ℂ)) := by
  rw [← frobeniusSchurIndicator_eq_sub_finrank_invariants (σ.externalTensor τ)
    (continuous_externalTensor σ τ hσ hτ),
    ← frobeniusSchurIndicator_eq_sub_finrank_invariants σ hσ,
    ← frobeniusSchurIndicator_eq_sub_finrank_invariants τ hτ,
    frobeniusSchurIndicator_externalTensor]

end ContRepresentation

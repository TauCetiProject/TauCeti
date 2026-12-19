/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.RepresentationTheory.Compact.FrobeniusSchur.Basic
public import TauCeti.RepresentationTheory.Continuous.TensorProduct

/-!
# Frobenius-Schur indicators of compact external tensor products

The second indicator of an external tensor product is the product of the indicators of its
factors. This follows from the existing external-character formula and scalar Fubini for normalized
Haar probability measures. The identity does not require unitarity or irreducibility.
-/

public section

open MeasureTheory TauCeti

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

/-- The second Frobenius-Schur indicator multiplies under external tensor products of continuous
finite-dimensional representations of compact groups. -/
theorem frobeniusSchurIndicator_externalTensor :
    frobeniusSchurIndicator (σ.externalTensor τ) (continuous_externalTensor σ τ hσ hτ) =
      frobeniusSchurIndicator σ hσ * frobeniusSchurIndicator τ hτ := by
  have hhaar : haarProb (G × H) = (haarProb G).prod (haarProb H) :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  simpa only [frobeniusSchurIndicator_def, hhaar, coe_character,
    toRepresentation_externalTensor, Representation.char_externalTensor, Prod.fst_mul,
    Prod.snd_mul] using
    integral_prod_mul (μ := haarProb G) (ν := haarProb H)
      (fun g : G ↦ σ.toRepresentation.character (g * g))
      (fun h : H ↦ τ.toRepresentation.character (h * h))

end ContRepresentation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.RepresentationTheory.Compact.Character.Isotypic.External

/-!
# Matching isotypic blocks of compact external tensor products

Pure tensors from the two selected isotypic components are fixed by the product-group
normalized character operator. Only this block interpretation requires the selected
representations to be irreducible.
-/

public section

noncomputable section

open TauCeti
open scoped TensorProduct MonoidAlgebra

namespace ContRepresentation

variable {G H V W X Y : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]

/-- The product character operator fixes pure tensors from matching isotypic components. -/
theorem isotypicProjector_externalTensor_tmul_of_mem_isotypicComponent
    (ρ : ContRepresentation ℂ G V) (η : ContRepresentation ℂ H W)
    (σ : ContRepresentation ℂ G X) (τ : ContRepresentation ℂ H Y)
    (hρ : Continuous ρ) (hη : Continuous η) (hσ : Continuous σ) (hτ : Continuous τ)
    (hiσ : Representation.IsIrreducible σ.toRepresentation)
    (hiτ : Representation.IsIrreducible τ.toRepresentation) (v : V) (w : W)
    (hv : ρ.toRepresentation.asModuleEquiv.symm v ∈
      isotypicComponent ℂ[G] ρ.toRepresentation.asModule σ.toRepresentation.asModule)
    (hw : η.toRepresentation.asModuleEquiv.symm w ∈
      isotypicComponent ℂ[H] η.toRepresentation.asModule τ.toRepresentation.asModule) :
    isotypicProjector (ρ.externalTensor η) (continuous_externalTensor ρ η hρ hη)
        (σ.externalTensor τ) (continuous_externalTensor σ τ hσ hτ) (v ⊗ₜ[ℂ] w) =
      v ⊗ₜ[ℂ] w := by
  rw [isotypicProjector_externalTensor_tmul ρ η σ τ hρ hη hσ hτ,
    isotypicProjector_apply_of_mem_isotypicComponent ρ hρ σ hσ hiσ v hv,
    isotypicProjector_apply_of_mem_isotypicComponent η hη τ hτ hiτ w hw]

end ContRepresentation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.FormalDegree.Basic
public import TauCeti.RepresentationTheory.Continuous.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Formal degree of a compact external tensor product

For normalized Haar measure on a product of compact groups, the formal degree of the external
tensor product of two finite-dimensional irreducible unitary representations is the product of
their formal degrees. The proof combines the existing compact-group dimension formula with
irreducibility of external tensor products and the native tensor-product dimension formula.
-/

public section

open MeasureTheory TauCeti
open scoped TensorProduct

namespace ContRepresentation

variable {𝕜 G H V W : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (G × H)] [BorelSpace (G × H)]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V]
  [SMulCommClass ℝ 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [NormedSpace ℝ W]
  [SMulCommClass ℝ 𝕜 W] [FiniteDimensional 𝕜 W]
  (σ : ContRepresentation 𝕜 G V) (τ : ContRepresentation 𝕜 H W)

/-- The compact external tensor product has formal degree equal to the product of the
formal degrees of its factors, for normalized Haar measure. -/
theorem hasFormalDegree_haarProb_externalTensor
    (hσ : Continuous σ) (hτ : Continuous τ) (huσ : IsUnitary σ) (huτ : IsUnitary τ)
    (hiσ : Representation.IsIrreducible σ.toRepresentation)
    (hiτ : Representation.IsIrreducible τ.toRepresentation) :
    HasFormalDegree (σ.externalTensor τ) (haarProb (G × H))
      (formalDegree σ (haarProb G) * formalDegree τ (haarProb H)) := by
  -- Restrict the 𝕜-action so the real normed space and scalar tower use the same action;
  -- the separate `SMul` fixes this choice before instance search selects the native left action.
  let : SMul ℝ (V ⊗[𝕜] W) := (Module.restrictScalars ℝ 𝕜 (V ⊗[𝕜] W)).toSMul
  let : Module ℝ (V ⊗[𝕜] W) := Module.restrictScalars ℝ 𝕜 _
  let : NormedSpace ℝ (V ⊗[𝕜] W) := NormedSpace.restrictScalars ℝ 𝕜 _
  let : IsScalarTower ℝ 𝕜 (V ⊗[𝕜] W) :=
    IsScalarTower.restrictScalars ℝ 𝕜 _
  have hi : Representation.IsIrreducible (σ.externalTensor τ).toRepresentation := by
    rw [toRepresentation_externalTensor]
    exact Representation.isIrreducible_externalTensor _ _ hiσ hiτ
  rw [formalDegree_haarProb_eq_finrank σ hσ huσ hiσ,
    formalDegree_haarProb_eq_finrank τ hτ huτ hiτ]
  simpa only [Module.finrank_tensorProduct, Nat.cast_mul] using
    hasFormalDegree_haarProb_finrank (σ.externalTensor τ)
      (continuous_externalTensor σ τ hσ hτ) (huσ.externalTensor huτ) hi

/-- Formal degree multiplies under external tensor products of compact irreducible unitary
representations, with normalized Haar measure on each group. -/
theorem formalDegree_haarProb_externalTensor
    (hσ : Continuous σ) (hτ : Continuous τ) (huσ : IsUnitary σ) (huτ : IsUnitary τ)
    (hiσ : Representation.IsIrreducible σ.toRepresentation)
    (hiτ : Representation.IsIrreducible τ.toRepresentation) :
    formalDegree (σ.externalTensor τ) (haarProb (G × H)) =
      formalDegree σ (haarProb G) * formalDegree τ (haarProb H) := by
  have : Nontrivial (V ⊗[𝕜] W) :=
    (Representation.isIrreducible_externalTensor
      σ.toRepresentation τ.toRepresentation hiσ hiτ).nontrivial
  exact (hasFormalDegree_haarProb_externalTensor σ τ hσ hτ huσ huτ hiσ hiτ).formalDegree_eq

end ContRepresentation

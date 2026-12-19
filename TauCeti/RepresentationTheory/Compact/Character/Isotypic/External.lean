/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.RepresentationTheory.Compact.Character.Isotypic.Basic
public import TauCeti.RepresentationTheory.Continuous.TensorProduct

/-!
# Normalized character operators of external tensor products

On pure tensors, the normalized character operator for a product group factors into the
operators for its two factors. The formula uses product Haar probability and bilinear Fubini;
the selected representations need not be irreducible and the actions need not be unitary.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped TensorProduct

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

variable (ρ : ContRepresentation ℂ G V) (η : ContRepresentation ℂ H W)
  (σ : ContRepresentation ℂ G X) (τ : ContRepresentation ℂ H Y)

/-- Normalized character operators factor on pure tensors for compact product groups. -/
theorem isotypicProjector_externalTensor_tmul
    (hρ : Continuous ρ) (hη : Continuous η) (hσ : Continuous σ) (hτ : Continuous τ)
    (v : V) (w : W) :
    isotypicProjector (ρ.externalTensor η) (continuous_externalTensor ρ η hρ hη)
        (σ.externalTensor τ) (continuous_externalTensor σ τ hσ hτ) (v ⊗ₜ[ℂ] w) =
      isotypicProjector ρ hρ σ hσ v ⊗ₜ[ℂ] isotypicProjector η hη τ hτ w := by
  let : SMul ℝ (V ⊗[ℂ] W) := (Module.restrictScalars ℝ ℂ (V ⊗[ℂ] W)).toSMul
  let : Module ℝ (V ⊗[ℂ] W) := Module.restrictScalars ℝ ℂ _
  let : NormedSpace ℝ (V ⊗[ℂ] W) := NormedSpace.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ (V ⊗[ℂ] W) := IsScalarTower.restrictScalars ℝ ℂ _
  let : SMul ℝ V := (Module.restrictScalars ℝ ℂ V).toSMul
  let : Module ℝ V := Module.restrictScalars ℝ ℂ V
  let : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V
  let : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  let : SMulCommClass ℝ ℂ V := inferInstance
  let : SMul ℝ W := (Module.restrictScalars ℝ ℂ W).toSMul
  let : Module ℝ W := Module.restrictScalars ℝ ℂ W
  let : NormedSpace ℝ W := NormedSpace.restrictScalars ℝ ℂ W
  let : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W
  let : SMulCommClass ℝ ℂ W := inferInstance
  let : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let : CompleteSpace (V ⊗[ℂ] W) := FiniteDimensional.completeSpace ℂ _
  have hhaar : haarProb (G × H) = (haarProb G).prod (haarProb H) :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  have hk (g : G) (h : H) :
      isotypicKernel (σ.externalTensor τ) (continuous_externalTensor σ τ hσ hτ) (g, h) =
        isotypicKernel σ hσ g * isotypicKernel τ hτ h := by
    simp only [isotypicKernel_apply, coe_character, toRepresentation_externalTensor,
      Representation.char_externalTensor, Module.finrank_tensorProduct, Nat.cast_mul,
      star_mul', mul_mul_mul_comm]
  have hv : Integrable (fun g ↦ isotypicKernel σ hσ g • ρ g v) (haarProb G) :=
    integrable_continuousMap G ⟨_,
      (isotypicKernel σ hσ).continuous.smul (hρ.clm_apply continuous_const)⟩
  have hw : Integrable (fun h ↦ isotypicKernel τ hτ h • η h w) (haarProb H) :=
    integrable_continuousMap H ⟨_,
      (isotypicKernel τ hτ).continuous.smul (hη.clm_apply continuous_const)⟩
  rw [isotypicProjector_apply, isotypicProjector_apply, isotypicProjector_apply, hhaar]
  convert integral_prod_bilin (TensorProduct.mkL ℂ V W) hv hw using 1
  · apply integral_congr_ae
    filter_upwards [] with z
    simp only [hk, externalTensor_apply, TensorProduct.mapL_tmul,
      TensorProduct.mkL_apply_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul]
    rw [mul_comm]
  · rfl

/-- Operator form of the previous lemma: on a compact product group the normalized character
operator of an external tensor product is the tensor product of the two factor operators. The
pure-tensor identity determines both sides, which are linear, so this is the callable form for
consumers that need the whole operator rather than its values. -/
theorem toContinuousLinearMap_isotypicProjector_externalTensor
    (hρ : Continuous ρ) (hη : Continuous η) (hσ : Continuous σ) (hτ : Continuous τ) :
    (isotypicProjector (ρ.externalTensor η) (continuous_externalTensor ρ η hρ hη)
          (σ.externalTensor τ)
          (continuous_externalTensor σ τ hσ hτ)).toContinuousLinearMap.toLinearMap
      = TensorProduct.map
          (isotypicProjector ρ hρ σ hσ).toContinuousLinearMap.toLinearMap
          (isotypicProjector η hη τ hτ).toContinuousLinearMap.toLinearMap := by
  refine TensorProduct.ext' fun v w ↦ ?_
  simpa only [TensorProduct.map_tmul, ContinuousLinearMap.coe_coe,
    ContIntertwiningMap.toContinuousLinearMap_apply] using
    isotypicProjector_externalTensor_tmul ρ η σ τ hρ hη hσ hτ v w

/-- The range of the product character operator is the `map₂` of the two factor ranges. With
`§6.4`'s range theorem for each factor this identifies the isotypic part of an external tensor
product, and it is the form a consumer wants when the factor ranges are already known. -/
theorem range_isotypicProjector_externalTensor
    (hρ : Continuous ρ) (hη : Continuous η) (hσ : Continuous σ) (hτ : Continuous τ) :
    LinearMap.range (isotypicProjector (ρ.externalTensor η)
          (continuous_externalTensor ρ η hρ hη) (σ.externalTensor τ)
          (continuous_externalTensor σ τ hσ hτ)).toContinuousLinearMap.toLinearMap
      = Submodule.map₂ (TensorProduct.mk ℂ V W)
          (LinearMap.range (isotypicProjector ρ hρ σ hσ).toContinuousLinearMap.toLinearMap)
          (LinearMap.range (isotypicProjector η hη τ hτ).toContinuousLinearMap.toLinearMap) := by
  rw [toContinuousLinearMap_isotypicProjector_externalTensor ρ η σ τ hρ hη hσ hτ,
    TensorProduct.range_map]

end ContRepresentation

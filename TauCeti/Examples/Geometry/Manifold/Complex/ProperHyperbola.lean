/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.ProperEmbedding
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Proper holomorphic embedding of the punctured line as an affine hyperbola

The map `z ↦ ![z, z⁻¹]` embeds the punctured complex line properly onto the complex analytic
curve `{w : Fin 2 → ℂ | w 0 * w 1 = 1}`. Its open inclusion into `ℂ` is not proper.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Springer, 2005, §2.1.
-/

public noncomputable section

open Function Set Topology Manifold
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The punctured complex line and the affine hyperbola -/

section Hyperbola

open TopologicalSpace

/-- The affine hyperbola map sending `z ∈ (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)` to
`![z, z⁻¹] ∈ Fin 2 → ℂ`. -/
def complexHyperbolaEmbedding (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) : Fin 2 → ℂ :=
  ![z.val, z.val⁻¹]

/-- Defining formula for `TauCeti.complexHyperbolaEmbedding`. -/
theorem complexHyperbolaEmbedding_def (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) :
    complexHyperbolaEmbedding z = ![z.val, z.val⁻¹] :=
  (rfl)

@[simp]
theorem complexHyperbolaEmbedding_apply_zero (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) :
    complexHyperbolaEmbedding z 0 = z.val :=
  (rfl)

@[simp]
theorem complexHyperbolaEmbedding_apply_one (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) :
    complexHyperbolaEmbedding z 1 = z.val⁻¹ :=
  (rfl)

/-- The image of `TauCeti.complexHyperbolaEmbedding` is the smooth affine hyperbola
`{w : Fin 2 → ℂ | w 0 * w 1 = 1}`. -/
@[simp]
theorem range_complexHyperbolaEmbedding :
    Set.range complexHyperbolaEmbedding = {w : Fin 2 → ℂ | w 0 * w 1 = 1} := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    simp only [mem_ofPred_eq, complexHyperbolaEmbedding_apply_zero,
      complexHyperbolaEmbedding_apply_one]
    exact mul_inv_cancel₀ (mem_compl_singleton_iff.1 z.property)
  · intro hw
    have hw0 : w 0 ≠ 0 := left_ne_zero_of_mul_eq_one hw
    refine ⟨⟨w 0, mem_compl_singleton_iff.2 hw0⟩, ?_⟩
    ext i
    fin_cases i
    · exact complexHyperbolaEmbedding_apply_zero _
    · exact (complexHyperbolaEmbedding_apply_one _).trans (eq_inv_of_mul_eq_one_right hw).symm

/-- `TauCeti.complexHyperbolaEmbedding` is injective. -/
theorem complexHyperbolaEmbedding_injective : Injective complexHyperbolaEmbedding :=
  fun _ _ h ↦ Subtype.ext (congrFun h 0)

/-- `TauCeti.complexHyperbolaEmbedding` is a closed topological embedding into `Fin 2 → ℂ`. -/
theorem isClosedEmbedding_complexHyperbolaEmbedding :
    IsClosedEmbedding complexHyperbolaEmbedding := by
  have hcont : Continuous complexHyperbolaEmbedding := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_subtypeVal
    · exact Continuous.inv₀ continuous_subtypeVal fun z ↦ mem_compl_singleton_iff.1 z.property
  have hemb : IsEmbedding complexHyperbolaEmbedding :=
    .of_comp hcont (continuous_apply 0) IsEmbedding.subtypeVal
  refine ⟨hemb, ?_⟩
  rw [range_complexHyperbolaEmbedding]
  exact isClosed_eq ((continuous_apply 0).mul (continuous_apply 1)) continuous_const

/-- `TauCeti.complexHyperbolaEmbedding` is a proper map into `Fin 2 → ℂ`. -/
theorem isProperMap_complexHyperbolaEmbedding : IsProperMap complexHyperbolaEmbedding :=
  isClosedEmbedding_complexHyperbolaEmbedding.isProperMap

/-- `TauCeti.complexHyperbolaEmbedding` is holomorphic on
`(⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)`. -/
theorem mdifferentiable_complexHyperbolaEmbedding :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) complexHyperbolaEmbedding := by
  intro z
  have hz : z.val ≠ 0 := mem_compl_singleton_iff.1 z.property
  have hF : DifferentiableAt ℂ (fun w : ℂ ↦ ![w, w⁻¹]) z.val := by
    refine differentiableAt_pi.2 fun i ↦ ?_
    fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_inv hz
  have hsub : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (Subtype.val : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ) z :=
    (Manifold.IsSmoothEmbedding.of_opens (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ))
      |>.contMDiff.mdifferentiableAt one_ne_zero
  exact hF.mdifferentiableAt.comp z hsub

/-- `TauCeti.complexHyperbolaEmbedding` has injective differential at every point of
`(⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)`. -/
theorem injective_mfderiv_complexHyperbolaEmbedding
    (z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ)) :
    Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) complexHyperbolaEmbedding z) := by
  let π₀ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  have hcomp : π₀ ∘ complexHyperbolaEmbedding =
      (Subtype.val : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ) :=
    funext fun w ↦ by simp [π₀]
  have hinj : Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ)
      (Subtype.val : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ) z) :=
    (Manifold.IsImmersion.of_opens (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ))
      |>.mfderiv_injective one_ne_zero z
  exact injective_mfderiv_of_injective_mfderiv_comp π₀.mdifferentiableAt
    (mdifferentiable_complexHyperbolaEmbedding z) (by rwa [hcomp])

/-- `TauCeti.complexHyperbolaEmbedding` is a `C^n` smooth embedding for every `n : ℕ∞ω`. -/
theorem isSmoothEmbedding_complexHyperbolaEmbedding (n : ℕ∞ω) :
    IsSmoothEmbedding 𝓘(ℂ) 𝓘(ℂ, Fin 2 → ℂ) n complexHyperbolaEmbedding :=
  isSmoothEmbedding_of_isProperMap_of_injective_mfderiv complexHyperbolaEmbedding_injective
    isProperMap_complexHyperbolaEmbedding injective_mfderiv_complexHyperbolaEmbedding n

/-- The smooth affine hyperbola `{w : Fin 2 → ℂ | w 0 * w 1 = 1}` is a `1`-dimensional complex
analytic submanifold of `Fin 2 → ℂ`. -/
theorem isAnalyticSubmanifold_setOf_mul_eq_one :
    IsAnalyticSubmanifold 1 {w : Fin 2 → ℂ | w 0 * w 1 = 1} := by
  have hne : Nonempty (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) :=
    ⟨⟨1, mem_compl_singleton_iff.2 one_ne_zero⟩⟩
  have hsub := isMAnalyticSubmanifold_range_of_isProperMap_of_injective_mfderiv
    (I := 𝓘(ℂ)) (J := 𝓘(ℂ, Fin 2 → ℂ)) (ContinuousLinearEquiv.refl ℂ (Fin 2 → ℂ))
    complexHyperbolaEmbedding_injective isProperMap_complexHyperbolaEmbedding
    injective_mfderiv_complexHyperbolaEmbedding
  rw [Module.finrank_self, range_complexHyperbolaEmbedding, isMAnalyticSubmanifold_model_refl_iff]
    at hsub
  exact hsub

/-- In contrast with `TauCeti.isProperMap_complexHyperbolaEmbedding`, the open inclusion
`(⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ` is not a proper map, since `{0}ᶜ` is not closed
in `ℂ`. -/
theorem not_isProperMap_subtypeVal_compl_zero :
    ¬ IsProperMap (Subtype.val : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens ℂ) → ℂ) := by
  rw [IsInducing.subtypeVal.isProperMap_iff_isClosed_range, Subtype.range_coe]
  exact fun h ↦ not_isOpen_singleton (0 : ℂ) (isClosed_compl_iff.1 h)

end Hyperbola

end TauCeti

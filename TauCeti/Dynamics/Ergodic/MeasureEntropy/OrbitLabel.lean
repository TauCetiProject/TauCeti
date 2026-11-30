/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.OrbitWindow
public import TauCeti.InformationTheory.PartitionEntropy

/-!
# Entropy of orbit labels under right translation of the window

For a group action, translating a window `F` on the right by `h` reads the orbit label of `ξ`
along `F` at `h • x`, up to the reindexing `g ↦ g * h⁻¹` of the window
(`TauCeti.orbitLabel_image_mulRight_eq_comp`). If `h • ·` preserves `μ`, the two orbit labels
therefore have the same entropy (`TauCeti.countablePartitionEntropy_orbitLabel_image_mulRight`):
relabeling by an injection and composing with a measure-preserving map do not change the entropy.
-/

public section

open Finset MeasureTheory

namespace TauCeti

variable {M X A : Type*} [Group M] [MulAction M X] [DecidableEq M]

/-- The reindexing of labels along a window by the right translation `g ↦ g * h⁻¹`, from the
window `F` to the translated window `F * h`. -/
def windowMulRightRelabel (F : Finset M) (h : M) (w : F → A) : F.image (· * h) → A :=
  fun g ↦ w ⟨(g : M) * h⁻¹, by
    obtain ⟨k, hk, hkg⟩ := mem_image.1 g.property
    rw [← hkg, mul_inv_cancel_right]
    exact hk⟩

theorem windowMulRightRelabel_apply (F : Finset M) (h : M) (w : F → A) (g : F.image (· * h)) :
    windowMulRightRelabel F h w g = w ⟨(g : M) * h⁻¹, by
      obtain ⟨k, hk, hkg⟩ := mem_image.1 g.property
      rw [← hkg, mul_inv_cancel_right]
      exact hk⟩ :=
  (rfl)

/-- The reindexing along a right translation is injective. -/
theorem windowMulRightRelabel_injective (F : Finset M) (h : M) :
    Function.Injective (windowMulRightRelabel (A := A) F h) := fun w w' hww' ↦ funext fun k ↦ by
  have := congrFun hww' ⟨(k : M) * h, mem_image_of_mem _ k.property⟩
  simpa [windowMulRightRelabel_apply] using this

/-- **Right translation of a window, for group actions.** The orbit label along `F * h` is the
orbit label along `F` at `h • x`, reindexed by `g ↦ g * h⁻¹`. -/
theorem orbitLabel_image_mulRight_eq_comp (F : Finset M) (h : M) (ξ : X → A) :
    orbitLabel (F.image (· * h)) ξ =
      windowMulRightRelabel F h ∘ orbitLabel F ξ ∘ (h • ·) := by
  ext x g
  simp [windowMulRightRelabel_apply, mul_smul]

/-- **Entropy invariance under right translation.** If `h • ·` preserves `μ`, the orbit labels
of a measurable label along `F` and along `F * h` have the same entropy. -/
theorem countablePartitionEntropy_orbitLabel_image_mulRight [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure X} (F : Finset M) {h : M}
    (hh : MeasurePreserving (h • ·) μ μ) {ξ : X → A} (hξ : Measurable ξ)
    (hsmul : ∀ g ∈ F, Measurable (g • · : X → X)) :
    countablePartitionEntropy μ (orbitLabel (F.image (· * h)) ξ) =
      countablePartitionEntropy μ (orbitLabel F ξ) := by
  rw [orbitLabel_image_mulRight_eq_comp,
    countablePartitionEntropy_comp_of_injective _ (windowMulRightRelabel_injective F h)]
  exact countablePartitionEntropy_comp_of_measurePreserving hh (measurable_orbitLabel F hξ hsmul)

end TauCeti

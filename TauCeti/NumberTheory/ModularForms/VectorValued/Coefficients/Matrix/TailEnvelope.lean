/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.NumberTheory.ModularForms.VectorValued.Coefficients.Matrix.Transport
/-!
# Whole-tail certificates after finite matrix action

The row sum of entry norms times component remainder bounds controls the transformed
remainder. A real transformed main term dominating that bound, an exact inclusive prefix,
and independent integer-cast tail witnesses give a certificate for the transformed
dictionary. The estimates and witnesses are supplied for the chosen target coordinates.

This contribution was aided by Muse Spark and Codex.
-/
public section
open scoped BigOperators Matrix
namespace TauCeti.ModularForms.VectorValued.Coefficients

/-- Sum the component error bounds with the norms of the corresponding matrix entries. -/
noncomputable def matrixWholeError {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (E : ι → ℤ → ℝ) : κ → ℤ → ℝ := fun j n ↦ ∑ i, ‖A j i‖ * E i n

/-- Evaluation of a matrix error envelope is its row-weighted sum. -/
@[simp]
theorem matrixWholeError_apply {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (E : ι → ℤ → ℝ) (j : κ) (n : ℤ) :
    matrixWholeError A E j n = ∑ i, ‖A j i‖ * E i n := (rfl)

/-- Support, an inclusive exact prefix, integer-cast tail witnesses and a dominating real
transformed main term give a whole-tail certificate for the transformed dictionary. -/
noncomputable def matrixWholeTailCertificate {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ) (L B : κ → ℤ) (R : κ → ℤ → ℝ)
    (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i n = 0)
    (hp : ∀ j n, L j ≤ n → n ≤ B j → ∃ a : ℕ, matrixCoefficients A c j n = (a : ℂ))
    (hi : ∀ j n, B j < n → ∃ z : ℤ, matrixCoefficients A c j n = (z : ℂ))
    (hm : ∀ j n, B j < n → matrixCoefficients A m j n = (R j n : ℂ))
    (he : ∀ j i n, B j < n → A j i ≠ 0 → ‖c i n - m i n‖ ≤ E i n)
    (hd : ∀ j n, B j < n → matrixWholeError A E j n ≤ R j n) :
    VectorTailCertificate (matrixCoefficients A c) where
  lower := L
  cutoff := B
  below := matrixCoefficients_below A c L hl
  finitePrefix := hp
  tailIntCast := hi
  tailEstimate := by
    intro j n hn
    have h : ‖matrixCoefficients A c j n - matrixCoefficients A m j n‖ ≤
        matrixWholeError A E j n := by
      simpa only [matrixCoefficients_apply, matrixWholeError_apply, Matrix.mulVec_apply_eq_sum]
        using Matrix.norm_mulVec_sub_le A (fun i ↦ c i n) (fun i ↦ m i n)
          (fun i ↦ E i n) j (fun i hz ↦ he j i n hn hz)
    rw [hm j n hn] at h
    exact ⟨R j n, matrixWholeError A E j n, h, hd j n hn⟩

end TauCeti.ModularForms.VectorValued.Coefficients

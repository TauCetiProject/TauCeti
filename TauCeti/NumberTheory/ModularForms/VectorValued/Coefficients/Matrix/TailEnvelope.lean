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
remainder. A real transformed main term dominating that bound, together with reality and
prefix nonnegativity of the transformed coefficients, gives a nonnegativity certificate for the
transformed dictionary. Reality, prefix signs and estimates are supplied for the chosen target
coordinates; integrality is not involved.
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

/-- Support at nonzero entries, reality and inclusive prefix nonnegativity of the transformed
coefficients, and a real transformed main term dominating the matrix error envelope give a
nonnegativity certificate for the transformed dictionary. -/
noncomputable def matrixWholeTailCertificate {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (c m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ) (L B : κ → ℤ) (R : κ → ℤ → ℝ)
    (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i n = 0)
    (hr : ∀ j n, (matrixCoefficients A c j n).im = 0)
    (hp : ∀ j n, L j ≤ n → n ≤ B j → 0 ≤ (matrixCoefficients A c j n).re)
    (hm : ∀ j n, B j < n → matrixCoefficients A m j n = (R j n : ℂ))
    (he : ∀ j i n, B j < n → A j i ≠ 0 → ‖c i n - m i n‖ ≤ E i n)
    (hd : ∀ j n, B j < n → matrixWholeError A E j n ≤ R j n) :
    VectorTailCertificate (matrixCoefficients A c) where
  lower := L
  cutoff := B
  below := matrixCoefficients_eq_zero_of_lt A c L hl
  im_eq_zero := hr
  prefix_re_nonneg := hp
  tailEstimate := by
    intro j n hn
    have h : ‖matrixCoefficients A c j n - matrixCoefficients A m j n‖ ≤
        matrixWholeError A E j n := by
      simpa only [matrixCoefficients_apply, matrixWholeError_apply, Matrix.mulVec_apply_eq_sum]
        using Matrix.norm_mulVec_sub_le A (fun i ↦ c i n) (fun i ↦ m i n)
          (fun i ↦ E i n) j (fun i hz ↦ he j i n hn hz)
    rw [hm j n hn] at h
    exact ⟨R j n, matrixWholeError A E j n, h, hd j n hn⟩

section matrixWholeTailCertificate

variable {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ) (c m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ)
  (L B : κ → ℤ) (R : κ → ℤ → ℝ) (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i n = 0)
  (hr : ∀ j n, (matrixCoefficients A c j n).im = 0)
  (hp : ∀ j n, L j ≤ n → n ≤ B j → 0 ≤ (matrixCoefficients A c j n).re)
  (hm : ∀ j n, B j < n → matrixCoefficients A m j n = (R j n : ℂ))
  (he : ∀ j i n, B j < n → A j i ≠ 0 → ‖c i n - m i n‖ ≤ E i n)
  (hd : ∀ j n, B j < n → matrixWholeError A E j n ≤ R j n)

/-- The transformed certificate uses the supplied row lower bounds. -/
@[simp]
theorem matrixWholeTailCertificate_lower :
    (matrixWholeTailCertificate A c m E L B R hl hr hp hm he hd).lower = L := (rfl)

/-- The transformed certificate uses the supplied row cutoffs. -/
@[simp]
theorem matrixWholeTailCertificate_cutoff :
    (matrixWholeTailCertificate A c m E L B R hl hr hp hm he hd).cutoff = B := (rfl)

end matrixWholeTailCertificate

end TauCeti.ModularForms.VectorValued.Coefficients

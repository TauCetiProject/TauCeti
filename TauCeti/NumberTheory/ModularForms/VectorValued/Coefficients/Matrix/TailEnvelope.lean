/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.NumberTheory.ModularForms.VectorValued.Coefficients.Matrix.Transport
public import TauCeti.LinearAlgebra.Matrix.MulVec.Bounds
/-!
# Whole-tail sign certificates after finite matrix action

The row sum of entry norms times the shifted component remainder bounds controls the transformed
remainder. A real transformed main term dominating that bound, together with support and prefix
nonnegativity of the transformed coefficients, gives a `TauCeti.ComplexCoefficientSignCertificate`
for the transformed dictionary. Prefix signs and estimates are supplied for the chosen target
coordinates; reality and integrality are not involved.
-/
public section
open scoped BigOperators Matrix
namespace TauCeti.ModularForms.VectorValued.Coefficients

/-- Sum the shifted component error bounds with the norms of the corresponding matrix entries. -/
noncomputable def matrixWholeError {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (d : κ → ι → ℤ) (E : ι → ℤ → ℝ) : κ → ℤ → ℝ := fun j n ↦ ∑ i, ‖A j i‖ * E i (n - d j i)

/-- Evaluation of a matrix error envelope is its row-weighted sum. -/
@[simp]
theorem matrixWholeError_apply {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (d : κ → ι → ℤ) (E : ι → ℤ → ℝ) (j : κ) (n : ℤ) :
    matrixWholeError A d E j n = ∑ i, ‖A j i‖ * E i (n - d j i) := (rfl)

/-- Support at nonzero entries, inclusive prefix nonnegativity of the transformed coefficients,
and a real transformed main term dominating the matrix error envelope give a sign certificate
for the transformed dictionary. -/
noncomputable def matrixWholeTailCertificate {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ)
    (d : κ → ι → ℤ) (c m : ι → ℤ → ℂ) (E : ι → ℤ → ℝ) (L B : κ → ℤ) (R : κ → ℤ → ℝ)
    (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i (n - d j i) = 0)
    (hp : ∀ j n, L j ≤ n → n ≤ B j → 0 ≤ (mulVecCoefficients A d c j n).re)
    (hm : ∀ j n, B j < n → mulVecCoefficients A d m j n = (R j n : ℂ))
    (he : ∀ j i n, B j < n → A j i ≠ 0 → ‖c i (n - d j i) - m i (n - d j i)‖ ≤ E i (n - d j i))
    (hd : ∀ j n, B j < n → matrixWholeError A d E j n ≤ R j n) :
    ComplexCoefficientSignCertificate (mulVecCoefficients A d c) where
  lower := L
  cutoff := B
  main j n _ := R j n
  error j n _ := matrixWholeError A d E j n
  eq_zero_of_lt_lower := mulVecCoefficients_eq_zero_of_lt A d c L hl
  prefix_re_nonneg := hp
  tail_norm_sub_main_le_error j n hn := by
    rw [← hm j n hn]
    simpa only [mulVecCoefficients_apply, matrixWholeError_apply, Matrix.mulVec_apply_eq_sum]
      using Matrix.norm_mulVec_apply_sub_mulVec_apply_le A (fun i ↦ c i (n - d j i))
        (fun i ↦ m i (n - d j i)) (fun i ↦ E i (n - d j i)) j (fun i hz ↦ he j i n hn hz)
  tail_error_le_main j n hn := hd j n hn

section matrixWholeTailCertificate

variable {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℂ) (d : κ → ι → ℤ) (c m : ι → ℤ → ℂ)
  (E : ι → ℤ → ℝ) (L B : κ → ℤ) (R : κ → ℤ → ℝ)
  (hl : ∀ j i n, A j i ≠ 0 → n < L j → c i (n - d j i) = 0)
  (hp : ∀ j n, L j ≤ n → n ≤ B j → 0 ≤ (mulVecCoefficients A d c j n).re)
  (hm : ∀ j n, B j < n → mulVecCoefficients A d m j n = (R j n : ℂ))
  (he : ∀ j i n, B j < n → A j i ≠ 0 → ‖c i (n - d j i) - m i (n - d j i)‖ ≤ E i (n - d j i))
  (hd : ∀ j n, B j < n → matrixWholeError A d E j n ≤ R j n)

/-- The transformed certificate uses the supplied row lower bounds. -/
@[simp]
theorem matrixWholeTailCertificate_lower :
    (matrixWholeTailCertificate A d c m E L B R hl hp hm he hd).lower = L := (rfl)

/-- The transformed certificate uses the supplied row cutoffs. -/
@[simp]
theorem matrixWholeTailCertificate_cutoff :
    (matrixWholeTailCertificate A d c m E L B R hl hp hm he hd).cutoff = B := (rfl)

/-- The transformed certificate's main term is the supplied real main term. -/
@[simp]
theorem matrixWholeTailCertificate_main (j : κ) (n : ℤ)
    (hn : (matrixWholeTailCertificate A d c m E L B R hl hp hm he hd).cutoff j < n) :
    (matrixWholeTailCertificate A d c m E L B R hl hp hm he hd).main j n hn = R j n := (rfl)

/-- The transformed certificate's error bound is the matrix error envelope. -/
@[simp]
theorem matrixWholeTailCertificate_error (j : κ) (n : ℤ)
    (hn : (matrixWholeTailCertificate A d c m E L B R hl hp hm he hd).cutoff j < n) :
    (matrixWholeTailCertificate A d c m E L B R hl hp hm he hd).error j n hn =
      matrixWholeError A d E j n := (rfl)

end matrixWholeTailCertificate

end TauCeti.ModularForms.VectorValued.Coefficients

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Tight-frame matrices in real coordinates

Let `E` be a CM field with CM type `Φ` and Weil data `W`. Given a family `w : I → E` and a complex
scale `b`, this file defines the Kronecker-product matrix `TauCeti.WeilData.frameMatrix` on the
real coordinates `ℂ^{Φ × n}` whose `(j, k)`-row is the linear functional
`z ↦ b * ∑ τ, W.realScale τ * conj (Φ.embedding τ (w j)) * z (τ, k)`.

On the real image `W.realImage γ` of a rational vector `γ : n → E`, the real scales cancel and each
row evaluates to the Hermitian trace pairing `b * ∑ τ, Φ.embedding τ (γ k) * conj (Φ.embedding τ
(w j))` (`TauCeti.WeilData.frameMatrix_mulVec_realImage`). When `w` is a tight frame of real frame
bound `M` with multiplicities `m : I → ℕ` for `Φ` and `A > 0` satisfies
`A = ‖b‖² * M / (2 * τ W.j)` at every infinite place `τ`, the matrix `A_w` satisfies the isometry
identity `(π / A) • (A_wᴴ * diagonal m * A_w) = 1`
(`TauCeti.WeilData.smul_conjTranspose_mul_diagonal_mul_frameMatrix_eq_one`).

## Provenance

Adapted from `New.Parameters.resolutionLinearForm`, `New.Parameters.resolutionLinearForm_realImage`,
and `New.Parameters.sum_pullForm_resolutionLinearForm_apply` in
`grh/src/New/Derivatives/Vacuum/TightFrames.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized from `New.Parameters` to arbitrary `WeilData` and
real frame bounds `M : ℝ`.

## References

* J. H. Conway, N. J. A. Sloane, *Low-dimensional lattices V*, Proc. Roy. Soc. London Ser. A 426
  (1989), 211–232.
* T. Finis, *Divisibility of anticyclotomic L-functions and theta functions with complex
  multiplication*, Ann. of Math. 163 (2006), 767–807.
-/

public section
noncomputable section

open Complex Matrix NumberField
open scoped Real ComplexConjugate Kronecker

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
variable (n : Type*) [DecidableEq n] {I : Type*}

/-- The matrix of linear forms in real coordinates `ℂ^{Φ × n}` attached to a frame `w : I → E` at
complex scale `b`, formed as the Kronecker product of the single-coordinate frame matrix
`(j, τ) ↦ b * W.realScale τ * conj (Φ.embedding τ (w j))` with the identity matrix on `n`. -/
def frameMatrix (b : ℂ) (w : I → E) : Matrix (I × n) (InfinitePlace E × n) ℂ :=
  (Matrix.of fun j τ ↦ b * (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j))) ⊗ₖ (1 : Matrix n n ℂ)

/-- Kronecker-product definition of `TauCeti.WeilData.frameMatrix`. -/
theorem frameMatrix_def (b : ℂ) (w : I → E) :
    W.frameMatrix n b w =
      (Matrix.of fun j τ ↦ b * (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j))) ⊗ₖ
        (1 : Matrix n n ℂ) := (rfl)

variable {n}

/-- Entrywise formula for `TauCeti.WeilData.frameMatrix`. -/
@[simp]
theorem frameMatrix_apply (b : ℂ) (w : I → E) (i : I × n) (p : InfinitePlace E × n) :
    W.frameMatrix n b w i p =
      if i.2 = p.2 then b * (W.realScale p.1 : ℂ) * conj (Φ.embedding p.1 (w i.1)) else 0 := by
  simp [frameMatrix_def, Matrix.one_apply]

/-- Action of `TauCeti.WeilData.frameMatrix` on a vector `z ∈ ℂ^{Φ × n}`. -/
theorem frameMatrix_mulVec_apply [Fintype n] (b : ℂ) (w : I → E)
    (z : InfinitePlace E × n → ℂ) (j : I) (k : n) :
    (W.frameMatrix n b w *ᵥ z) (j, k) =
      b * ∑ τ : InfinitePlace E,
        (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j)) * z (τ, k) := by
  simp only [mulVec, dotProduct, frameMatrix_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, mul_assoc]

/-- On the real image `W.realImage γ` of a rational vector `γ : n → E`, the real scales cancel and
row `(j, k)` evaluates to `b * ∑ τ, Φ_τ (γ k) * conj (Φ_τ (w j))`. -/
theorem frameMatrix_mulVec_realImage [Fintype n] (b : ℂ) (w : I → E) (γ : n → E) (j : I) (k : n) :
    (W.frameMatrix n b w *ᵥ W.realImage γ) (j, k) =
      b * ∑ τ : InfinitePlace E, Φ.embedding τ (γ k) * conj (Φ.embedding τ (w j)) := by
  rw [frameMatrix_mulVec_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [W.realImage_apply]
  have hκ : (W.realScale τ : ℂ) ≠ 0 := W.ofReal_realScale_ne_zero τ
  field_simp [hκ]

/-- **Tight-frame isometry in real coordinates.** If `w : I → E` is a tight frame of real frame
bound `M` with multiplicities `m` for the CM type `Φ` and `A > 0` satisfies
`A = ‖b‖² * M / (2 * τ W.j)` at every infinite place `τ`, then
`(π / A) • (A_wᴴ * diagonal m * A_w) = 1`. -/
theorem smul_conjTranspose_mul_diagonal_mul_frameMatrix_eq_one [DecidableEq (InfinitePlace E)]
    [Fintype n] [Fintype I] [DecidableEq I]
    {b : ℂ} {w : I → E} {m : I → ℕ} {M A : ℝ} (hA : 0 < A)
    (hw : ∀ τ₁ τ₂ : InfinitePlace E,
      ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) =
        if τ₁ = τ₂ then (M : ℂ) else 0)
    (harea : ∀ τ : InfinitePlace E, A = ‖b‖ ^ 2 * M / (2 * τ W.j)) :
    ((π / A : ℝ) : ℂ) •
        ((W.frameMatrix n b w)ᴴ * Matrix.diagonal (fun i : I × n ↦ (m i.1 : ℂ)) *
          W.frameMatrix n b w) = 1 := by
  let B : Matrix I (InfinitePlace E) ℂ :=
    Matrix.of fun j τ ↦ b * (W.realScale τ : ℂ) * conj (Φ.embedding τ (w j))
  have hdiag : Matrix.diagonal (fun i : I × n ↦ (m i.1 : ℂ)) =
      Matrix.diagonal (fun j : I ↦ (m j : ℂ)) ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1; ext ⟨j, k⟩; simp
  have hB : ((π / A : ℝ) : ℂ) • (Bᴴ * Matrix.diagonal (fun j : I ↦ (m j : ℂ)) * B) = 1 := by
    ext τ₁ τ₂
    simp only [Matrix.smul_apply, Matrix.conjTranspose_mul_diagonal_mul_apply, Matrix.one_apply,
      smul_eq_mul, B, Matrix.of_apply]
    have hsum :
        ∑ j : I, star (b * (W.realScale τ₁ : ℂ) * conj (Φ.embedding τ₁ (w j))) * (m j : ℂ) *
            (b * (W.realScale τ₂ : ℂ) * conj (Φ.embedding τ₂ (w j))) =
          ((‖b‖ ^ 2 : ℝ) : ℂ) * (W.realScale τ₁ : ℂ) * (W.realScale τ₂ : ℂ) *
            ∑ j : I, (m j : ℂ) * Φ.embedding τ₁ (w j) * conj (Φ.embedding τ₂ (w j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [RCLike.star_def, map_mul, conj_ofReal, conj_conj]
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      ring
    rw [hsum, hw]
    by_cases hτ : τ₁ = τ₂
    · subst hτ
      simp only [↓reduceIte]
      have hscale : (W.realScale τ₁ : ℂ) * (W.realScale τ₁ : ℂ) =
          ((2 * π * τ₁ W.j : ℝ) : ℂ)⁻¹ := by
        rw [← sq, ← Complex.ofReal_pow, W.realScale_sq, Complex.ofReal_inv]
      have hpos : (0 : ℝ) < τ₁ W.j := W.apply_j_pos τ₁
      rw [mul_assoc ((‖b‖ ^ 2 : ℝ) : ℂ) (W.realScale τ₁ : ℂ), hscale, harea τ₁]
      have hden : (‖b‖ ^ 2 * M : ℝ) ≠ 0 := by
        intro h0; have := harea τ₁; rw [h0, zero_div] at this; linarith
      have hdenC : ((‖b‖ : ℂ) ^ 2 * (M : ℂ)) ≠ 0 := by exact_mod_cast hden
      have hb : (‖b‖ : ℂ) ≠ 0 := (pow_ne_zero_iff two_ne_zero).mp (left_ne_zero_of_mul hdenC)
      have hM : (M : ℂ) ≠ 0 := right_ne_zero_of_mul hdenC
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hj : (τ₁ W.j : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp [hb, hM, hπ, hj]
    · simp [hτ]
  rw [frameMatrix_def, hdiag, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one,
    ← Matrix.smul_kronecker, hB, Matrix.one_kronecker_one]

end TauCeti.WeilData

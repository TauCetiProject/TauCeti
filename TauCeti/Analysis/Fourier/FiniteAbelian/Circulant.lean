/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Circulant
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Positive definite group matrices on finite abelian groups

The group matrix of `f` has entry `f (x - y)` in row `x` and column `y`. Over `ℂ` its
sesquilinear form is diagonal in the character basis. Each diagonal entry is the corresponding
unnormalized Fourier coefficient times the group order `∑ x, ‖ψ x‖ ^ 2 = |G|` for a character `ψ`.

Combining the eigenvector identity `Matrix.circulant_mulVec_addChar` with character
orthogonality (`AddChar.sum_eq_ite`) gives the entries of this form. Over `ℂ` there are
enough characters to test positive definiteness, so strict positivity of all the Fourier
coefficients also forces the matrix to be Hermitian.
-/

public section

open Matrix ComplexConjugate
open scoped ComplexOrder

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The form of a group matrix pairs distinct characters to zero. On a single character
it gives the group order times the corresponding unnormalized Fourier coefficient. -/
theorem AddChar.star_dotProduct_circulant_mulVec {𝕜 : Type*} [RCLike 𝕜]
    (ψ χ : AddChar G 𝕜) (f : G → 𝕜) :
    star ⇑ψ ⬝ᵥ circulant f *ᵥ ⇑χ =
      if ψ = χ then (Fintype.card G : 𝕜) * ∑ x, conj (χ x) * f x else 0 := by
  have horth : star ⇑ψ ⬝ᵥ ⇑χ = if ψ = χ then (Fintype.card G : 𝕜) else 0 := by
    rw [dotProduct_comm]
    simpa only [dotProduct, Pi.star_apply, RCLike.star_def, AddChar.sub_apply,
      AddChar.map_neg_eq_conj, sub_eq_zero, eq_comm (a := χ)] using AddChar.sum_eq_ite (χ - ψ)
  rw [circulant_mulVec_addChar, dotProduct_smul, smul_eq_mul, horth, mul_comm]
  simp only [ite_mul, zero_mul, AddChar.map_neg_eq_conj, mul_comm (f _)]

/-- The group matrix of a complex function on a finite abelian group is positive definite
if and only if every unnormalized Fourier coefficient is real and strictly positive. -/
theorem Matrix.posDef_circulant_iff_forall_sum_conj_mul_pos (f : G → ℂ) :
    (circulant f).PosDef ↔ ∀ ψ : AddChar G ℂ, 0 < ∑ x, conj (ψ x) * f x := by
  classical
  -- Index the characters by the group so that the change of basis is a square matrix.
  let e : G ≃ AddChar G ℂ := Fintype.equivOfCardEq AddChar.card_eq.symm
  let U : Matrix G G ℂ := Matrix.of fun x i ↦ e i x
  have hcol (i : G) : U.col i = ⇑(e i) := by simp [U, col_apply']
  have hU : IsUnit U := by
    apply linearIndependent_col_iff_isUnit.mp
    rw [funext hcol]
    exact (AddChar.linearIndependent G ℂ).comp e e.injective
  have hdiag : Uᴴ * circulant f * U =
      diagonal fun i ↦ (Fintype.card G : ℂ) * ∑ x, conj (e i x) * f x := by
    ext i j
    simp only [conjTranspose_mul_mul_apply, hcol, AddChar.star_dotProduct_circulant_mulVec,
      e.injective.eq_iff, diagonal_apply]
    grind
  have hcard : 0 < (Fintype.card G : ℂ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Matrix.IsUnit.posDef_star_left_conjugate_iff hU, star_eq_conjTranspose, hdiag,
    posDef_diagonal_iff, e.surjective.forall]
  simp only [mul_pos_iff_of_pos_left hcard]

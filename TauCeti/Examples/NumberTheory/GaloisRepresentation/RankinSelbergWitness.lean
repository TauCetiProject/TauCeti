/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.NumberTheory.GaloisRepresentation.RankinSelbergWitness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import TauCeti.Algebra.Group.Units.PowEq

/-!
# Examples of Rankin–Selberg witnesses

The predicate `TauCeti.IsRankinSelbergWitness` in the smallest ranks `(2, 3)`, over `𝔽₁₁`. With

* `γ₀ = (B₀, 2) j`, where `B₀ = (0 1; 2 0)`, so that `h_{γ₀} = diag(1, 4)`,
* `γ₁ = (B₁, 1) j`, where `B₁ = 1 ⊕ (0 1; 2 0)`, so that `h_{γ₁} = diag(1, 6, 2)`, and
* `ξ = 2`,

the eigenvalues of `h_{γ₀} ⊗ h_{γ₁}` are `1, 6, 2, 4, 2, 8`, so `1` is simple in all three spectra,
`-1 = 10` is not an eigenvalue of `h_{γ₀}`, and `-ξ = 9` is not one of `h_{γ₁}`.

Since `ξ² ≠ 1` in a witness, there is none over `𝔽₂` or `𝔽₃`, in any ranks. Finally, the square of
`(1, -1) j` has component `-1` in `GL_n`; in positive rank over a ring in which `-1 ≠ 1` this is not
`1`, although the matrix component `1` of `(1, -1) j` squares to `1`. So `h_γ` is computed from the
square in `𝒢_n` and not from the square of the matrix.
-/

public section

open Matrix SemidirectProduct Polynomial
open scoped Kronecker

namespace TauCeti

open CHTGroup

namespace RankinSelbergWitnessExample

private instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The unit `2` of `𝔽₁₁`. -/
def two : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩

/-- The value of `two` is `2`. -/
@[simp]
theorem val_two : (two : ZMod 11) = 2 := (rfl)

/-- The matrix `(0 1; 2 0)`. -/
def B₀ : GL (Fin 2) (ZMod 11) :=
  ⟨!![0, 1; 2, 0], !![0, 6; 1, 0], by decide, by decide⟩

/-- The entries of `B₀`. -/
@[simp]
theorem val_B₀ : (B₀ : Matrix (Fin 2) (Fin 2) (ZMod 11)) = !![0, 1; 2, 0] := (rfl)

/-- The matrix `1 ⊕ (0 1; 2 0)`. -/
def B₁ : GL (Fin 3) (ZMod 11) :=
  ⟨!![1, 0, 0; 0, 0, 1; 0, 2, 0], !![1, 0, 0; 0, 0, 6; 0, 1, 0], by decide, by decide⟩

/-- The entries of `B₁`. -/
@[simp]
theorem val_B₁ :
    (B₁ : Matrix (Fin 3) (Fin 3) (ZMod 11)) = !![1, 0, 0; 0, 0, 1; 0, 2, 0] := (rfl)

/-- The element `(B₀, 2) j` of `𝒢₂(𝔽₁₁)`. -/
noncomputable def γ₀ : CHTGroup (Fin 2) (ZMod 11) := inl (B₀, two) * j _ _

/-- The defining formula `γ₀ = (B₀, 2) j`. -/
theorem γ₀_def : γ₀ = inl (B₀, two) * j _ _ := (rfl)

/-- The element `(B₁, 1) j` of `𝒢₃(𝔽₁₁)`. -/
noncomputable def γ₁ : CHTGroup (Fin 3) (ZMod 11) := inl (B₁, 1) * j _ _

/-- The defining formula `γ₁ = (B₁, 1) j`. -/
theorem γ₁_def : γ₁ = inl (B₁, 1) * j _ _ := (rfl)

/-- `h_{γ₀} = diag(1, 4)`. -/
theorem squareGL_γ₀ : (squareGL γ₀ : Matrix (Fin 2) (Fin 2) (ZMod 11)) = diagonal ![1, 4] := by
  rw [γ₀, squareGL_inl_mul_j]
  simp only [Units.val_smul, Units.val_mul, GeneralLinearGroup.coe_inverseTranspose]
  decide

/-- `h_{γ₁} = diag(1, 6, 2)`. -/
theorem squareGL_γ₁ :
    (squareGL γ₁ : Matrix (Fin 3) (Fin 3) (ZMod 11)) = diagonal ![1, 6, 2] := by
  rw [γ₁, squareGL_inl_mul_j]
  simp only [Units.val_smul, Units.val_mul, GeneralLinearGroup.coe_inverseTranspose]
  decide

/-- An element of `𝒢_n(𝔽₁₁)` whose square has components of order dividing `10` has order prime to
`11`. -/
private theorem coprime_orderOf {n : Type*} [Fintype n] [DecidableEq n]
    {γ : CHTGroup n (ZMod 11)} (h : (squareGL γ : Matrix n n (ZMod 11)) ^ 10 = 1) :
    (orderOf γ).Coprime 11 := by
  have hγ : γ ^ 20 = 1 := by
    have h1 : squareGL γ ^ 10 = 1 := Units.val_pow_eq_one.1 h
    have h2 : (multiplier γ ^ 2) ^ 10 = 1 := ZMod.units_pow_card_sub_one_eq_one 11 _
    calc γ ^ 20 = (γ ^ 2) ^ 10 := by rw [← pow_mul]
      _ = inl ((squareGL γ, multiplier γ ^ 2) ^ 10) := by rw [sq_eq_inl, map_pow]
      _ = 1 := by simp only [Prod.pow_mk, h1, h2, Prod.mk_one_one, map_one]
  exact .coprime_dvd_left (orderOf_dvd_of_pow_eq_one hγ) (by norm_num)

/-- **A Rankin–Selberg witness in ranks `(2, 3)` over `𝔽₁₁`.** -/
theorem isRankinSelbergWitness : IsRankinSelbergWitness 11 γ₀ γ₁ two where
  isUnit_sq_sub_one := isUnit_iff_ne_zero.2 (by decide)
  right_ne_one_left := by simp [γ₀]
  right_ne_one_right := by simp [γ₁]
  coprime_orderOf_left := coprime_orderOf (by rw [squareGL_γ₀, diagonal_pow]; decide)
  coprime_orderOf_right := coprime_orderOf (by rw [squareGL_γ₁, diagonal_pow]; decide)
  isRoot_left := by simp [squareGL_γ₀, charpoly_diagonal, IsRoot.def]
  isUnit_derivative_left := by
    simpa [squareGL_γ₀, charpoly_diagonal, Fin.prod_univ_succ, derivative_mul] using
      (by decide : (1 : ZMod 11) - 4 ≠ 0)
  isRoot_right := by simp [squareGL_γ₁, charpoly_diagonal, IsRoot.def, Fin.prod_univ_succ]
  isUnit_derivative_right := by
    simpa [squareGL_γ₁, charpoly_diagonal, Fin.prod_univ_succ, derivative_mul] using
      (by decide : ((1 : ZMod 11) - 6) * (1 - 2) ≠ 0)
  isRoot_kronecker := by
    simp [squareGL_γ₀, squareGL_γ₁, diagonal_kronecker_diagonal, charpoly_diagonal, IsRoot.def,
      Fintype.prod_prod_type, Fin.prod_univ_succ]
  isUnit_derivative_kronecker := by
    simpa [squareGL_γ₀, squareGL_γ₁, diagonal_kronecker_diagonal, charpoly_diagonal,
      Fintype.prod_prod_type, Fin.prod_univ_succ, derivative_mul] using
      (by decide : ((1 : ZMod 11) - 6) * (1 - 2) * ((1 - 4) * ((1 - 4 * 6) * (1 - 4 * 2))) ≠ 0)
  isUnit_eval_neg_one := by
    simpa [squareGL_γ₀, charpoly_diagonal, Fin.prod_univ_succ] using
      (by decide : ((-1 : ZMod 11) - 1) * (-1 - 4) ≠ 0)
  isUnit_eval_neg_unit := by
    simpa [squareGL_γ₁, charpoly_diagonal, Fin.prod_univ_succ, two] using
      (by decide : ((-2 : ZMod 11) - 1) * ((-2 - 6) * (-2 - 2)) ≠ 0)

variable {n₀ n₁ : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype n₁] [DecidableEq n₁] {ℓ : ℕ}

/-- There is no Rankin–Selberg witness over `𝔽₂`, where the only unit is `1`. -/
theorem not_isRankinSelbergWitness_zmod_two (γ₀ : CHTGroup n₀ (ZMod 2))
    (γ₁ : CHTGroup n₁ (ZMod 2)) (ξ : (ZMod 2)ˣ) : ¬ IsRankinSelbergWitness ℓ γ₀ γ₁ ξ :=
  fun h ↦ h.unit_ne_one (Subsingleton.elim _ _)

/-- There is no Rankin–Selberg witness over `𝔽₃`, where every unit is `1` or `-1`. -/
theorem not_isRankinSelbergWitness_zmod_three (γ₀ : CHTGroup n₀ (ZMod 3))
    (γ₁ : CHTGroup n₁ (ZMod 3)) (ξ : (ZMod 3)ˣ) : ¬ IsRankinSelbergWitness ℓ γ₀ γ₁ ξ := by
  intro h
  have hξ : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
  exact (hξ ξ).elim h.unit_ne_one h.unit_ne_neg_one

/-- For `γ = (1, -1) j` the component `h_γ` is `-1`, although the matrix component of `γ` squares
to `1`. -/
theorem squareGL_inl_one_neg_one_mul_j {R : Type*} [CommRing R] :
    squareGL (inl (1, -1) * j n₀ R) = (-1 : GL n₀ R) := by
  rw [squareGL_inl_mul_j]
  ext
  simp

end RankinSelbergWitnessExample

end TauCeti

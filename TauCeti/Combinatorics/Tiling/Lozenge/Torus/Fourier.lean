/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Kasteleyn
public import TauCeti.Analysis.Complex.RootsOfUnity.TwistedRoot
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Algebra.Ring.TwistedPow

/-!
# Fourier diagonalisation of the twisted Kasteleyn matrices

For type weights `(w₁, w₂, w₃)` (the Lean `w 0`, `w 1`, `w 2`) the twisted Kasteleyn matrix
`K_{ab}` of the `n₁ × n₂` torus commutes with the twisted translations, and the twisted characters
`χ_{z₁,z₂}(v) = z₁^{v₁} z₂^{v₂}` with `z₁^{n₁} = (−1)^a`, `z₂^{n₂} = (−1)^b` are its eigenvectors,
with eigenvalue `w₃ + w₂ z₁ + w₁ z₂⁻¹`: the row of `W(v)` picks up `w₃ χ(v)`, `±w₁ χ(v − e₂)` and
`±w₂ χ(v + e₁)`, and the signs at the seams are exactly what the twists `z₁^{n₁} = (−1)^a`,
`z₂^{n₂} = (−1)^b` require.

The `n` complex numbers `z` with `z^n = (−1)^c` are the twisted roots
`twistedRoot n c j = e^{πic/n} ζ^j`, `j ∈ [0, n)`, for the primitive root `ζ = e^{2πi/n}`
(`TauCeti.range_twistedRoot`). The matrix whose columns are the
`n₁ n₂` characters is the Kronecker product of two transposed Vandermonde matrices on distinct
nodes, hence invertible, so `det K_{ab}` is the product of the eigenvalues.

## Main definitions

* `TauCeti.twistedTorusCharacter z₁ z₂`: the twisted character `v ↦ z₁^{v₁} z₂^{v₂}` on
  `Fin n₁ × Fin n₂`.

## Main statements

* `TauCeti.twistedKasteleyn_mulVec_twistedTorusCharacter`: for `z₁^{n₁} = (−1)^a` and
  `z₂^{n₂} = (−1)^b`, `K_{ab} χ_{z₁,z₂} = (w₃ + w₂ z₁ + w₁ z₂⁻¹) χ_{z₁,z₂}`.
* `TauCeti.det_twistedKasteleyn_typeWeight`:
  `det K_{ab} = ∏_{j₁, j₂} (w₃ + w₂ z₁(j₁) + w₁ z₂(j₂)⁻¹)` over the twisted roots.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021),
  Claims 4.1 and 4.2.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Section 4.3.
-/

public section

open Complex Real Kronecker

namespace TauCeti

variable {n₁ n₂ : ℕ}

/-- The twisted character `v ↦ z₁^{v₁} z₂^{v₂}` on the fundamental domain `Fin n₁ × Fin n₂`. -/
def twistedTorusCharacter (z₁ z₂ : ℂ) (u : Fin n₁ × Fin n₂) : ℂ :=
  z₁ ^ (u.1 : ℕ) * z₂ ^ (u.2 : ℕ)

theorem twistedTorusCharacter_def (z₁ z₂ : ℂ) (u : Fin n₁ × Fin n₂) :
    twistedTorusCharacter z₁ z₂ u = z₁ ^ (u.1 : ℕ) * z₂ ^ (u.2 : ℕ) :=
  (rfl)

variable [NeZero n₁] [NeZero n₂]

/-- **The twisted characters are eigenvectors of `K_{ab}`.** For type weights `w₁, w₂, w₃` (the
Lean `w 0`, `w 1`, `w 2`) and `z₁^{n₁} = (−1)^a`, `z₂^{n₂} = (−1)^b`,
`K_{ab} χ_{z₁,z₂} = (w₃ + w₂ z₁ + w₁ z₂⁻¹) χ_{z₁,z₂}`. -/
theorem twistedKasteleyn_mulVec_twistedTorusCharacter (w : Fin 3 → ℝ) {a b : Fin 2} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ^ n₁ = (-1) ^ (a : ℕ)) (hz₂ : z₂ ^ n₂ = (-1) ^ (b : ℕ)) :
    ((twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).map ((↑) : ℝ → ℂ)).mulVec
        (twistedTorusCharacter z₁ z₂) =
      ((w 2 : ℂ) + w 1 * z₁ + w 0 * z₂⁻¹) • twistedTorusCharacter z₁ z₂ := by
  funext u
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, twistedKasteleyn_apply, ofReal_add,
    ofReal_mul, apply_ite ((↑) : ℝ → ℂ), ofReal_zero, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply,
    smul_eq_mul, twistedTorusCharacter_def, ofReal_one, ofReal_pow, ofReal_neg]
  have h₁ := pow_val_add_one_mul_twist hz₁ u.1
  have h₂ := pow_val_sub_one_mul_twist hz₂ u.2
  split_ifs at h₁ h₂ ⊢ <;>
    linear_combination (w 0 : ℂ) * z₁ ^ (u.1 : ℕ) * h₂ + (w 1 : ℂ) * z₂ ^ (u.2 : ℕ) * h₁

omit [NeZero n₁] [NeZero n₂] in
/-- The matrix whose columns are the twisted characters `χ_{z₁(j₁), z₂(j₂)}`. -/
private theorem kronecker_vandermonde_apply (a b : Fin 2) (u j : Fin n₁ × Fin n₂) :
    ((Matrix.vandermonde (twistedRoot n₁ a)).transpose ⊗ₖ
        (Matrix.vandermonde (twistedRoot n₂ b)).transpose) u j =
      twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2) u := by
  simp [Matrix.vandermonde_apply, twistedTorusCharacter_def]

/-- **`det K_{ab}` is the product of the eigenvalues** `w₃ + w₂ z₁ + w₁ z₂⁻¹` over the twisted
roots `z₁^{n₁} = (−1)^a`, `z₂^{n₂} = (−1)^b`, for type weights `w₁, w₂, w₃` (the Lean `w 0`,
`w 1`, `w 2`). -/
theorem det_twistedKasteleyn_typeWeight (w : Fin 3 → ℝ) (a b : Fin 2) :
    ((twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).det : ℂ) =
      ∏ j : Fin n₁ × Fin n₂,
        ((w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹) := by
  set K := (twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).map ((↑) : ℝ → ℂ)
  set P := (Matrix.vandermonde (twistedRoot n₁ a)).transpose ⊗ₖ
    (Matrix.vandermonde (twistedRoot n₂ b)).transpose
  set ev : Fin n₁ × Fin n₂ → ℂ := fun j =>
    (w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹
  have hKP : K * P = P * Matrix.diagonal ev := by
    ext u j
    have := congrFun (twistedKasteleyn_mulVec_twistedTorusCharacter w (twistedRoot_pow a j.1)
      (twistedRoot_pow b j.2)) u
    simp only [Matrix.mulVec, dotProduct, ← kronecker_vandermonde_apply, Pi.smul_apply,
      smul_eq_mul] at this
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    exact this.trans (mul_comm _ _)
  have hP : P.det ≠ 0 := by
    rw [Matrix.det_kronecker, Matrix.det_transpose, Matrix.det_transpose]
    exact mul_ne_zero
      (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.2 (twistedRoot_injective a)))
      (pow_ne_zero _ (Matrix.det_vandermonde_ne_zero_iff.2 (twistedRoot_injective b)))
  have hdet := congrArg Matrix.det hKP
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at hdet
  have hK : K.det = ∏ j, ev j := mul_left_cancel₀ hP hdet
  have hcoe : ⇑ofRealHom = ((↑) : ℝ → ℂ) := funext ofRealHom_eq_coe
  rw [← hK, ← ofRealHom_eq_coe, RingHom.map_det, RingHom.mapMatrix_apply, hcoe]
end TauCeti

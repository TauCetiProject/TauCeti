/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Kasteleyn
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fourier diagonalisation of the twisted Kasteleyn matrices

For type weights `(w₁, w₂, w₃)` (the Lean `w 0`, `w 1`, `w 2`) the twisted Kasteleyn matrix
`K_{ab}` of the `n₁ × n₂` torus commutes with the twisted translations, and the twisted characters
`χ_{z₁,z₂}(v) = z₁^{v₁} z₂^{v₂}` with `z₁^{n₁} = (−1)^a`, `z₂^{n₂} = (−1)^b` are its eigenvectors,
with eigenvalue `w₃ + w₂ z₁ + w₁ z₂⁻¹`: the row of `W(v)` picks up `w₃ χ(v)`, `±w₁ χ(v − e₂)` and
`±w₂ χ(v + e₁)`, and the signs at the seams are exactly what the twists `z₁^{n₁} = (−1)^a`,
`z₂^{n₂} = (−1)^b` require.

The `n` complex numbers `z` with `z^n = (−1)^c` are `twistedRoot n c j = e^{πic/n} ζ^j`,
`j ∈ [0, n)`, for the primitive root `ζ = e^{2πi/n}`. The matrix whose columns are the
`n₁ n₂` characters is the Kronecker product of two transposed Vandermonde matrices on distinct
nodes, hence invertible, so `det K_{ab}` is the product of the eigenvalues.

## Main definitions

* `TauCeti.torusCharacter z₁ z₂`: the twisted character `v ↦ z₁^{v₁} z₂^{v₂}` on
  `Fin n₁ × Fin n₂`.
* `TauCeti.twistedRoot n c j`: the `j`-th solution `e^{πi(c + 2j)/n}` of `z^n = (−1)^c`.

## Main statements

* `TauCeti.twistedKasteleyn_mulVec_torusCharacter`: for `z₁^{n₁} = (−1)^a` and
  `z₂^{n₂} = (−1)^b`, `K_{ab} χ_{z₁,z₂} = (w₃ + w₂ z₁ + w₁ z₂⁻¹) χ_{z₁,z₂}`.
* `TauCeti.twistedRoot_pow`, `TauCeti.twistedRoot_injective`: the `twistedRoot n c j` are `n`
  distinct solutions of `z^n = (−1)^c`.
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
def torusCharacter (z₁ z₂ : ℂ) (u : Fin n₁ × Fin n₂) : ℂ :=
  z₁ ^ (u.1 : ℕ) * z₂ ^ (u.2 : ℕ)

theorem torusCharacter_def (z₁ z₂ : ℂ) (u : Fin n₁ × Fin n₂) :
    torusCharacter z₁ z₂ u = z₁ ^ (u.1 : ℕ) * z₂ ^ (u.2 : ℕ) :=
  (rfl)

/-- Raising `z` to the index `i + 1` of `Fin n`, multiplied by the twist sign, multiplies
`z^i` by `z` when `z^n = (−1)^c`. -/
private theorem pow_val_add_one_mul_twist {n : ℕ} [NeZero n] {c : Fin 2} {z : ℂ}
    (hz : z ^ n = (-1) ^ (c : ℕ)) (i : Fin n) :
    (if (i : ℕ) + 1 = n then (-1) ^ (c : ℕ) else 1) * z ^ ((i + 1 : Fin n) : ℕ) =
      z * z ^ (i : ℕ) := by
  have hv := Fin.val_add i 1
  rw [Fin.val_one', Nat.add_mod_mod] at hv
  split_ifs with h
  · rw [hv, h, Nat.mod_self, pow_zero, mul_one, ← pow_succ', ← hz]
    exact congrArg (z ^ ·) h.symm
  · rw [hv, Nat.mod_eq_of_lt (lt_of_le_of_ne i.isLt h), one_mul, pow_succ']

/-- Lowering the index `i` of `Fin n` by one, multiplied by the twist sign at `i = 0`, multiplies
`z^i` by `z⁻¹` when `z^n = (−1)^c`. -/
private theorem pow_val_sub_one_mul_twist {n : ℕ} [NeZero n] {c : Fin 2} {z : ℂ}
    (hz : z ^ n = (-1) ^ (c : ℕ)) (i : Fin n) :
    (if (i : ℕ) = 0 then (-1) ^ (c : ℕ) else 1) * z ^ ((i - 1 : Fin n) : ℕ) =
      z⁻¹ * z ^ (i : ℕ) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hz
    exact (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hz.symm
  have hiff : ((i - 1 : Fin n) : ℕ) + 1 = n ↔ (i : ℕ) = 0 := by
    have hv := Fin.val_add (i - 1) 1
    rw [sub_add_cancel, Fin.val_one', Nat.add_mod_mod] at hv
    have hlt := (i - 1).isLt
    constructor
    · intro h
      rw [hv, h, Nat.mod_self]
    · intro h
      rw [h] at hv
      rcases (Nat.succ_le_of_lt hlt).lt_or_eq with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at hv
        omega
      · exact h'
  have key := pow_val_add_one_mul_twist (c := c) hz (i - 1)
  rw [sub_add_cancel] at key
  have hs : ∀ s : ℂ, s * s = 1 → s * z ^ (i : ℕ) = z * z ^ ((i - 1 : Fin n) : ℕ) →
      s * z ^ ((i - 1 : Fin n) : ℕ) = z⁻¹ * z ^ (i : ℕ) := fun s hs h => by
    have e : z ^ (i : ℕ) = s * (z * z ^ ((i - 1 : Fin n) : ℕ)) := by
      rw [← h, ← mul_assoc, hs, one_mul]
    rw [e, ← mul_assoc, ← mul_assoc, mul_comm z⁻¹ s, mul_assoc s, inv_mul_cancel₀ hz0, mul_one]
  have hsq : ∀ P : Prop, ∀ [Decidable P],
      (if P then ((-1 : ℂ) ^ (c : ℕ)) else 1) * (if P then (-1) ^ (c : ℕ) else 1) = 1 := by
    intro P _
    split_ifs <;> simp [← pow_add, ← two_mul, pow_mul]
  refine hs _ (hsq _) ?_
  by_cases h : (i : ℕ) = 0
  · have h' := hiff.2 h
    simp only [h, h', ite_true] at key ⊢
    exact key
  · have h' : ¬ ((i - 1 : Fin n) : ℕ) + 1 = n := mt hiff.1 h
    simp only [h, h', ite_false] at key ⊢
    exact key

variable [NeZero n₁] [NeZero n₂]

/-- **The twisted characters are eigenvectors of `K_{ab}`.** For type weights `w₁, w₂, w₃` (the
Lean `w 0`, `w 1`, `w 2`) and `z₁^{n₁} = (−1)^a`, `z₂^{n₂} = (−1)^b`,
`K_{ab} χ_{z₁,z₂} = (w₃ + w₂ z₁ + w₁ z₂⁻¹) χ_{z₁,z₂}`. -/
theorem twistedKasteleyn_mulVec_torusCharacter (w : Fin 3 → ℝ) {a b : Fin 2} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ^ n₁ = (-1) ^ (a : ℕ)) (hz₂ : z₂ ^ n₂ = (-1) ^ (b : ℕ)) :
    ((twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).map ((↑) : ℝ → ℂ)).mulVec
        (torusCharacter z₁ z₂) =
      ((w 2 : ℂ) + w 1 * z₁ + w 0 * z₂⁻¹) • torusCharacter z₁ z₂ := by
  funext u
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, twistedKasteleyn_apply, ofReal_add,
    ofReal_mul, apply_ite ((↑) : ℝ → ℂ), ofReal_zero, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply,
    smul_eq_mul, torusCharacter_def, ofReal_one, ofReal_pow, ofReal_neg]
  have h₁ := pow_val_add_one_mul_twist (c := a) hz₁ u.1
  have h₂ := pow_val_sub_one_mul_twist (c := b) hz₂ u.2
  split_ifs at h₁ h₂ ⊢ <;>
    linear_combination (w 0 : ℂ) * z₁ ^ (u.1 : ℕ) * h₂ + (w 1 : ℂ) * z₂ ^ (u.2 : ℕ) * h₁

/-- The `j`-th solution `e^{πic/n} ζ^j`, `ζ = e^{2πi/n}`, of `z^n = (−1)^c`. -/
noncomputable def twistedRoot (n : ℕ) (c : Fin 2) (j : Fin n) : ℂ :=
  exp (π * I * (c : ℕ) / n) * exp (2 * π * I / n) ^ (j : ℕ)

theorem twistedRoot_def (n : ℕ) (c : Fin 2) (j : Fin n) :
    twistedRoot n c j = exp (π * I * (c : ℕ) / n) * exp (2 * π * I / n) ^ (j : ℕ) :=
  (rfl)

/-- **`twistedRoot n c j` solves `z^n = (−1)^c`.** -/
theorem twistedRoot_pow {n : ℕ} [NeZero n] (c : Fin 2) (j : Fin n) :
    twistedRoot n c j ^ n = (-1) ^ (c : ℕ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [twistedRoot_def, mul_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul,
    ((isPrimitiveRoot_exp n (NeZero.ne n)).pow_eq_one), one_pow, mul_one, ← Complex.exp_natCast_mul,
    mul_div_cancel₀ _ hn, mul_comm, Complex.exp_natCast_mul, exp_pi_mul_I]

/-- **The `n` twisted roots are distinct.** -/
theorem twistedRoot_injective {n : ℕ} [NeZero n] (c : Fin 2) :
    Function.Injective (twistedRoot n c) := by
  intro i j h
  rw [twistedRoot_def, twistedRoot_def] at h
  exact Fin.ext ((isPrimitiveRoot_exp n (NeZero.ne n)).pow_inj i.isLt j.isLt
    (mul_left_cancel₀ (exp_ne_zero _) h))

omit [NeZero n₁] [NeZero n₂] in
/-- The matrix whose columns are the twisted characters `χ_{z₁(j₁), z₂(j₂)}`. -/
private theorem kronecker_vandermonde_apply (a b : Fin 2) (u j : Fin n₁ × Fin n₂) :
    ((Matrix.vandermonde (twistedRoot n₁ a)).transpose ⊗ₖ
        (Matrix.vandermonde (twistedRoot n₂ b)).transpose) u j =
      torusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2) u :=
  (rfl)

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
    have := congrFun (twistedKasteleyn_mulVec_torusCharacter w (twistedRoot_pow a j.1)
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
  rw [← hK]
  exact (ofRealHom).map_det _
end TauCeti

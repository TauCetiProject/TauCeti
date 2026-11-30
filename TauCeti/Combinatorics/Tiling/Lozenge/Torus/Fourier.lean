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
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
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
* `TauCeti.sum_twistedRoot_pow_mul_inv_pow`: the twisted characters are orthogonal,
  `∑_j z(j)^u z(j)^{−v} = n [u = v]` for `u, v ∈ [0, n)`.
* `TauCeti.inv_twistedKasteleyn_typeWeight_apply`: when no eigenvalue vanishes,
  `K_{ab}⁻¹(B(v'), W(v)) = (n₁ n₂)⁻¹ ∑_{z₁, z₂} χ(v') χ(v)⁻¹ / (w₃ + w₂ z₁ + w₁ z₂⁻¹)`, where
  `χ(v') χ(v)⁻¹ = z₁^{v'₁ − v₁} z₂^{v'₂ − v₂}`.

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

omit [NeZero n₁] [NeZero n₂] in
/-- **The twisted characters are orthogonal.** For `u, v ∈ [0, n)`, the sum over the twisted roots
`z^n = (−1)^c` of `z^u z^{−v}` is `n` if `u = v` and `0` otherwise: the twist factors out, and
`∑_{j < n} x^j = 0` for the `n`-th root of unity `x = ζ^u ζ^{−v} ≠ 1`. -/
theorem sum_twistedRoot_pow_mul_inv_pow {n : ℕ} (c : Fin 2) (u v : Fin n) :
    ∑ j : Fin n, twistedRoot n c j ^ (u : ℕ) * (twistedRoot n c j ^ (v : ℕ))⁻¹ =
      if u = v then (n : ℂ) else 0 := by
  have hn : n ≠ 0 := u.pos.ne'
  set θ := exp (π * I * (c : ℕ) / n)
  set ζ := exp (2 * π * I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn
  set x := ζ ^ (u : ℕ) * (ζ ^ (v : ℕ))⁻¹
  have hterm : ∀ j : Fin n, twistedRoot n c j ^ (u : ℕ) * (twistedRoot n c j ^ (v : ℕ))⁻¹ =
      θ ^ (u : ℕ) * (θ ^ (v : ℕ))⁻¹ * x ^ (j : ℕ) := fun j => by
    simp only [twistedRoot_def, x, mul_pow, mul_inv, inv_pow, ← pow_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => x ^ j) n]
  by_cases huv : u = v
  · subst huv
    simp [x, hζ.ne_zero hn, θ]
  · have hx1 : x ≠ 1 := fun h => huv <| Fin.ext <| hζ.pow_inj u.isLt v.isLt <|
      (mul_inv_eq_one₀ (pow_ne_zero _ (hζ.ne_zero hn))).1 h
    have hxn : x ^ n = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (u : ℕ), mul_comm (v : ℕ), pow_mul,
        pow_mul, hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    rw [geom_sum_eq hx1, hxn, sub_self, zero_div, mul_zero]
    simp [huv]

/-- **The inverse of `K_{ab}` in the Fourier basis.** For type weights `w₁, w₂, w₃` (the Lean
`w 0`, `w 1`, `w 2`) such that no eigenvalue `w₃ + w₂ z₁ + w₁ z₂⁻¹` vanishes on the twisted roots
`z₁^{n₁} = (−1)^a`, `z₂^{n₂} = (−1)^b`,
`K_{ab}⁻¹(B(v'), W(v)) = (n₁ n₂)⁻¹ ∑_{z₁, z₂} χ_{z₁,z₂}(v') χ_{z₁,z₂}(v)⁻¹ /
(w₃ + w₂ z₁ + w₁ z₂⁻¹)`, with `χ_{z₁,z₂}(v') χ_{z₁,z₂}(v)⁻¹ = z₁^{v'₁ − v₁} z₂^{v'₂ − v₂}`. -/
theorem inv_twistedKasteleyn_typeWeight_apply (w : Fin 3 → ℝ) (a b : Fin 2)
    (hev : ∀ j : Fin n₁ × Fin n₂,
      (w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹ ≠ 0)
    (v' v : Fin n₁ × Fin n₂) :
    ((twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).map ((↑) : ℝ → ℂ))⁻¹ v' v =
      ((n₁ : ℂ) * n₂)⁻¹ * ∑ j : Fin n₁ × Fin n₂,
        twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2) v' *
          (twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2) v)⁻¹ /
          ((w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹) := by
  set K := (twistedKasteleyn n₁ n₂ (fun e => w e.k) a b).map ((↑) : ℝ → ℂ)
  set χ : Fin n₁ × Fin n₂ → Fin n₁ × Fin n₂ → ℂ := fun j =>
    twistedTorusCharacter (twistedRoot n₁ a j.1) (twistedRoot n₂ b j.2)
  set ev : Fin n₁ × Fin n₂ → ℂ := fun j =>
    (w 2 : ℂ) + w 1 * twistedRoot n₁ a j.1 + w 0 * (twistedRoot n₂ b j.2)⁻¹
  have hn : ((n₁ : ℂ) * n₂) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n₁)) (Nat.cast_ne_zero.2 (NeZero.ne n₂))
  -- The characters are orthogonal.
  have horth : ∀ u v : Fin n₁ × Fin n₂, ∑ j, χ j u * (χ j v)⁻¹ =
      if u = v then (n₁ : ℂ) * n₂ else 0 := fun u v => by
    simp only [χ, twistedTorusCharacter_def, mul_inv, Fintype.sum_prod_type]
    simp_rw [show ∀ x₁ x₂ y₁ y₂ : ℂ, x₁ * x₂ * (y₁⁻¹ * y₂⁻¹) = x₁ * y₁⁻¹ * (x₂ * y₂⁻¹) from
      fun _ _ _ _ => by ring, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_twistedRoot_pow_mul_inv_pow, Prod.ext_iff]
    by_cases h₁ : u.1 = v.1 <;> by_cases h₂ : u.2 = v.2 <;> simp [h₁, h₂]
  refine congrFun (congrFun (Matrix.inv_eq_right_inv (B := Matrix.of fun v' v =>
    ((n₁ : ℂ) * n₂)⁻¹ * ∑ j, χ j v' * (χ j v)⁻¹ / ev j) ?_) v') v
  ext u v
  have hK : ∀ j, ∑ v', K u v' * χ j v' = ev j * χ j u := fun j => by
    have := congrFun (twistedKasteleyn_mulVec_twistedTorusCharacter w (twistedRoot_pow a j.1)
      (twistedRoot_pow b j.2)) u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    exact this
  calc (K * Matrix.of fun v' v => ((n₁ : ℂ) * n₂)⁻¹ * ∑ j, χ j v' * (χ j v)⁻¹ / ev j) u v
      = ((n₁ : ℂ) * n₂)⁻¹ * ∑ j, (∑ v', K u v' * χ j v') * (χ j v)⁻¹ / ev j := by
        simp only [Matrix.mul_apply, Matrix.of_apply, div_eq_mul_inv, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v' _ => by ring
    _ = ((n₁ : ℂ) * n₂)⁻¹ * ∑ j, χ j u * (χ j v)⁻¹ := by
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        rw [hK j, mul_assoc, mul_div_cancel_left₀ _ (hev j)]
    _ = (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℂ) u v := by
        rw [horth, Matrix.one_apply]
        split_ifs
        · exact inv_mul_cancel₀ hn
        · exact mul_zero _

end TauCeti

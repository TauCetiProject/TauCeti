/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.PureNormalForm.Basic

/-!
# Iterates of pure rational-slope normal forms

For the rank-`r` system obtained from a rank-one equation on `z = u ^ r`, the `k`-th
Frobenius iterate sends `u ^ j` to a scalar multiple of `u ^ (j + k a)`. At a multiple
of the rank the matrix is therefore diagonal with a common power of `z`.

## References

* M. van der Put and M. Reversat, *Galois theory of q-difference equations* (2007), §1.
-/

public section

open Matrix MonoidHom
open scoped LaurentSeries

namespace TauCeti.meromorphicGerms

section Coefficients

variable {R : Type*} [Monoid R] (p c : Rˣ) (a : ℤ)

/-- Constant factor in the `k`-th Frobenius iterate on the ramified monomial `u ^ j`. -/
def pureNormalFormIterateCoeff (k : ℕ) (j : ℤ) : Rˣ :=
  c⁻¹ ^ k * p ^ ((k : ℤ) * j + a * k.choose 2)

theorem pureNormalFormIterateCoeff_def (k : ℕ) (j : ℤ) :
    pureNormalFormIterateCoeff p c a k j = c⁻¹ ^ k * p ^ ((k : ℤ) * j + a * k.choose 2) :=
  (rfl)

@[simp]
theorem pureNormalFormIterateCoeff_zero (j : ℤ) : pureNormalFormIterateCoeff p c a 0 j = 1 := by
  simp [pureNormalFormIterateCoeff]

/-- At step `k` the rescaling acts on the current exponent `j + k a`. -/
theorem pureNormalFormIterateCoeff_succ (k : ℕ) (j : ℤ) :
    pureNormalFormIterateCoeff p c a (k + 1) j =
      c⁻¹ * pureNormalFormIterateCoeff p c a k j * p ^ (j + k * a) := by
  have he : (↑(k + 1) : ℤ) * j + a * (k + 1).choose 2 =
      k * j + a * k.choose 2 + (j + k * a) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    ring
  simp only [pureNormalFormIterateCoeff_def, he, pow_succ', _root_.zpow_add, mul_assoc]

/-- The ratio of return coefficients depends only on the ratio of the two
parameters and the difference of the monomial degrees. -/
theorem pureNormalFormIterateCoeff_div_pureNormalFormIterateCoeff
    {S : Type*} [CommMonoid S] (q : Sˣ) (r : ℕ)
    (p : Sˣ) (hp : p ^ r = q) (a : ℤ) (c d : Sˣ) (i j : ℤ) :
    (pureNormalFormIterateCoeff p c a r j / pureNormalFormIterateCoeff p d a r i) =
      d ^ r * (c ^ r)⁻¹ * q ^ (j - i) := by
  rw [pureNormalFormIterateCoeff_def, pureNormalFormIterateCoeff_def, ← hp,
    ← zpow_natCast p r, ← _root_.zpow_mul, mul_sub, _root_.zpow_sub, _root_.zpow_add,
    _root_.zpow_add, inv_pow, inv_pow]
  simp [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]

end Coefficients

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
local notation "K" => meromorphicGerms 𝕜 0
variable (q : 𝕜ˣ) (r : ℕ+) (p : 𝕜ˣ) (hp : p ^ (r : ℕ) = q) (a : ℤ) (c : 𝕜ˣ)
local notation "u" => Ramified.parameter 𝕜 r
local notation "ι" => algebraMap K (Ramified 𝕜 r)

/-- The `k`-th Frobenius iterate sends `u ^ j` to
`pureNormalFormIterateCoeff p c a k j • u ^ (j + k * a)` for the ramified parameter `u`. -/
theorem ramifiedRankOne_iterate_parameter_zpow (k : ℕ) (j : ℤ) :
    (ramifiedRankOne r p a c).frobenius^[k] (u ^ j) =
      ι (algebraMap 𝕜 K (pureNormalFormIterateCoeff p c a k j : 𝕜)) * u ^ (j + k * a) := by
  induction k with
  | zero =>
    simp only [pureNormalFormIterateCoeff_zero, Units.val_one, map_one, one_mul,
      Nat.cast_zero, zero_mul, add_zero]
    exact Function.iterate_zero_apply _ _
  | succ k ih =>
    have he : j + (↑(k + 1) : ℤ) * a = a + (j + k * a) := by push_cast; ring
    refine (Function.iterate_succ_apply' _ _ _).trans ?_
    refine (ramifiedRankOne_frobenius r p a c _).trans ?_
    rw [ih, he,
      zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r) a]
    simp only [pureNormalFormIterateCoeff_succ, Units.val_mul, Units.val_zpow_eq_zpow_val,
      map_mul, Ramified.rescale_algebraMap, AlgEquiv.commutes, Ramified.rescale_parameter_zpow]
    ac_rfl

variable [CompleteSpace 𝕜]
local notation "M" => pureNormalForm q r p hp a c
local notation "b" => pureNormalFormBasis q r p hp a c
local notation "e" => pureNormalFormCarrierEquiv q r p hp a c

/-- The iterate on a basis monomial before reducing the exponent modulo the rank. -/
theorem pureNormalFormCarrierEquiv_iterate_frobenius_pureNormalFormBasis (k : ℕ) (j : Fin r) :
    e ((M).frobenius^[k] (b j)) =
      ι (algebraMap 𝕜 K (pureNormalFormIterateCoeff p c a k j : 𝕜)) * u ^ ((j : ℤ) + k * a) := by
  have hs : Function.Semiconj (β := Ramified 𝕜 r) (e) (M).frobenius
      ((ramifiedRankOne r p a c).frobenius : Ramified 𝕜 r → Ramified 𝕜 r) :=
    pureNormalFormCarrierEquiv_frobenius q r p hp a c
  rw [hs.iterate_right k (b j), pureNormalFormCarrierEquiv_pureNormalFormBasis]
  have h := ramifiedRankOne_iterate_parameter_zpow r p a c k j
  rw [zpow_natCast] at h
  exact h

/-- An iterate divisible by the rank maps each basis vector to a scalar multiple of itself. -/
theorem iterate_frobenius_pureNormalFormBasis_mul (k : ℕ) (j : Fin r) :
    (M).frobenius^[(r : ℕ) * k] (b j) =
      (coordinate (0 : 𝕜) ^ ((k : ℤ) * a) *
        algebraMap 𝕜 K (pureNormalFormIterateCoeff p c a ((r : ℕ) * k) j : 𝕜)) • b j := by
  have he : (↑((r : ℕ) * k) : ℤ) * a = (r : ℤ) * (k * a) := by push_cast; ring
  have hu : u ^ ((r : ℤ) * (k * a)) = ι (coordinate (0 : 𝕜) ^ ((k : ℤ) * a)) := by
    rw [_root_.zpow_mul, zpow_natCast, Ramified.parameter_pow, map_zpow₀]
  apply (e).injective
  rw [pureNormalFormCarrierEquiv_iterate_frobenius_pureNormalFormBasis, map_smul,
    pureNormalFormCarrierEquiv_pureNormalFormBasis,
    Algebra.smul_def, he, zpow_add₀ (Ramified.parameter_ne_zero 𝕜 r), hu, zpow_natCast]
  simp only [map_mul]
  ring

/-- The twisted norm of the inverse system matrix is a monomial times a diagonal matrix
at every multiple of the rank. -/
theorem twistedNorm_pureNormalForm (k : ℕ) :
    twistedNorm (rescale q).toRingEquiv.toRingHom.mapMatrix.toMonoidHom ((r : ℕ) * k)
      (((M).systemMatrix (b))⁻¹).val =
        coordinate (0 : 𝕜) ^ ((k : ℤ) * a) •
          (diagonal (fun j : Fin r ↦ (pureNormalFormIterateCoeff p c a ((r : ℕ) * k) j : 𝕜))).map
            (algebraMap 𝕜 K) := by
  rw [FrobeniusModuleCat.coe_systemMatrix_inv_eq_toMatrix,
    Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_smul]
  exact LinearMap.twistedNorm_toMatrix_eq_diagonal
    (Φ := (M).frobenius) (iterate_frobenius_pureNormalFormBasis_mul q r p hp a c k)

end TauCeti.meromorphicGerms

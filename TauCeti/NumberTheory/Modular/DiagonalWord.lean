/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Reflection
import Mathlib.Tactic.Ring

/-!
# Diagonal words in finite quotients of the modular group

The word `Tᵃ S Tᵇ S Tᵃ S⁻¹` reduces to `diag(a, b)` modulo `n` whenever
`ab ≡ 1 mod n`. In particular its reduction is independent of the choice of the inverse
representative `b`, and is fixed by conjugation by `diag(1, -1)`.
These comparisons allow the same diagonal element to be used with either convention
for the modular generators in congruence representations.

## References

* C. Dong, X. Lin and S.-H. Ng, *Congruence property in conformal field theory*,
  Algebra & Number Theory 9 (2015), 2121–2166, Theorem II(iv) and §4, Lemma 4.1.
-/

public section

open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

namespace TauCeti

/-- The modular word whose reduction is `diag(a, b)` when `ab ≡ 1`. -/
def modularDiagonalWord (a b : ℤ) : SL(2, ℤ) :=
  T ^ a * S * T ^ b * S * T ^ a * S⁻¹

/-- The defining word, with integer powers of the translation generator. -/
theorem modularDiagonalWord_def (a b : ℤ) :
    modularDiagonalWord a b = T ^ a * S * T ^ b * S * T ^ a * S⁻¹ := (rfl)

/-- The integral matrix of the diagonal word before reduction. -/
theorem coe_modularDiagonalWord (a b : ℤ) :
    (modularDiagonalWord a b : Matrix (Fin 2) (Fin 2) ℤ) =
      !![2 * a - a ^ 2 * b, a * b - 1; 1 - a * b, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [modularDiagonalWord_def, coe_mul, coe_T_zpow, S_inv] <;> ring

/-- Over any coefficient ring where the two integers are inverse, the word is diagonal. -/
theorem coe_map_modularDiagonalWord {R : Type*} [CommRing R] (a b : ℤ)
    (hab : (a : R) * (b : R) = 1) :
    (map (Int.castRingHom R) (modularDiagonalWord a b) : Matrix (Fin 2) (Fin 2) R) =
      !![(a : R), 0; 0, (b : R)] := by
  rw [map_apply_coe, coe_modularDiagonalWord]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_two, mul_assoc, hab]
  ring

/-- The reduction of the diagonal word is independent of the inverse representative. -/
theorem map_modularDiagonalWord_eq_of_mul_eq_one {R : Type*} [CommRing R] (a b c : ℤ)
    (hab : (a : R) * (b : R) = 1) (hac : (a : R) * (c : R) = 1) :
    map (Int.castRingHom R) (modularDiagonalWord a b) =
      map (Int.castRingHom R) (modularDiagonalWord a c) := by
  have hbc : (b : R) = (c : R) :=
    left_inv_eq_right_inv (by simpa only [mul_comm] using hab) hac
  apply Subtype.ext
  rw [coe_map_modularDiagonalWord a b hab, coe_map_modularDiagonalWord a c hac, hbc]

/-- Coordinate reflection fixes the reduced diagonal word, although it inverts both
modular generators. The coefficient ring need not be a field. -/
@[simp] theorem conjJ_map_modularDiagonalWord {R : Type*} [CommRing R] (a b : ℤ)
    (hab : (a : R) * (b : R) = 1) :
    conjJ (map (Int.castRingHom R) (modularDiagonalWord a b)) =
      map (Int.castRingHom R) (modularDiagonalWord a b) := by
  apply Subtype.ext
  rw [coe_conjJ, coe_map_modularDiagonalWord a b hab]
  have := coe_map_modularDiagonalWord a b hab
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

end TauCeti

namespace MonoidHom

open TauCeti CongruenceSubgroup

/-- In a representation with `Γ(n)` in its kernel, the diagonal word is independent
of which integer inverse modulo `n` is used. -/
theorem modularDiagonalWord_eq_of_Gamma_le_ker {G : Type*} [Monoid G]
    (ρ : SL(2, ℤ) →* G) {n : ℕ} (hρ : Gamma n ≤ ρ.ker) (a b c : ℤ)
    (hab : (a : ZMod n) * (b : ZMod n) = 1)
    (hac : (a : ZMod n) * (c : ZMod n) = 1) :
    ρ (modularDiagonalWord a b) = ρ (modularDiagonalWord a c) := by
  apply (MonoidHom.eq_iff ρ).mpr
  apply hρ
  exact (MonoidHom.eq_iff (map (Int.castRingHom (ZMod n)))).mp
    (map_modularDiagonalWord_eq_of_mul_eq_one a b c hab hac)

/-- Reflection of the modular generators leaves the diagonal word unchanged in every
representation annihilating `Γ(n)`. -/
theorem conjJ_modularDiagonalWord_eq_of_Gamma_le_ker {G : Type*} [Monoid G]
    (ρ : SL(2, ℤ) →* G) {n : ℕ} (hρ : Gamma n ≤ ρ.ker) (a b : ℤ)
    (hab : (a : ZMod n) * (b : ZMod n) = 1) :
    ρ (conjJ (modularDiagonalWord a b)) = ρ (modularDiagonalWord a b) := by
  apply (MonoidHom.eq_iff ρ).mpr
  apply hρ
  exact (MonoidHom.eq_iff (map (Int.castRingHom (ZMod n)))).mp
    (by simpa only [map_conjJ] using conjJ_map_modularDiagonalWord a b hab)

end MonoidHom

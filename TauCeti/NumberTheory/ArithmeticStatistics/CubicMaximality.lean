/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
import Mathlib.Data.ZMod.Basic

/-!
# Davenport–Heilbronn sets for local cubic maximality

Using the twisted action from `TauCeti.Algebra.Polynomial.Cubic.BinaryForm`, we define
`Cubic.davenportHeilbronnSet`, describe membership by coefficient divisibility, and prove
invariance under `GL₂(ℤ)`. For prime `p` this is the local sieve set `Uₚ` of Bhargava,
Shankar and Tsimerman, *On the Davenport–Heilbronn theorems and second order terms*, §3.
-/

public section

open scoped MatrixGroups Pointwise

namespace Cubic

/-- An integral binary cubic form lies in the Davenport–Heilbronn set at `p` if its
reduction modulo `p` is nonzero and no integral `GL₂`-translate has its first two
coefficients divisible by `p²` and `p`, respectively. -/
def davenportHeilbronnSet (p : ℕ) : Set (Cubic ℤ) :=
  {P | P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧
    ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b)}

/-- Membership in `davenportHeilbronnSet p` excludes simultaneous divisibility of the
four coefficients by `p`, and the two leading-coefficient divisibilities on every translate. -/
@[simp] theorem mem_davenportHeilbronnSet_iff {p : ℕ} {P : Cubic ℤ} :
    P ∈ davenportHeilbronnSet p ↔
      (¬ ((p : ℤ) ∣ P.a ∧ (p : ℤ) ∣ P.b ∧ (p : ℤ) ∣ P.c ∧ (p : ℤ) ∣ P.d)) ∧
      ∀ g : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (g • P).a ∧ (p : ℤ) ∣ (g • P).b) := by
  have hzero : P.map (Int.castRingHom (ZMod p)) = 0 ↔
      (p : ℤ) ∣ P.a ∧ (p : ℤ) ∣ P.b ∧ (p : ℤ) ∣ P.c ∧ (p : ℤ) ∣ P.d := by
    rw [Cubic.ext_iff]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd P.a p).and
      ((ZMod.intCast_zmod_eq_zero_iff_dvd P.b p).and
        ((ZMod.intCast_zmod_eq_zero_iff_dvd P.c p).and
          (ZMod.intCast_zmod_eq_zero_iff_dvd P.d p)))
  exact hzero.not.and Iff.rfl

/-- The Davenport–Heilbronn set at `p` is fixed under the pointwise action of every
integral `GL₂` matrix. -/
@[simp] theorem smul_davenportHeilbronnSet (p : ℕ) (g : GL (Fin 2) ℤ) :
    g • davenportHeilbronnSet p = davenportHeilbronnSet p := by
  ext P
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  let h := g⁻¹
  have hzero : Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod p)) h •
      (0 : Cubic (ZMod p)) = 0 := by simp
  have hred : (h • P).map (Int.castRingHom (ZMod p)) = 0 ↔
      P.map (Int.castRingHom (ZMod p)) = 0 := by
    conv_lhs => rw [← smul_map, ← hzero]
    exact smul_left_cancel_iff _
  have horbit :
      (∀ k : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (k • (h • P)).a ∧ (p : ℤ) ∣ (k • (h • P)).b)) ↔
      (∀ k : GL (Fin 2) ℤ, ¬ ((p : ℤ) ^ 2 ∣ (k • P).a ∧ (p : ℤ) ∣ (k • P).b)) := by
    simp only [← mul_smul]
    exact ((Group.mulRight_bijective h).surjective.forall
      (p := fun k ↦ ¬ ((p : ℤ) ^ 2 ∣ (k • P).a ∧ (p : ℤ) ∣ (k • P).b))).symm
  exact hred.not.and horbit

end Cubic

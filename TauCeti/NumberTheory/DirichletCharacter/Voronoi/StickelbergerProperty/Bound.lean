/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Voronoi.StickelbergerProperty.Defs
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.DirichletCharacter.BernoulliBounds
import TauCeti.NumberTheory.DirichletCharacter.Voronoi.Bernoulli
import TauCeti.NumberTheory.MulChar.Basic

/-!
# A bounded integer with the Stickelberger property

For `N ≥ 1` and `e ≥ 1`, this file produces an integer `0 < X ≤ 2 ^ (N + e + 3) ^ 6` with the
Stickelberger property `TauCeti.HasStickelbergerProperty N e X`. Such an `X` is the common integer
from which explicit annihilators of the odd cyclotomic Selmer components are built at every
prime, in place of a Bernoulli number.

The integer is an explicit product: the factors `(cᵉ - 1)(cᵉ⁺¹ - 1)` for `c = N + 1` and
`c = 2N + 1`, which are coprime, times `2 ((e+2)! / Pₑ₊₂) |det|`, where `det` is the Bernoulli
group determinant `TauCeti.bernoulliGroupDet N (e + 1)` and `Pₑ₊₂ = primorial (e + 2)`. For
`e ≥ 1` the determinant has degree `e + 1 ≥ 2`, so it is nonzero by
`TauCeti.bernoulliGroupDet_ne_zero`. It is divisible by twice the Bernoulli sum of every
character of the right parity, and the twisted Voronoi congruence
`DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum` turns this divisibility into the
floor-sum congruence of the property. The size bound comes from `TauCeti.abs_bernoulliGroupDet_le`.
The integer and its properties are private: later results use only the existence statement.

## Main results

* `TauCeti.exists_hasStickelbergerProperty`: for `e ≥ 1` there is an integer
  `X ≤ 2 ^ (N + e + 3) ^ 6` with the Stickelberger property for `(N, e)`, which includes `0 < X`.

## Provenance

Adapted from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0, which
descends from https://github.com/lsernau/grh-lean), file `src/Lib/Cyclotomic/Voronoi.lean`,
declaration `New.OddPart.exists_isStickelbergerBound`, and from
https://github.com/TauCetiProject/TauCeti/pull/47078 by sqrt-of-2. Here the congruence holds in
every commutative ring, and the Voronoi step is Tau Ceti's
`DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum`.
-/

public section

open Finset Nat

namespace TauCeti

universe u

/-- The product of `(cᵉ - 1)(cᵉ⁺¹ - 1)` over `c = N + 1` and `c = 2N + 1`, times
`2 ((e+2)! / Pₑ₊₂) |TauCeti.bernoulliGroupDet N (e + 1)|`, where `Pₑ₊₂ = primorial (e + 2)`. -/
private noncomputable def stickelbergerWitness (N : ℕ) [NeZero N] (e : ℕ) : ℕ :=
  ((N + 1) ^ e - 1) * ((N + 1) ^ (e + 1) - 1) *
    (((2 * N + 1) ^ e - 1) * ((2 * N + 1) ^ (e + 1) - 1)) *
      (2 * ((e + 2)! / primorial (e + 2)) * (bernoulliGroupDet N (e + 1)).natAbs)

/-- The exponent `5 e + 5 + (2 e + 4) N` of the size bound for `stickelbergerWitness N e` is at
most `(N + e + 3) ^ 5`, since it is at most `3 (N + e + 3) ^ 2`. -/
private theorem stickelbergerExponent_le (N e : ℕ) :
    4 * e + 2 + (e + 3) + (2 * e + 4) * N ≤ (N + e + 3) ^ 5 := by
  set y := N + e + 3 with hyv
  have h1 : (2 * e + 4) * N ≤ 2 * y * y := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 3 * y * y ≤ y * y * y := Nat.mul_le_mul_right y (Nat.mul_le_mul_right y (by omega))
  have h3 : y * y * y ≤ y ^ 5 := by
    calc y * y * y = y ^ 3 := by ring
      _ ≤ y ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

variable (N : ℕ) [NeZero N] {e : ℕ}

/-- For `e ≥ 1`, `stickelbergerWitness N e` is positive. -/
private theorem stickelbergerWitness_pos (he : e ≠ 0) : 0 < stickelbergerWitness N e := by
  have hf {c : ℕ} (hc : 1 < c) : 0 < (c ^ e - 1) * (c ^ (e + 1) - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_pow₀ hc he))
      (Nat.sub_pos_of_lt (one_lt_pow₀ hc (by omega)))
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have hd : 0 < (e + 2)! / primorial (e + 2) := Nat.div_pos
    (Nat.le_of_dvd (factorial_pos _) ((primorial_dvd_lcmUpto _).trans (lcmUpto_dvd_factorial _)))
    (primorial_pos _)
  rw [stickelbergerWitness]
  exact Nat.mul_pos (Nat.mul_pos (hf (by omega)) (hf (by omega)))
    (Nat.mul_pos (Nat.mul_pos two_pos hd)
      (Int.natAbs_pos.2 (bernoulliGroupDet_ne_zero N (by omega))))

/-- For `e ≥ 1`, `stickelbergerWitness N e` has the Stickelberger property for `(N, e)`. -/
private theorem hasStickelbergerProperty_stickelbergerWitness (he : e ≠ 0) :
    HasStickelbergerProperty.{u} N e (stickelbergerWitness N e) where
  pos := stickelbergerWitness_pos N he
  exists_modEq_one_coprime_dvd {l} hl := by
    unfold stickelbergerWitness
    -- `l` cannot divide both `N + 1` and `2 N + 1 = N + (N + 1)`.
    by_cases h : l ∣ N + 1
    · have hcop : (N + 1).Coprime (2 * N + 1) := by
        rw [two_mul, add_assoc, Nat.coprime_add_self_right]
        simp
      refine ⟨2 * N + 1, by simp [Nat.ModEq], (hcop.coprime_dvd_left h).symm, ?_⟩
      exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · exact ⟨N + 1, by simp [Nat.ModEq], (hl.coprime_iff_not_dvd.2 h).symm,
        (dvd_mul_right _ _).trans (dvd_mul_right _ _)⟩
  exists_dvd_sub_mul_floor_sum {c} hc O _ ψ hψ := by
    set d := (e + 2)! / primorial (e + 2)
    set S := ∑ u : (ZMod N)ˣ, ψ u * (primorialBernoulli N (e + 1) u : O)
    -- `2 d S` divides the witness, through the Bernoulli group determinant.
    have hS : 2 * S ∣ (bernoulliGroupDet N (e + 1) : O) := by
      let χ : (ZMod N)ˣ →* O := (ψ : ZMod N →* O).comp (Units.coeHom (ZMod N))
      simpa only [χ, MulChar.coe_comp_coeHom_apply] using
        χ.two_mul_sum_primorialBernoulli_dvd_bernoulliGroupDet (by simp [χ, hψ, pow_succ])
    have hAbs : 2 * S ∣ ((bernoulliGroupDet N (e + 1)).natAbs : O) :=
      hS.trans (by simpa using map_dvd (Int.castRingHom O) (Int.dvd_natAbs.2 dvd_rfl))
    obtain ⟨y, hy⟩ : 2 * d * S ∣ (stickelbergerWitness N e : O) := by
      have h : 2 * d * S ∣ 2 * d * ((bernoulliGroupDet N (e + 1)).natAbs : O) :=
        mul_dvd_mul_left (2 * d : O) (dvd_of_mul_left_dvd hAbs)
      rw [stickelbergerWitness]
      push_cast
      exact h.mul_left _
    have hcN : c.Coprime N := Nat.coprime_of_mul_modEq_one 1 (by simpa using hc)
    have hψc : ψ c = 1 := by
      rw [(ZMod.natCast_eq_natCast_iff c 1 N).2 hc, Nat.cast_one, map_one]
    refine ⟨y * ((e + 2)! * (e + 1) * c ^ e * N), fun m hm ↦ ?_⟩
    obtain ⟨z, hz⟩ := ψ.dvd_mul_sum_primorialBernoulli_sub_floor_sum
      (Nat.Coprime.mul_right hcN hm.symm) e
    rw [hψc] at hz
    refine ⟨2 * y * z, ?_⟩
    rw [hy]
    linear_combination 2 * y * hz

/-- `stickelbergerWitness N e ≤ 2 ^ (N + e + 3) ^ 6`. -/
private theorem stickelbergerWitness_le (e : ℕ) :
    stickelbergerWitness N e ≤ 2 ^ (N + e + 3) ^ 6 := by
  -- for `e = 0` the factor `(N + 1) ^ e - 1` vanishes
  rcases eq_or_ne e 0 with rfl | he
  · simp [stickelbergerWitness]
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  set y := N + e + 3
  have hy : 5 ≤ y := by omega
  have h2y : 2 * y ≤ 2 ^ y := by
    obtain ⟨z, hz⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    have := z.lt_two_pow_self
    rw [hz, pow_succ]
    omega
  set L := 2 ^ y
  have hyL : y ≤ L := by omega
  have h32 : 32 ≤ L := Nat.pow_le_pow_right two_pos hy
  have hfac {j : ℕ} (hj : j ≤ y) : j ! ≤ L ^ j :=
    j.factorial_le_pow.trans (Nat.pow_le_pow_left (hj.trans hyL) _)
  have hsub (c : ℕ) (hc : c ≤ 2 * y) (k : ℕ) : c ^ k - 1 ≤ L ^ k :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (hc.trans h2y) _)
  have hd : 2 * ((e + 2)! / primorial (e + 2)) ≤ L * L ^ (e + 2) :=
    Nat.mul_le_mul (by omega) ((Nat.div_le_self _ _).trans (hfac (by omega)))
  have hdet : (bernoulliGroupDet N (e + 1)).natAbs ≤ (L * L ^ (e + 2) * L ^ (e + 1)) ^ N := by
    have h := abs_bernoulliGroupDet_le (M := N) (k := e + 1) (by omega)
    rw [← Int.natCast_natAbs] at h
    refine (Nat.cast_le.1 (by exact_mod_cast h)).trans ((Nat.pow_le_pow_left ?_ _).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.totient_le N)))
    gcongr
    · omega
    · exact hfac (by omega)
  rw [stickelbergerWitness]
  calc ((N + 1) ^ e - 1) * ((N + 1) ^ (e + 1) - 1) *
        (((2 * N + 1) ^ e - 1) * ((2 * N + 1) ^ (e + 1) - 1)) *
          (2 * ((e + 2)! / primorial (e + 2)) * (bernoulliGroupDet N (e + 1)).natAbs)
      ≤ L ^ e * L ^ (e + 1) * (L ^ e * L ^ (e + 1)) *
          (L * L ^ (e + 2) * (L * L ^ (e + 2) * L ^ (e + 1)) ^ N) :=
        Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (hsub (N + 1) (by omega) _) (hsub (N + 1) (by omega) _))
          (Nat.mul_le_mul (hsub (2 * N + 1) (by omega) _) (hsub (2 * N + 1) (by omega) _)))
          (Nat.mul_le_mul hd hdet)
    _ = L ^ (4 * e + 2 + (e + 3) + (2 * e + 4) * N) := by
        simp only [← _root_.pow_succ', ← pow_add, ← pow_mul]
        congr 1
        ring
    _ ≤ L ^ y ^ 5 := Nat.pow_le_pow_right (by positivity) (stickelbergerExponent_le N e)
    _ = 2 ^ y ^ 6 := by rw [← pow_mul, ← _root_.pow_succ']

/-- **A bounded integer with the Stickelberger property.** For `N ≥ 1` and `e ≥ 1` there is an
integer `X ≤ 2 ^ (N + e + 3) ^ 6` with the Stickelberger property for `(N, e)`; the property
includes `0 < X`. -/
theorem exists_hasStickelbergerProperty (he : e ≠ 0) :
    ∃ X : ℕ, X ≤ 2 ^ (N + e + 3) ^ 6 ∧ HasStickelbergerProperty.{u} N e X :=
  ⟨stickelbergerWitness N e, stickelbergerWitness_le N e,
    hasStickelbergerProperty_stickelbergerWitness N he⟩

end TauCeti

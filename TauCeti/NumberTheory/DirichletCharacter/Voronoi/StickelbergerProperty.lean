/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.Voronoi.Bernoulli
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.DirichletCharacter.BernoulliBounds
import TauCeti.NumberTheory.MulChar.Basic

/-!
# A bounded integer with the Stickelberger property

For `N ≥ 1` and `e ≥ 1`, a natural number `X` has the *Stickelberger property* for `(N, e)` if

* for every prime `l`, some `c ≡ 1 mod N` prime to `l` has `(cᵉ - 1)(cᵉ⁺¹ - 1) ∣ X`, and
* for every `c ≡ 1 mod N` and every Dirichlet character `ψ` modulo `N` with values in a
  commutative ring `O` and `ψ(-1) = -(-1)ᵉ`, there is `w ∈ O` with
  `(cᵉ⁺¹ - 1) X ≡ 2 w ∑_{a < N m} ψ(a) aᵉ ⌊c a / (N m)⌋ mod m` for every `m` prime to `c`.

The explicit integer `TauCeti.stickelbergerWitness N e` is the product of the factors
`(cᵉ - 1)(cᵉ⁺¹ - 1)` for `c = N + 1` and `c = 2N + 1`, which are coprime, with
`2 ((e+2)! / Pₑ₊₂) |det|`, where `det` is the Bernoulli group determinant
`TauCeti.bernoulliGroupDet N (e + 1)` and `Pₑ₊₂ = primorial (e + 2)`. The determinant is nonzero,
and it is divisible by twice the Bernoulli sum of every character of the right parity; the twisted
Voronoi congruence `DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum` turns this
divisibility into the congruence of the second condition. The size bound
`X ≤ 2 ^ (N + e + 3) ^ 6` comes from `TauCeti.abs_bernoulliGroupDet_le`.

## Main definitions

* `TauCeti.HasStickelbergerProperty N e X`: the Stickelberger property of `X` for `(N, e)`.
* `TauCeti.stickelbergerWitness N e`: the explicit integer above.

## Main results

* `TauCeti.hasStickelbergerProperty_stickelbergerWitness`: it has the Stickelberger property.
* `TauCeti.stickelbergerWitness_pos`, `TauCeti.stickelbergerWitness_le`: for `e ≥ 1` it is
  positive, and it is at most `2 ^ (N + e + 3) ^ 6`.
* `TauCeti.exists_hasStickelbergerProperty`: for `e ≥ 1` there is an integer
  `0 < X ≤ 2 ^ (N + e + 3) ^ 6` with the Stickelberger property for `(N, e)`.

## Provenance

Adapted from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0, which
descends from https://github.com/lsernau/grh-lean), file `src/Lib/Cyclotomic/Voronoi.lean`,
declarations `New.OddPart.IsStickelbergerBound` and `New.OddPart.exists_isStickelbergerBound`,
and from https://github.com/TauCetiProject/TauCeti/pull/47078 by sqrt-of-2. Here the congruence
holds in every commutative ring, and the Voronoi step is Tau Ceti's
`DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum`.
-/

public section

open Finset Nat

namespace TauCeti

universe u

/-- **The Stickelberger property** of a natural number `X` for `(N, e)`: for every prime `l`, some
`c ≡ 1 mod N` prime to `l` has `(cᵉ - 1)(cᵉ⁺¹ - 1) ∣ X`; and for every `c ≡ 1 mod N` and every
Dirichlet character `ψ` modulo `N` with `ψ(-1) = -(-1)ᵉ`, some `w` has
`(cᵉ⁺¹ - 1) X ≡ 2 w ∑_{a < N m} ψ(a) aᵉ ⌊c a / (N m)⌋` modulo every `m` prime to `c`. -/
structure HasStickelbergerProperty (N e X : ℕ) : Prop where
  /-- For every prime `l`, some `c ≡ 1 mod N` prime to `l` has `(cᵉ - 1)(cᵉ⁺¹ - 1) ∣ X`. -/
  exists_modEq_one_coprime_dvd {l : ℕ} (hl : l.Prime) :
    ∃ c : ℕ, c ≡ 1 [MOD N] ∧ c.Coprime l ∧ (c ^ e - 1) * (c ^ (e + 1) - 1) ∣ X
  /-- For `c ≡ 1 mod N` and a character `ψ` modulo `N` with `ψ(-1) = -(-1)ᵉ`, one `w` has
  `(cᵉ⁺¹ - 1) X ≡ 2 w ∑_{a < N m} ψ(a) aᵉ ⌊c a / (N m)⌋` modulo every `m` prime to `c`. -/
  exists_dvd_sub_mul_floor_sum {c : ℕ} (hc : c ≡ 1 [MOD N]) {O : Type u} [CommRing O]
    (ψ : DirichletCharacter O N) (hψ : ψ (-1) = -(-1) ^ e) :
    ∃ w : O, ∀ m : ℕ, m.Coprime c →
      (m : O) ∣ ((c : O) ^ (e + 1) - 1) * X -
        2 * w * ∑ a ∈ range (N * m), ψ a * (a : O) ^ e * (c * a / (N * m) : ℕ)

/-- The product of `(cᵉ - 1)(cᵉ⁺¹ - 1)` over `c = N + 1` and `c = 2N + 1`, times
`2 ((e+2)! / Pₑ₊₂) |TauCeti.bernoulliGroupDet N (e + 1)|`, where `Pₑ₊₂ = primorial (e + 2)`. -/
noncomputable def stickelbergerWitness (N : ℕ) [NeZero N] (e : ℕ) : ℕ :=
  ((N + 1) ^ e - 1) * ((N + 1) ^ (e + 1) - 1) *
    (((2 * N + 1) ^ e - 1) * ((2 * N + 1) ^ (e + 1) - 1)) *
      (2 * ((e + 2)! / primorial (e + 2)) * (bernoulliGroupDet N (e + 1)).natAbs)

variable (N : ℕ) [NeZero N] {e : ℕ}

/-- `TauCeti.stickelbergerWitness N e` has the Stickelberger property for `(N, e)`. -/
theorem hasStickelbergerProperty_stickelbergerWitness (e : ℕ) :
    HasStickelbergerProperty.{u} N e (stickelbergerWitness N e) where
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
      simpa only [MulChar.coe_comp_coeHom_apply] using
        two_mul_sum_primorialBernoulli_dvd_bernoulliGroupDet
          ((ψ : ZMod N →* O).comp (Units.coeHom (ZMod N))) (by simp [hψ, pow_succ])
    obtain ⟨z, hz⟩ : 2 * S ∣ ((bernoulliGroupDet N (e + 1)).natAbs : O) :=
      hS.trans (by simpa using map_dvd (Int.castRingHom O) (Int.dvd_natAbs.2 dvd_rfl))
    obtain ⟨y, hy⟩ : 2 * d * S ∣ (stickelbergerWitness N e : O) := by
      have h : 2 * d * S ∣ 2 * d * ((bernoulliGroupDet N (e + 1)).natAbs : O) :=
        ⟨2 * z, by rw [hz]; ring⟩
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

/-- For `e ≥ 1`, `TauCeti.stickelbergerWitness N e` is positive. -/
theorem stickelbergerWitness_pos (he : e ≠ 0) : 0 < stickelbergerWitness N e := by
  have hf {c : ℕ} (hc : 1 < c) : 0 < (c ^ e - 1) * (c ^ (e + 1) - 1) :=
    Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_pow₀ hc he))
      (Nat.sub_pos_of_lt (one_lt_pow₀ hc (by omega)))
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have hd : 0 < (e + 2)! / primorial (e + 2) := Nat.div_pos
    (Nat.le_of_dvd (factorial_pos _) ((primorial_dvd_lcmUpto _).trans (lcmUpto_dvd_factorial _)))
    (primorial_pos _)
  exact Nat.mul_pos (Nat.mul_pos (hf (by omega)) (hf (by omega)))
    (Nat.mul_pos (Nat.mul_pos two_pos hd)
      (Int.natAbs_pos.2 (bernoulliGroupDet_ne_zero N (by omega))))

/-- `TauCeti.stickelbergerWitness N e ≤ 2 ^ (N + e + 3) ^ 6`. -/
theorem stickelbergerWitness_le (e : ℕ) : stickelbergerWitness N e ≤ 2 ^ (N + e + 3) ^ 6 := by
  -- for `e = 0` the factor `(N + 1) ^ e - 1` vanishes
  rcases eq_or_ne e 0 with rfl | he
  · simp [stickelbergerWitness]
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  set y := N + e + 3 with hyv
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
  -- the exponent `5 e + 5 + (2 e + 4) N` is at most `3 y²`, hence at most `y ^ 5`
  have hE : 4 * e + 2 + (e + 3) + (2 * e + 4) * N ≤ y ^ 5 := by
    have h1 : (2 * e + 4) * N ≤ 2 * y * y := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 5 * y ≤ y * y := Nat.mul_le_mul_right y hy
    have h3 : 3 * y * y ≤ y * y * y := Nat.mul_le_mul_right y (by omega)
    have h4 : y * y * y ≤ y ^ 5 := by
      calc y * y * y = y ^ 3 := by ring
        _ ≤ y ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc stickelbergerWitness N e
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
    _ ≤ L ^ y ^ 5 := Nat.pow_le_pow_right (by positivity) hE
    _ = 2 ^ y ^ 6 := by rw [← pow_mul, ← _root_.pow_succ']

/-- **A bounded integer with the Stickelberger property.** For `N ≥ 1` and `e ≥ 1` there is an
integer `0 < X ≤ 2 ^ (N + e + 3) ^ 6` with the Stickelberger property for `(N, e)`. -/
theorem exists_hasStickelbergerProperty (he : e ≠ 0) :
    ∃ X : ℕ, 0 < X ∧ X ≤ 2 ^ (N + e + 3) ^ 6 ∧ HasStickelbergerProperty.{u} N e X :=
  ⟨stickelbergerWitness N e, stickelbergerWitness_pos N he, stickelbergerWitness_le N e,
    hasStickelbergerProperty_stickelbergerWitness N e⟩

end TauCeti

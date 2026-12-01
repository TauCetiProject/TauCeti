/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.WittVector.Big.NonUnital.Identities
import Mathlib.Data.ZMod.Basic

/-!
# Checks for Frobenius–Verschiebung identities on big Witt rings

These examples exercise the Frobenius–Verschiebung and projection identities on finite truncation
sets over `ℤ`, `ZMod 2`, and nonunital coefficient rings:

* Over `ZMod 2`, `(V_2 1) ^ 2 = 2 • V_2 1 = V_2 (2 • 1) = 0` on `Div(2)`, whereas
  `F_2 (V_2 1) = 2 • 1 ≠ 0` on `Div(4) / 2 = Div(2)` because `W_{Div(2)}(𝔽₂)` does not have
  characteristic `2`.
* Over `ℤ`, `(V_2 1) ^ 2 = 2 • V_2 1`.
* The non-coprime gcd interchange `F_4 (V_6 x) = 2 • V_3 (F_2 x)` and the coprime commutation
  `F_2 (V_3 x) = V_3 (F_2 x)` on `Div(12)`.
* Multiplication of a Teichmüller representative by `V_2 y` over a nonunital ring when `r * r = 0`.
-/

open TauCeti BigWitt

-- On `Div(2)` over `ZMod 2`, `(V_2 1) ^ 2 = 2 • V_2 1 = V_2 (2 • 1) = 0` because
-- `Div(2) / 2 = {1}` and `2 • 1 = 0` in `W_{{1}}(ZMod 2)`.
example :
    (BigWittVector.verschiebung 2
      (1 : BigWittVector (TruncationSet.divisors 2 / 2) (ZMod 2))) ^ 2 = 0 := by
  have h1z : (2 : ℕ) • (1 : BigWittVector (TruncationSet.divisors 2 / 2) ℤ) =
      BigWittVector.mk' (Pi.single 1 2) := by
    refine BigWittVector.ghostMap_injective
      (fun p _ hp ↦ .of_ne_zero (Int.natCast_ne_zero.2 hp.ne_zero)) (funext fun ⟨n, hn⟩ ↦ ?_)
    have hn1 : n = 1 := by
      have hle : 2 * n ≤ 2 := Nat.le_of_dvd (by decide) (TruncationSet.mem_divisors.1 hn).1
      have hpos : 0 < n := (TruncationSet.divisors 2 / 2).pos_of_mem hn
      omega
    subst hn1
    rw [map_nsmul, map_one]
    simp [BigWittVector.ghostMap_apply]
  have h1 : (2 : ℕ) • (1 : BigWittVector (TruncationSet.divisors 2 / 2) (ZMod 2)) = 0 := by
    have hmap := congrArg (BigWittVector.map (Int.castRingHom (ZMod 2))) h1z
    rw [map_nsmul, map_one] at hmap
    refine hmap.trans (BigWittVector.ext fun m ↦ ?_)
    by_cases hm : m ∈ TruncationSet.divisors 2 / 2
    · rw [BigWittVector.coeff_map, BigWittVector.coeff_mk'_of_mem _ hm,
        BigWittVector.coeff_zero]
      rcases eq_or_ne m 1 with rfl | hm1
      · decide
      · simp [Pi.single_eq_of_ne hm1]
    · simp [BigWittVector.coeff_eq_zero_of_notMem _ m hm]
  rw [show (2 : ℕ) = 1 + 1 from rfl, BigWittVector.verschiebung_pow_succ, one_pow, pow_one,
    ← map_nsmul, h1, map_zero]

-- On `Div(4)` over `ZMod 2`, `F_2 (V_2 1) = 2 • 1 ≠ 0`: its second coordinate is `1`.
example :
    BigWittVector.frobenius 2
      (BigWittVector.verschiebung 2
        (1 : BigWittVector (TruncationSet.divisors 4 / 2) (ZMod 2))) ≠ 0 := by
  have h2z : (2 : ℕ) • (1 : BigWittVector (TruncationSet.divisors 4 / 2) ℤ) =
      BigWittVector.mk' fun n ↦ if n = 1 then 2 else if n = 2 then -1 else 0 := by
    refine BigWittVector.ghostMap_injective
      (fun p _ hp ↦ .of_ne_zero (Int.natCast_ne_zero.2 hp.ne_zero)) (funext fun ⟨n, hn⟩ ↦ ?_)
    rw [map_nsmul, map_one, BigWittVector.ghostMap_apply]
    have hd : n ∣ 2 :=
      Nat.dvd_of_mul_dvd_mul_left (by decide) (TruncationSet.mem_divisors.1 hn).1
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with rfl | rfl
    · simp
    · simp [ghostPolynomial_prime Nat.prime_two]
  have h2 :
      ((2 : ℕ) • (1 : BigWittVector (TruncationSet.divisors 4 / 2) (ZMod 2))).coeff 2 = 1 := by
    have hmap := congrArg (BigWittVector.map (Int.castRingHom (ZMod 2))) h2z
    rw [map_nsmul, map_one] at hmap
    have hcoeff := congrArg (BigWittVector.coeff · 2) hmap
    have hmem : 2 ∈ TruncationSet.divisors 4 / 2 := by
      simp [TruncationSet.mem_divisors]
    rw [BigWittVector.coeff_map, BigWittVector.coeff_mk'_of_mem _ hmem] at hcoeff
    simpa using hcoeff
  intro h
  rw [BigWittVector.frobenius_verschiebung] at h
  rw [h, BigWittVector.coeff_zero] at h2
  exact one_ne_zero h2.symm

-- Over `ℤ`, `(V_2 1) ^ 2 = 2 • V_2 1`.
example :
    (BigWittVector.verschiebung 2 (1 : BigWittVector (TruncationSet.divisors 2 / 2) ℤ)) ^ 2 =
      2 • BigWittVector.verschiebung 2 1 := by
  simpa using BigWittVector.verschiebung_pow_succ 2
    (1 : BigWittVector (TruncationSet.divisors 2 / 2) ℤ) 1

-- Non-coprime interchange `F_4 (V_6 x) = 2 • V_3 (F_2 x)` and coprime interchange
-- `F_2 (V_3 x) = V_3 (F_2 x)` on `Div(12)`.
example {R : Type*} [CommRing R]
    (x : BigWittVector (TruncationSet.divisors 12 / 6) R) :
    BigWittVector.frobenius 4 (BigWittVector.verschiebung 6 x) =
      2 • BigWittVector.verschiebung 3
        (BigWittVector.restrict
          (TruncationSet.div_div_div_gcd_comm (TruncationSet.divisors 12) 4 6).le
          (BigWittVector.frobenius 2 x)) :=
  BigWittVector.frobenius_verschiebung_gcd 4 6 x

example {R : Type*} [CommRing R]
    (x : BigWittVector (TruncationSet.divisors 12 / 3) R) :
    BigWittVector.frobenius 2 (BigWittVector.verschiebung 3 x) =
      BigWittVector.verschiebung 3
        (BigWittVector.restrict
          (TruncationSet.div_right_comm (TruncationSet.divisors 12) 2 3).le
          (BigWittVector.frobenius 2 x)) :=
  BigWittVector.frobenius_verschiebung_of_coprime (by decide) x

-- Over a nonunital ring, a square-zero element `r` satisfies `τ(r) * V_2 y = 0`.
example {R : Type*} [NonUnitalCommRing R] {r : R} (hr : r * r = 0)
    (y : NonUnitalBigWittVector (TruncationSet.divisors 2 / 2) R) :
    NonUnitalBigWittVector.teichmuller (TruncationSet.divisors 2) r *
        NonUnitalBigWittVector.verschiebung 2 y = 0 := by
  rw [NonUnitalBigWittVector.teichmuller_mul_verschiebung 1 r y]
  simp [hr]

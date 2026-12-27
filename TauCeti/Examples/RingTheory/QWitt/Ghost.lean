/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.QWitt.Ghost
import Mathlib.Data.ZMod.Basic

/-!
# The ghost maps of `qW_2(ℤ)` and `qW_2(𝔽₂)`

* The top ghost map `qW_2(ℤ) → ℤ[X]/(Φ_2)` sends `q` to `-1` and `V_2(1) = 1 + q` to `0`.
* The Frobenius `F_2 : qW_2(ℤ) → qW_1(ℤ)` sends `V_2(1)` to `2`, whereas the restriction map
  `W_{Div(2)}(ℤ) → W_{Div(1)}(ℤ)` of big Witt vectors sends `V_2(1)` to `0`. So the Frobenius,
  which is the reduction `q ↦ 1`, does not extend the restriction map.
* In `qW_2(𝔽₂)` the element `V_2(1)` is nonzero, although all of its ghosts vanish. So the ghost
  maps are not jointly injective without the regularity hypothesis of
  `TauCeti.QWittVector.eq_of_forall_ghost_eq`.
-/

public section

noncomputable section

namespace TauCeti.Examples.QWittGhost

open BigWitt TruncationSet QWittVector Polynomial

theorem one_mem_divisors_two : 1 ∈ divisors 2 := mem_divisors.2 ⟨one_dvd 2, two_ne_zero⟩

theorem two_mem_divisors_two : 2 ∈ divisors 2 := mem_divisors_self two_ne_zero

/-- The top ghost map of `qW_2(ℤ)` sends `q` to `-1`. -/
theorem ghost_two_q : ghost two_mem_divisors_two (q 2 ℤ) = -1 := by
  have h : AdjoinRoot.mk (cyclotomic 2 ℤ) (X + 1) = 0 :=
    AdjoinRoot.mk_eq_zero.2 (cyclotomic_two ℤ).dvd
  rw [map_add, AdjoinRoot.mk_X, map_one] at h
  rw [ghost_q]
  exact eq_neg_of_add_eq_zero_left h

/-- In `qW_2(ℤ)`, `V_2(1) = 1 + q`. -/
theorem verschiebung_two_one : verschiebung one_mem_divisors_two (1 : QWittVector 1 ℤ) =
    1 + q 2 ℤ := by
  simp [QCrys.qInteger_eq_sum, Finset.sum_range_succ]

/-- The top ghost map of `qW_2(ℤ)` kills `V_2(1)`. -/
theorem ghost_two_verschiebung_one :
    ghost two_mem_divisors_two (verschiebung one_mem_divisors_two (1 : QWittVector 1 ℤ)) = 0 := by
  rw [verschiebung_two_one, map_add, map_one, ghost_two_q, add_neg_cancel]

/-- The Frobenius `F_2 : qW_2(ℤ) → qW_1(ℤ)` sends `V_2(1)` to `2`. -/
theorem frobenius_verschiebung_one :
    QWittVector.frobenius one_mem_divisors_two (verschiebung one_mem_divisors_two 1) =
      (2 : QWittVector 1 ℤ) := by
  rw [QWittVector.frobenius_verschiebung]
  simp

/-- The restriction map `W_{Div(2)}(ℤ) → W_{Div(1)}(ℤ)` sends `V_2(1)` to `0`. -/
theorem restrict_divisorsVerschiebung_one (h : divisors 1 ≤ divisors 2) :
    BigWittVector.restrict h
      (BigWittVector.divisorsVerschiebung (R := ℤ) one_mem_divisors_two 1) = 0 := by
  refine (BigWittVector.restrict_eq_zero_iff h).2 fun n hn ↦ ?_
  obtain rfl : n = 1 := Nat.dvd_one.1 (mem_divisors.1 hn).1
  rw [BigWittVector.divisorsVerschiebung_apply]
  exact BigWittVector.coeff_verschiebung_of_not_dvd _ _ (by decide)

/-- The second coordinate of `V_2(1)` is `1`. -/
theorem coeff_two_divisorsVerschiebung_one {R : Type*} [CommRing R] :
    (BigWittVector.divisorsVerschiebung (R := R) one_mem_divisors_two 1).coeff 2 = 1 := by
  rw [BigWittVector.divisorsVerschiebung_apply]
  exact (BigWittVector.coeff_verschiebung_mul 2 _ 1).trans (by simp)

/-- In `W_{Div(2)}(𝔽₂)`, `V_2(1) = 2`. -/
theorem divisorsVerschiebung_one_eq_two :
    BigWittVector.divisorsVerschiebung (R := ZMod 2) one_mem_divisors_two 1 = 2 := by
  -- Over `ℤ`, the vector `2` has coordinates `(2, -1)`, as `2 ^ 2 + 2 * (-1) = 2`.
  have h2 : (2 : BigWittVector (divisors 2) ℤ) =
      BigWittVector.mk' (fun n ↦ if n = 1 then 2 else -1) := by
    refine BigWittVector.ghostMap_injective
      (fun p _ hp ↦ .of_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero)) (funext fun ⟨n, hn⟩ ↦ ?_)
    rw [map_ofNat, BigWittVector.ghostMap_apply]
    obtain rfl | rfl := (Nat.dvd_prime Nat.prime_two).1 (mem_divisors.1 hn).1
    · simp [hn]
    · simp [ghostPolynomial_eq_sum, Nat.Prime.divisors Nat.prime_two, one_mem_of_mem hn]
  have h := congrArg (BigWittVector.map (Int.castRingHom (ZMod 2))) h2
  rw [map_ofNat] at h
  rw [h]
  ext n
  by_cases hn : n ∈ divisors 2
  · obtain rfl | rfl := (Nat.dvd_prime Nat.prime_two).1 (mem_divisors.1 hn).1
    · rw [BigWittVector.divisorsVerschiebung_apply,
        BigWittVector.coeff_verschiebung_of_not_dvd _ _ (by decide)]
      simp [hn, CharTwo.two_eq_zero]
    · rw [coeff_two_divisorsVerschiebung_one]
      simp [hn]
  · rw [BigWittVector.coeff_eq_zero_of_notMem _ n hn, BigWittVector.coeff_eq_zero_of_notMem _ n hn]

/-- The ring homomorphism `qW_2(𝔽₂) → W_{Div(2)}(𝔽₂)` which is the identity on big Witt vectors and
sends `q` to `1`. -/
def toBigWitt : QWittVector 2 (ZMod 2) →+* BigWittVector (divisors 2) (ZMod 2) :=
  lift (RingHom.id _) 1 (fun d hd x ↦ by simp) (fun d e hd he x ↦ by
    obtain rfl | rfl := (Nat.dvd_prime Nat.prime_two).1 (mem_divisors.1 hd).1
    · obtain rfl := Nat.dvd_one.1 (mem_divisors.1 he).1
      simp
    · obtain rfl | rfl := (Nat.dvd_prime Nat.prime_two).1 (mem_divisors.1 he).1
      · simpa [divisorsVerschiebung_one_eq_two, mul_comm] using
          (BigWittVector.divisorsVerschiebung_divisorsFrobenius_mul one_mem_divisors_two x 1).symm
      · simp)

/-- In `qW_2(𝔽₂)`, `V_2(1)` is nonzero. -/
theorem verschiebung_one_ne_zero :
    verschiebung one_mem_divisors_two (1 : QWittVector 1 (ZMod 2)) ≠ 0 := by
  intro h
  have h' := congrArg (fun x ↦ (toBigWitt x).coeff 2) h
  rw [← map_one (ofWitt 1 (ZMod 2)), verschiebung_ofWitt] at h'
  simp [toBigWitt, coeff_two_divisorsVerschiebung_one] at h'

/-- All ghosts of `V_2(1) ∈ qW_2(𝔽₂)` vanish. -/
theorem ghost_verschiebung_one_eq_zero {d : ℕ} (hd : d ∈ divisors 2) :
    ghost hd (verschiebung one_mem_divisors_two (1 : QWittVector 1 (ZMod 2))) = 0 := by
  obtain rfl | rfl := (Nat.dvd_prime Nat.prime_two).1 (mem_divisors.1 hd).1
  · rw [ghost_verschiebung one_mem_divisors_two (mem_divisors_self one_ne_zero), map_one, mul_one,
      ← map_natCast (AdjoinRoot.of _)]
    simp [CharTwo.two_eq_zero]
  · exact ghost_verschiebung_of_not_dvd _ _ (by decide) _

end TauCeti.Examples.QWittGhost

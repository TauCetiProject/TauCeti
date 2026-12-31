/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Multiplicity
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite
import TauCeti.RingTheory.Localization.Ideal

/-!
# Divisibility in `ℤ[1/Δ]` is detected in `ℤ_p` for the primes `p ∤ Δ`

Let `S` be a localization of `ℤ` away from an integer `Δ`, such as `ℤ[1/Δ]`. For a prime `p`
not dividing `Δ`, the image of `Δ` in `ℤ_p` is a unit, so the inclusion `ℤ → ℤ_p` extends to a
ring homomorphism `S → ℤ_p` (`IsLocalization.Away.toPadicInt`); followed by `ℤ_p → ℚ_p` it sends
the fraction `b / s` to `b / s`. These maps detect divisibility in `S`: `a` divides `b` in `S`
exactly when the image of `a` divides the image of `b` in `ℤ_p` for every prime `p ∤ Δ`
(`IsLocalization.Away.dvd_iff_forall_toPadicInt_dvd`). For an integer `d`, this says that `b ∈ S`
lies in `dS` exactly when its image lies in `dℤ_p` for every prime `p ∤ Δ`.

For integers `d` and `b`, the element `b` lies in `dS` exactly when `d ∣ Δ ^ k * b` in `ℤ` for some
`k` (`IsLocalization.Away.algebraMap_dvd_algebraMap_iff`). This holds
exactly when `d` divides `b` in `ℤ_p` for every prime `p ∤ Δ`
(`Int.exists_dvd_pow_mul_iff_forall_dvd_padicInt`), that is, for nonzero `d` and `b`, when
`v_p(d) ≤ v_p(b)` for every prime `p ∤ Δ`
(`Int.exists_dvd_pow_mul_iff_forall_padicValInt_le`). The primes dividing `Δ` impose no condition,
and for `Δ = ±1` every prime is tested. Nothing excludes `Δ = 0`, for which `S` is the zero ring
and no prime is tested.

For `Δ = p` itself there is only a map to the field, `ℤ[1/p] → ℚ_p`
(`IsLocalization.Away.toPadic`), and an element of `ℤ[1/p]` whose image lies in `ℤ_p` is an integer
(`IsLocalization.Away.exists_intCast_eq_of_norm_toPadic_le_one`): `ℤ[1/p] ∩ ℤ_p = ℤ`.

For a local ring `O` integral over `ℤ_p` with maximal ideal `(π)`, such as the ring of integers of a
finite extension of `ℚ_p`, inverting `p` in an `O`-algebra is the same as inverting `π`
(`TauCeti.PadicInt.isLocalization_away_natCast_iff`).

## Main definitions

* `IsLocalization.Away.toPadicInt`: the ring homomorphism `ℤ[1/Δ] → ℤ_p` for a prime `p ∤ Δ`.
* `IsLocalization.Away.toPadic`: the ring homomorphism `ℤ[1/p] → ℚ_p`.

## Main results

* `Int.exists_dvd_pow_mul_iff_forall_dvd_padicInt`: `d ∣ Δ ^ k * b` for some `k` exactly when `d`
  divides `b` in `ℤ_p` for every prime `p ∤ Δ`.
* `Int.exists_dvd_pow_mul_iff_forall_padicValInt_le`: for nonzero `d` and `b`, the same condition
  holds exactly when `v_p(d) ≤ v_p(b)` for every prime `p ∤ Δ`.
* `IsLocalization.Away.coe_toPadicInt_mk'`: `ℤ[1/Δ] → ℤ_p → ℚ_p` sends `b / s` to `b / s`.
* `IsLocalization.Away.dvd_iff_forall_toPadicInt_dvd`: divisibility in `ℤ[1/Δ]` is detected in
  `ℤ_p` for the primes `p ∤ Δ`.
* `IsLocalization.Away.toPadic_mk'` and `IsLocalization.Away.toPadic_injective`: `ℤ[1/p] → ℚ_p`
  sends `b / s` to `b / s`, and is injective.
* `IsLocalization.Away.exists_intCast_eq_of_norm_toPadic_le_one`: `ℤ[1/p] ∩ ℤ_p = ℤ`.
* `TauCeti.PadicInt.isLocalization_away_natCast_iff`: for `O` integral over `ℤ_p` with uniformizer
  `π`, inverting `p` in an `O`-algebra is the same as inverting `π`.
-/

public section

namespace Int

/-- **Local detection of divisibility after inverting `Δ`**: an integer `d` divides `Δ ^ k * b`
for some `k` exactly when `d` divides `b` in `ℤ_p` for every prime `p` not dividing `Δ`. -/
theorem exists_dvd_pow_mul_iff_forall_dvd_padicInt {Δ d b : ℤ} :
    (∃ k : ℕ, d ∣ Δ ^ k * b) ↔
      ∀ (p : ℕ) [Fact p.Prime], ¬(p : ℤ) ∣ Δ → (d : ℤ_[p]) ∣ (b : ℤ_[p]) := by
  refine ⟨fun ⟨k, hk⟩ p _ hp ↦ ?_, fun h ↦ ?_⟩
  · have := Int.cast_dvd_cast (α := ℤ_[p]) _ _ hk
    push_cast at this
    exact ((PadicInt.isUnit_intCast_iff.2 hp).pow k).dvd_mul_left.1 this
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · exact ⟨1, by simp⟩
  rcases eq_or_ne d 0 with rfl | hd
  · -- Then `b = 0`, as a prime `p > |Δ|` does not divide `Δ`.
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (Δ.natAbs + 1)
    have := Fact.mk hp
    have hpΔ : ¬(p : ℤ) ∣ Δ := fun hdvd ↦ by
      have := Nat.le_of_dvd (Int.natAbs_pos.2 hΔ) (Int.natCast_dvd.1 hdvd)
      omega
    exact ⟨0, by simpa using h p hpΔ⟩
  -- Otherwise `d ∣ Δ ^ |d| * b`, tested on the prime powers dividing `d`.
  refine ⟨d.natAbs, ?_⟩
  rw [← Int.natAbs_dvd_natAbs, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hj
  have hjd : j ≤ d.natAbs :=
    (Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd (Int.natAbs_pos.2 hd) hj)
  rw [← Int.natCast_dvd, Nat.cast_pow] at hj ⊢
  by_cases hpΔ : (p : ℤ) ∣ Δ
  · exact ((pow_dvd_pow_of_dvd hpΔ j).trans (pow_dvd_pow Δ hjd)).mul_right b
  · have := Fact.mk hp
    rw [← PadicInt.pow_p_dvd_int_iff] at hj ⊢
    push_cast
    exact (hj.trans (h p hpΔ)).mul_left _

/-- For nonzero `d` and `b`, `d ∣ Δ ^ k * b` for some `k` exactly when `v_p(d) ≤ v_p(b)` for every
prime `p` not dividing `Δ`. -/
theorem exists_dvd_pow_mul_iff_forall_padicValInt_le {Δ d b : ℤ} (hd : d ≠ 0) (hb : b ≠ 0) :
    (∃ k : ℕ, d ∣ Δ ^ k * b) ↔
      ∀ p : ℕ, p.Prime → ¬(p : ℤ) ∣ Δ → padicValInt p d ≤ padicValInt p b := by
  rw [exists_dvd_pow_mul_iff_forall_dvd_padicInt]
  refine forall_congr' fun p ↦ ⟨fun h hp hpΔ ↦ ?_, fun h _ hpΔ ↦ ?_⟩
  · have := Fact.mk hp
    exact (PadicInt.intCast_dvd_intCast_iff_padicValInt_le hd hb).1 (h hpΔ)
  · exact (PadicInt.intCast_dvd_intCast_iff_padicValInt_le hd hb).2 (h Fact.out hpΔ)

end Int

namespace IsLocalization.Away

variable {S : Type*} [CommRing S] [Algebra ℤ S] {Δ : ℤ} [IsLocalization.Away Δ S] {p : ℕ}
  [Fact p.Prime]

variable (p) in
/-- The ring homomorphism `ℤ[1/Δ] → ℤ_p` for a prime `p` not dividing `Δ`: it extends the
inclusion `ℤ → ℤ_p`, which sends `Δ` to a unit. -/
noncomputable def toPadicInt (hp : ¬(p : ℤ) ∣ Δ) : S →+* ℤ_[p] :=
  lift Δ (g := Int.castRingHom ℤ_[p]) (PadicInt.isUnit_intCast_iff.2 hp)

/-- `ℤ[1/Δ] → ℤ_p → ℚ_p` sends the fraction `b / s` to `b / s`. -/
@[simp]
theorem coe_toPadicInt_mk' (hp : ¬(p : ℤ) ∣ Δ) (b : ℤ) (s : Submonoid.powers Δ) :
    (toPadicInt p hp (mk' S b s) : ℚ_[p]) = b / (s : ℤ) := by
  have hs : ((s : ℤ) : ℚ_[p]) ≠ 0 := by
    obtain ⟨n, hn⟩ := s.property
    rw [← hn, Int.cast_pow]
    exact pow_ne_zero n (Int.cast_ne_zero.2 fun h ↦ hp (h ▸ dvd_zero _))
  rw [eq_div_iff hs]
  simpa using congrArg (fun z ↦ (toPadicInt p hp z : ℚ_[p])) (mk'_spec S b s)

variable (Δ) in
/-- **Local detection of divisibility in `ℤ[1/Δ]`**: in a localization `S` of `ℤ` away from `Δ`,
`a` divides `b` exactly when the image of `a` divides the image of `b` in `ℤ_p` for every prime
`p` not dividing `Δ`. For `a` an integer `d`, this says that `b` lies in `dS` exactly when its
image lies in `dℤ_p` for every such `p`. -/
theorem dvd_iff_forall_toPadicInt_dvd {a b : S} :
    a ∣ b ↔ ∀ (p : ℕ) [Fact p.Prime] (hp : ¬(p : ℤ) ∣ Δ),
      toPadicInt p hp a ∣ toPadicInt p hp b := by
  -- Clear denominators: `a * Δ ^ m` and `b * Δ ^ n` are integers.
  obtain ⟨m, a', ha⟩ := surj Δ a
  obtain ⟨n, b', hb⟩ := surj Δ b
  have hu := algebraMap_isUnit (S := S) Δ
  rw [← (hu.pow m).mul_right_dvd, ← (hu.pow n).dvd_mul_right, ha, hb,
    algebraMap_dvd_algebraMap_iff Δ, Int.exists_dvd_pow_mul_iff_forall_dvd_padicInt]
  refine forall_congr' fun p ↦ forall_congr' fun _ ↦ forall_congr' fun hp ↦ ?_
  have hΔ := PadicInt.isUnit_intCast_iff.2 hp
  have ha' : toPadicInt p hp a * (Δ : ℤ_[p]) ^ m = a' := by
    simpa using congrArg (toPadicInt p hp) ha
  have hb' : toPadicInt p hp b * (Δ : ℤ_[p]) ^ n = b' := by
    simpa using congrArg (toPadicInt p hp) hb
  rw [← ha', ← hb', (hΔ.pow m).mul_right_dvd, (hΔ.pow n).dvd_mul_right]

section Prime

variable (p) [IsLocalization.Away (p : ℤ) S]

/-- The ring homomorphism `ℤ[1/p] → ℚ_p`, for a prime `p`. -/
noncomputable def toPadic : S →+* ℚ_[p] :=
  lift (p : ℤ) (g := Int.castRingHom ℚ_[p])
    (IsUnit.mk0 _ (by simpa using (Fact.out : p.Prime).ne_zero))

variable {p}

/-- `ℤ[1/p] → ℚ_p` sends the fraction `b / s` to `b / s`. -/
@[simp]
theorem toPadic_mk' (b : ℤ) (s : Submonoid.powers (p : ℤ)) :
    toPadic p (mk' S b s) = (b / (s : ℤ) : ℚ_[p]) := by
  have hs : ((s : ℤ) : ℚ_[p]) ≠ 0 := by
    obtain ⟨n, hn⟩ := s.property
    rw [← hn]
    simpa using fun h : p = 0 ↦ ((Fact.out : p.Prime).ne_zero h).elim
  rw [eq_div_iff hs]
  simpa using congrArg (toPadic p) (mk'_spec S b s)

/-- The ring homomorphism `ℤ[1/p] → ℚ_p` is injective. -/
theorem toPadic_injective : Function.Injective (toPadic p : S →+* ℚ_[p]) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨k, a, ha⟩ := surj (p : ℤ) x
  obtain rfl : a = 0 := by simpa [hx, eq_comm] using congrArg (toPadic p) ha
  exact ((algebraMap_isUnit (S := S) (p : ℤ)).pow k).mul_left_eq_zero.1 (by simpa using ha)

/-- **`ℤ[1/p] ∩ ℤ_p = ℤ`**: an element of `ℤ[1/p]` whose image in `ℚ_p` is a `p`-adic integer is
an integer. -/
theorem exists_intCast_eq_of_norm_toPadic_le_one {x : S} (hx : ‖toPadic p x‖ ≤ 1) :
    ∃ n : ℤ, (n : S) = x := by
  obtain ⟨k, a, ha⟩ := surj (p : ℤ) x
  have ha' : toPadic p x * (p : ℚ_[p]) ^ k = a := by simpa using congrArg (toPadic p) ha
  have hnorm : ‖(a : ℚ_[p])‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
    rw [← ha', norm_mul, Padic.norm_p_pow]
    exact mul_le_of_le_one_left (zpow_nonneg p.cast_nonneg _) hx
  obtain ⟨n, rfl⟩ := (Padic.norm_int_le_pow_iff_dvd a k).1 hnorm
  refine ⟨n, ((algebraMap_isUnit (S := S) (p : ℤ)).pow k).mul_right_cancel ?_⟩
  rw [ha]
  simp [mul_comm]

end Prime

end IsLocalization.Away

/-- **Inverting `p` is inverting a uniformizer.** Let `O` be a local ring integral over `ℤ_p` with
maximal ideal `(π)`, for instance the ring of integers of a finite extension of `ℚ_p`. For an
`O`-algebra `R`, a localization of `R` away from `p` is one away from `π`, and conversely. -/
theorem TauCeti.PadicInt.isLocalization_away_natCast_iff {p : ℕ} [Fact p.Prime] {O R : Type*}
    [CommRing O] [IsLocalRing O] [Algebra ℤ_[p] O] [Algebra.IsIntegral ℤ_[p] O] [CommRing R]
    [Algebra O R] {π : O} (hπ : IsLocalRing.maximalIdeal O = Ideal.span {π}) (C : Type*)
    [CommRing C] [Algebra R C] :
    IsLocalization.Away (p : R) C ↔ IsLocalization.Away (algebraMap O R π) C := by
  let : Algebra ℤ_[p] R := .compHom R (algebraMap ℤ_[p] O)
  have : IsScalarTower ℤ_[p] O R := .of_algebraMap_eq fun _ ↦ rfl
  simpa using TauCeti.IsLocalRing.isLocalization_away_algebraMap_iff (A := R)
    (_root_.PadicInt.maximalIdeal_eq_span_p (p := p)) hπ C

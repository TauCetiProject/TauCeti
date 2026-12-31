/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Rat.SquarefreePart
public import TauCeti.NumberTheory.Dioph.Rat.SemilocalTrace
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.Padics.PadicVal.Rat
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.NumberTheory.Padics.SerreSigns
import TauCeti.NumberTheory.Quaternion.Ramification.Prime

/-!
# Koenigsmann's prime-class semilocal rings

For `p, q ∈ ℚˣ`, Koenigsmann combines the semilocal trace sets `T_{a,b}`
(`TauCeti.semilocalTraceSet`) into four rings whose finite ramification supports are cut out by
congruence classes of primes modulo `8`:
```text
R³_p  = T_{-1,-p} + T_{2,-p},     R⁵_p = T_{-2,-p} + T_{2,-p},
R⁷_p  = T_{-1,-p} + T_{-2,p},     R¹_{p,q} = T_{-2p,q} + T_{2p,q}.
```
Let `P(p)` be the set of primes `ℓ` at which `v_ℓ(p)` is odd and `P^[k](p)` the primes in `P(p)`
congruent to `k` modulo `8`. Writing `ℤ_(ℓ)` for the rationals that are `ℓ`-adically integral,
and reading an empty intersection as `ℚ`:

* if `p ∈ k + 8 ℤ_(2)` for `k = 3, 5, 7`, then `R^k_p = ⋂_{ℓ ∈ P^[k](p)} ℤ_(ℓ)`;
* `R¹_{p,q}` is the intersection of `ℤ_(ℓ)` over the primes `ℓ` at which both `ℍ[ℚ,-2p,q]` and
  `ℍ[ℚ,2p,q]` ramify, and `2` is not one of them when `q ∈ 3 + 4 ℤ_(2)`, in particular under
  Koenigsmann's guards `p ∈ 1 + 8 ℤ_(2)`, `q ∈ 3 + 8 ℤ_(2)`.

Since `ℚ ∩ ℤ_2 = ℤ_(2)`, the guard `p ∈ k + 8 ℤ_(2)` is stated in `ℚ_2` as
`∃ z : ℤ_[2], (p : ℚ_[2]) = k + 8 * z`. Without the congruence guard on `p` the odd primes are
still described by `P^[k](p)`, but an extra `2`-integrality condition can occur; the unguarded
results keep it. For instance `R³_5 = ℤ_(2)` although `P^[3](5)` is empty. Each of the four sets
is existential over `ℚ`, uniformly in its parameters, by
`TauCeti.mem_add_semilocalTraceSet_iff_exists_coords`.

The odd primes are handled by the ramification criteria for `ℍ[ℚ,c,b]` with `c = -1, 2, -2`
(`TauCeti.QuaternionAlgebra.isRamifiedAtPrime_neg_one_left_iff_of_ne_two` and its analogues),
which come from Serre's formula and the supplementary laws `(-1/ℓ) = χ₄(ℓ)`, `(2/ℓ) = χ₈(ℓ)`,
`(-2/ℓ) = χ₈'(ℓ)`; the prime `2` by Serre's formula over `ℚ_2`
(`TauCeti.QuaternionAlgebra.isRamifiedAtPrime_two_iff_of_eq_two_zpow_mul`). The intersection
formula for the sum of two semilocal trace sets is
`TauCeti.mem_add_semilocalTraceSet_rat_iff_of_pos`.

## Main definitions

* `TauCeti.primeClassSupport`: the finite set `P^[k](p)`.
* `TauCeti.classOneSupport`: the finite set `P(p, q)` of odd primes at which both `ℍ[ℚ,-2p,q]` and
  `ℍ[ℚ,2p,q]` ramify.
* `TauCeti.classThreeRing`, `TauCeti.classFiveRing`, `TauCeti.classSevenRing`,
  `TauCeti.classOneRing`: the sets `R³_p`, `R⁵_p`, `R⁷_p` and `R¹_{p,q}`.

## Main results

* `TauCeti.mem_classThreeRing_iff`, `TauCeti.mem_classFiveRing_iff`,
  `TauCeti.mem_classSevenRing_iff`: the intersection description with the dyadic condition kept.
* `TauCeti.mem_classThreeRing_iff_of_eq_three_add_eight_mul`,
  `TauCeti.mem_classFiveRing_iff_of_eq_five_add_eight_mul`,
  `TauCeti.mem_classSevenRing_iff_of_eq_seven_add_eight_mul`: Koenigsmann's Proposition 10 for
  the classes `3`, `5`, `7`.
* `TauCeti.mem_classOneRing_iff` and `TauCeti.mem_classOneRing_iff_of_eq_three_add_four_mul`:
  the class-`1` ring `R¹_{p,q}`, which is the intersection over `P(p, q)` when `q ≡ 3 (mod 4)`.
* `TauCeti.classThreeRing_eq_univ_of_primeClassSupport_eq_empty` and its class-`5`, `7` and `1`
  analogues: under the guard, an empty support gives `ℚ`.
* `TauCeti.mem_classThreeRing_natCast_iff`, `TauCeti.mem_classFiveRing_natCast_iff`,
  `TauCeti.mem_classSevenRing_natCast_iff`: for a prime `p ≡ k (mod 8)`, `R^k_p = ℤ_(p)`.
* `TauCeti.mem_classThreeRing_five_iff`: `R³_5 = ℤ_(2)`, so the guard cannot be dropped.
* `TauCeti.classOneSupport_one_three` and `TauCeti.classOneRing_one_three`: `P(1, 3)` is empty and
  `R¹_{1,3} = ℚ`.

## References

* J. Koenigsmann, *Defining `ℤ` in `ℚ`*, Ann. of Math. 183 (2016), Definitions 7 and 9,
  pp. 79–80, and Proposition 10, pp. 80–81.
-/

public section

open TauCeti.QuaternionAlgebra
open scoped Pointwise

namespace TauCeti

/-! ### The prime supports `P^[k](p)` -/

/-- The finite set `P^[k](p)` of primes `ℓ ≡ k (mod 8)` at which the `ℓ`-adic valuation of
`p : ℚ` is odd. The primes of odd valuation, Koenigsmann's `P(p)`, are the prime factors of the
squarefree part `Rat.squarefreePart p`, so for `k = 1, 3, 5, 7` this is `P(p) ∩ P^[k]`. -/
noncomputable def primeClassSupport (k : ℕ) (p : ℚ) : Finset ℕ :=
  {ℓ ∈ p.squarefreePart.natAbs.primeFactors | ℓ % 8 = k}

/-- A natural number lies in `P^[k](p)` exactly when it is a prime congruent to `k` modulo `8`
at which `p` has odd valuation. -/
@[simp]
theorem mem_primeClassSupport {k : ℕ} {p : ℚ} {ℓ : ℕ} :
    ℓ ∈ primeClassSupport k p ↔ ℓ.Prime ∧ ℓ % 8 = k ∧ Odd (padicValRat ℓ p) := by
  simp only [primeClassSupport, Finset.mem_filter, Nat.mem_primeFactors]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · constructor
    · rintro ⟨⟨hℓ, hdvd, -⟩, hk⟩
      have := Fact.mk hℓ
      exact ⟨hℓ, hk, (Rat.prime_dvd_squarefreePart_iff hp).1 (Int.natCast_dvd.2 hdvd)⟩
    · rintro ⟨hℓ, hk, hv⟩
      have := Fact.mk hℓ
      exact ⟨⟨hℓ, Int.natCast_dvd.1 ((Rat.prime_dvd_squarefreePart_iff hp).2 hv),
        Int.natAbs_ne_zero.2 (Rat.squarefreePart_ne_zero hp)⟩, hk⟩

/-- For a prime `p`, `P^[p mod 8](p) = {p}`. -/
theorem primeClassSupport_natCast {p : ℕ} (hp : p.Prime) :
    primeClassSupport (p % 8) p = {p} := by
  have := Fact.mk hp
  ext ℓ
  simp only [mem_primeClassSupport, Finset.mem_singleton]
  constructor
  · rintro ⟨hℓ, -, h⟩
    have := Fact.mk hℓ
    exact padicValRat.eq_of_odd_natCast hp h
  · rintro rfl
    simpa [padicValRat.of_nat, Nat.Prime.multiplicity_self] using hp

/-! ### The four rings -/

/-- Koenigsmann's ring `R³_p = T_{-1,-p} + T_{2,-p}`. -/
def classThreeRing (p : ℚ) : Set ℚ :=
  semilocalTraceSet (-1) (-p) + semilocalTraceSet 2 (-p)

/-- Koenigsmann's ring `R⁵_p = T_{-2,-p} + T_{2,-p}`. -/
def classFiveRing (p : ℚ) : Set ℚ :=
  semilocalTraceSet (-2) (-p) + semilocalTraceSet 2 (-p)

/-- Koenigsmann's ring `R⁷_p = T_{-1,-p} + T_{-2,p}`. -/
def classSevenRing (p : ℚ) : Set ℚ :=
  semilocalTraceSet (-1) (-p) + semilocalTraceSet (-2) p

/-- Koenigsmann's ring `R¹_{p,q} = T_{-2p,q} + T_{2p,q}`. -/
def classOneRing (p q : ℚ) : Set ℚ :=
  semilocalTraceSet (-2 * p) q + semilocalTraceSet (2 * p) q

/-- `R³_p` as a sum of two semilocal trace sets. -/
theorem classThreeRing_def (p : ℚ) :
    classThreeRing p = semilocalTraceSet (-1) (-p) + semilocalTraceSet 2 (-p) :=
  (rfl)

/-- `R⁵_p` as a sum of two semilocal trace sets. -/
theorem classFiveRing_def (p : ℚ) :
    classFiveRing p = semilocalTraceSet (-2) (-p) + semilocalTraceSet 2 (-p) :=
  (rfl)

/-- `R⁷_p` as a sum of two semilocal trace sets. -/
theorem classSevenRing_def (p : ℚ) :
    classSevenRing p = semilocalTraceSet (-1) (-p) + semilocalTraceSet (-2) p :=
  (rfl)

/-- The finite set `P(p, q)` of odd primes `ℓ` at which both `ℍ[ℚ,-2p,q]` and `ℍ[ℚ,2p,q]` ramify:
the odd part of the common finite ramification support `Δ_{-2p,q} ∩ Δ_{2p,q}`. When
`q ∈ 3 + 4 ℤ_(2)` the prime `2` is not in that common support, so `P(p, q)` is all of it. -/
noncomputable def classOneSupport (p q : ℚˣ) : Finset ℕ :=
  ((ramifiedPrimes (Units.mk0 (-2) (by norm_num) * p) q ∩
    ramifiedPrimes (Units.mk0 2 two_ne_zero * p) q).map
      ⟨(↑), Nat.Primes.coe_nat_injective⟩).erase 2

/-- Every element of `P(p, q)` is prime. -/
theorem prime_of_mem_classOneSupport {p q : ℚˣ} {ℓ : ℕ} (h : ℓ ∈ classOneSupport p q) :
    ℓ.Prime := by
  simp only [classOneSupport, Finset.mem_erase, Finset.mem_map] at h
  obtain ⟨-, ℓ', -, rfl⟩ := h
  exact ℓ'.prop

/-- A prime `ℓ` lies in `P(p, q)` exactly when it is odd and both `ℍ[ℚ,-2p,q]` and `ℍ[ℚ,2p,q]`
ramify at it. -/
@[simp]
theorem mem_classOneSupport {p q : ℚˣ} {ℓ : ℕ} [Fact ℓ.Prime] :
    ℓ ∈ classOneSupport p q ↔ ℓ ≠ 2 ∧ IsRamifiedAtPrime (Units.mk0 (-2) (by norm_num) * p) q ℓ ∧
      IsRamifiedAtPrime (Units.mk0 2 two_ne_zero * p) q ℓ := by
  simp only [classOneSupport, Finset.mem_erase, Finset.mem_map, Finset.mem_inter,
    mem_ramifiedPrimes]
  constructor
  · rintro ⟨h2, ℓ', ⟨h₁, h₂⟩, rfl⟩
    exact ⟨h2, h₁, h₂⟩
  · rintro ⟨h2, h₁, h₂⟩
    exact ⟨h2, ⟨ℓ, Fact.out⟩, ⟨h₁, h₂⟩, rfl⟩

/-- `R¹_{p,q}` as a sum of two semilocal trace sets. -/
theorem classOneRing_def (p q : ℚ) :
    classOneRing p q = semilocalTraceSet (-2 * p) q + semilocalTraceSet (2 * p) q :=
  (rfl)

/-- The common finite ramification support of two quaternion algebras, split into the odd primes
of a prime class and the prime `2`. -/
private theorem mem_add_semilocalTraceSet_iff_primeClassSupport {a b c d : ℚˣ} {k : ℕ} {p : ℚ}
    (hpos : 0 < (a : ℚ) ∨ 0 < (b : ℚ) ∨ 0 < (c : ℚ) ∨ 0 < (d : ℚ)) (hk : k % 2 = 1)
    (hodd : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 →
      (IsRamifiedAtPrime a b ℓ ∧ IsRamifiedAtPrime c d ℓ ↔
        ℓ % 8 = k ∧ Odd (padicValRat ℓ p)))
    (x : ℚ) :
    x ∈ semilocalTraceSet (a : ℚ) b + semilocalTraceSet (c : ℚ) d ↔
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ primeClassSupport k p → ‖(x : ℚ_[ℓ])‖ ≤ 1) ∧
        (IsRamifiedAtPrime a b 2 → IsRamifiedAtPrime c d 2 → ‖(x : ℚ_[2])‖ ≤ 1) := by
  rw [mem_add_semilocalTraceSet_rat_iff_of_pos a b c d hpos]
  refine ⟨fun h ↦ ⟨fun ℓ _ hℓ ↦ ?_, h 2⟩, fun ⟨h, h2⟩ ℓ _ hab hcd ↦ ?_⟩
  · rw [mem_primeClassSupport] at hℓ
    have hℓ2 : ℓ ≠ 2 := by rintro rfl; omega
    obtain ⟨hab, hcd⟩ := (hodd ℓ hℓ2).2 hℓ.2
    exact h ℓ hab hcd
  · rcases eq_or_ne ℓ 2 with rfl | hℓ2
    · exact h2 hab hcd
    · exact h ℓ (mem_primeClassSupport.2 ⟨Fact.out, (hodd ℓ hℓ2).1 ⟨hab, hcd⟩⟩)

/-! ### Koenigsmann's Proposition 10 -/

/-- `R³_p` is the intersection of `ℤ_(ℓ)` over `ℓ ∈ P^[3](p)`, together with `ℤ_(2)` when both
`ℍ[ℚ,-1,-p]` and `ℍ[ℚ,2,-p]` ramify at `2`. -/
theorem mem_classThreeRing_iff (p : ℚˣ) (x : ℚ) :
    x ∈ classThreeRing p ↔
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ primeClassSupport 3 p → ‖(x : ℚ_[ℓ])‖ ≤ 1) ∧
        (IsRamifiedAtPrime (-1) (-p) 2 → IsRamifiedAtPrime (Units.mk0 2 two_ne_zero) (-p) 2 →
          ‖(x : ℚ_[2])‖ ≤ 1) := by
  have hdef : classThreeRing p = semilocalTraceSet (((-1 : ℚˣ)) : ℚ) ((-p : ℚˣ) : ℚ) +
      semilocalTraceSet ((Units.mk0 2 two_ne_zero : ℚˣ) : ℚ) ((-p : ℚˣ) : ℚ) := by
    simp [classThreeRing]
  rw [hdef]
  refine mem_add_semilocalTraceSet_iff_primeClassSupport (by simp) (by norm_num)
    (fun ℓ _ hℓ ↦ ?_) x
  rw [isRamifiedAtPrime_neg_one_left_iff_of_ne_two hℓ,
    isRamifiedAtPrime_two_left_iff_of_ne_two hℓ, Units.val_neg, padicValRat.neg]
  constructor
  · rintro ⟨⟨hv, h₁⟩, -, h₂⟩
    exact ⟨by omega, hv⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨hv, by omega⟩, hv, by omega⟩

/-- `R⁵_p` is the intersection of `ℤ_(ℓ)` over `ℓ ∈ P^[5](p)`, together with `ℤ_(2)` when both
`ℍ[ℚ,-2,-p]` and `ℍ[ℚ,2,-p]` ramify at `2`. -/
theorem mem_classFiveRing_iff (p : ℚˣ) (x : ℚ) :
    x ∈ classFiveRing p ↔
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ primeClassSupport 5 p → ‖(x : ℚ_[ℓ])‖ ≤ 1) ∧
        (IsRamifiedAtPrime (Units.mk0 (-2) (by norm_num)) (-p) 2 →
          IsRamifiedAtPrime (Units.mk0 2 two_ne_zero) (-p) 2 → ‖(x : ℚ_[2])‖ ≤ 1) := by
  have hdef : classFiveRing p = semilocalTraceSet ((Units.mk0 (-2) (by norm_num) : ℚˣ) : ℚ)
      ((-p : ℚˣ) : ℚ) + semilocalTraceSet ((Units.mk0 2 two_ne_zero : ℚˣ) : ℚ) ((-p : ℚˣ) : ℚ) := by
    simp [classFiveRing]
  rw [hdef]
  refine mem_add_semilocalTraceSet_iff_primeClassSupport (by simp) (by norm_num)
    (fun ℓ _ hℓ ↦ ?_) x
  rw [isRamifiedAtPrime_neg_two_left_iff_of_ne_two hℓ,
    isRamifiedAtPrime_two_left_iff_of_ne_two hℓ, Units.val_neg, padicValRat.neg]
  constructor
  · rintro ⟨⟨hv, h₁⟩, -, h₂⟩
    exact ⟨by omega, hv⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨hv, by omega⟩, hv, by omega⟩

/-- `R⁷_p` is the intersection of `ℤ_(ℓ)` over `ℓ ∈ P^[7](p)`, together with `ℤ_(2)` when both
`ℍ[ℚ,-1,-p]` and `ℍ[ℚ,-2,p]` ramify at `2`. -/
theorem mem_classSevenRing_iff (p : ℚˣ) (x : ℚ) :
    x ∈ classSevenRing p ↔
      (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ primeClassSupport 7 p → ‖(x : ℚ_[ℓ])‖ ≤ 1) ∧
        (IsRamifiedAtPrime (-1) (-p) 2 → IsRamifiedAtPrime (Units.mk0 (-2) (by norm_num)) p 2 →
          ‖(x : ℚ_[2])‖ ≤ 1) := by
  have hdef : classSevenRing p = semilocalTraceSet (((-1 : ℚˣ)) : ℚ) ((-p : ℚˣ) : ℚ) +
      semilocalTraceSet ((Units.mk0 (-2) (by norm_num) : ℚˣ) : ℚ) (p : ℚ) := by
    simp [classSevenRing]
  have hpos : 0 < ((-1 : ℚˣ) : ℚ) ∨ 0 < ((-p : ℚˣ) : ℚ) ∨
      0 < ((Units.mk0 (-2) (by norm_num) : ℚˣ) : ℚ) ∨ 0 < (p : ℚ) := by
    rcases lt_or_gt_of_ne p.ne_zero with h | h
    · exact Or.inr (Or.inl (by simpa using h))
    · exact Or.inr (Or.inr (Or.inr h))
  rw [hdef]
  refine mem_add_semilocalTraceSet_iff_primeClassSupport hpos (by norm_num) (fun ℓ _ hℓ ↦ ?_) x
  rw [isRamifiedAtPrime_neg_one_left_iff_of_ne_two hℓ,
    isRamifiedAtPrime_neg_two_left_iff_of_ne_two hℓ, Units.val_neg, padicValRat.neg]
  constructor
  · rintro ⟨⟨hv, h₁⟩, -, h₂⟩
    exact ⟨by omega, hv⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨hv, by omega⟩, hv, by omega⟩

/-- `R¹_{p,q}` is the intersection of `ℤ_(ℓ)` over the primes `ℓ` at which both `ℍ[ℚ,-2p,q]` and
`ℍ[ℚ,2p,q]` ramify. -/
theorem mem_classOneRing_iff (p q : ℚˣ) (x : ℚ) :
    x ∈ classOneRing p q ↔
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], IsRamifiedAtPrime (Units.mk0 (-2) (by norm_num) * p) q ℓ →
        IsRamifiedAtPrime (Units.mk0 2 two_ne_zero * p) q ℓ → ‖(x : ℚ_[ℓ])‖ ≤ 1 := by
  have hdef : classOneRing p q =
      semilocalTraceSet ((Units.mk0 (-2) (by norm_num) * p : ℚˣ) : ℚ) (q : ℚ) +
        semilocalTraceSet ((Units.mk0 2 two_ne_zero * p : ℚˣ) : ℚ) (q : ℚ) := by
    simp [classOneRing]
  rw [hdef]
  refine mem_add_semilocalTraceSet_rat_iff_of_pos _ _ _ _ ?_ x
  rcases lt_or_gt_of_ne p.ne_zero with h | h
  · exact Or.inl (by simp; linarith)
  · exact Or.inr (Or.inr (Or.inl (by simp; linarith)))

/-- If a unit `u` of `ℤ_2` has residue `k` modulo `8`, then `-u` has residue `-k`. -/
private theorem toZModPow_three_neg {u : ℤ_[2]ˣ} {k : ℤ}
    (hu : PadicInt.toZModPow 3 (u : ℤ_[2]) = k) :
    PadicInt.toZModPow 3 ((-u : ℤ_[2]ˣ) : ℤ_[2]) = ((-k : ℤ) : ZMod (2 ^ 3)) := by
  rw [Units.val_neg, map_neg, hu, Int.cast_neg]

/-- **Koenigsmann's Proposition 10, class `3`.** If `p ∈ 3 + 8 ℤ_(2)`, then `R³_p` is the
intersection of `ℤ_(ℓ)` over `ℓ ∈ P^[3](p)` (all of `ℚ` when `P^[3](p)` is empty). -/
theorem mem_classThreeRing_iff_of_eq_three_add_eight_mul {p : ℚ}
    (hp : ∃ z : ℤ_[2], (p : ℚ_[2]) = 3 + 8 * z) (x : ℚ) :
    x ∈ classThreeRing p ↔
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ primeClassSupport 3 p → ‖(x : ℚ_[ℓ])‖ ≤ 1 := by
  obtain ⟨u, hu, hres⟩ := PadicInt.exists_units_eq_of_eq_add_eight_mul (k := 3) (by decide)
    (by simpa using hp)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact PadicInt.coe_ne_zero.2 u.ne_zero (by simpa using hu.symm)
  have hram : ¬IsRamifiedAtPrime (-1) (-Units.mk0 p hp0) 2 := by
    rw [isRamifiedAtPrime_two_iff_of_eq_two_zpow_mul (α := 0) (β := 0) (u := -1) (v := -u)
      (by simp) (by simp [hu]), (serreEps_eq_zero_iff (-u)).2
      (by rw [toZModPow_three_neg hres]; decide)]
    simp
  have h := mem_classThreeRing_iff (Units.mk0 p hp0) x
  simp only [Units.val_mk0] at h
  simp [h, hram]

/-- **Koenigsmann's Proposition 10, class `5`.** If `p ∈ 5 + 8 ℤ_(2)`, then `R⁵_p` is the
intersection of `ℤ_(ℓ)` over `ℓ ∈ P^[5](p)` (all of `ℚ` when `P^[5](p)` is empty). -/
theorem mem_classFiveRing_iff_of_eq_five_add_eight_mul {p : ℚ}
    (hp : ∃ z : ℤ_[2], (p : ℚ_[2]) = 5 + 8 * z) (x : ℚ) :
    x ∈ classFiveRing p ↔
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ primeClassSupport 5 p → ‖(x : ℚ_[ℓ])‖ ≤ 1 := by
  obtain ⟨u, hu, hres⟩ := PadicInt.exists_units_eq_of_eq_add_eight_mul (k := 5) (by decide)
    (by simpa using hp)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact PadicInt.coe_ne_zero.2 u.ne_zero (by simpa using hu.symm)
  have hram : ¬IsRamifiedAtPrime (Units.mk0 (-2) (by norm_num)) (-Units.mk0 p hp0) 2 := by
    rw [isRamifiedAtPrime_two_iff_of_eq_two_zpow_mul (α := 1) (β := 0) (u := -1) (v := -u)
      (by simp) (by simp [hu]), (serreEps_eq_one_iff (-u)).2
      (by rw [toZModPow_three_neg hres]; decide),
      (serreOmega_eq_one_iff (-u)).2 (by rw [toZModPow_three_neg hres]; decide), serreEps_neg_one]
    simp only [mul_one, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
    decide
  have h := mem_classFiveRing_iff (Units.mk0 p hp0) x
  simp only [Units.val_mk0] at h
  simp [h, hram]

/-- **Koenigsmann's Proposition 10, class `7`.** If `p ∈ 7 + 8 ℤ_(2)`, then `R⁷_p` is the
intersection of `ℤ_(ℓ)` over `ℓ ∈ P^[7](p)` (all of `ℚ` when `P^[7](p)` is empty). -/
theorem mem_classSevenRing_iff_of_eq_seven_add_eight_mul {p : ℚ}
    (hp : ∃ z : ℤ_[2], (p : ℚ_[2]) = 7 + 8 * z) (x : ℚ) :
    x ∈ classSevenRing p ↔
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ primeClassSupport 7 p → ‖(x : ℚ_[ℓ])‖ ≤ 1 := by
  obtain ⟨u, hu, hres⟩ := PadicInt.exists_units_eq_of_eq_add_eight_mul (k := 7) (by decide)
    (by simpa using hp)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact PadicInt.coe_ne_zero.2 u.ne_zero (by simpa using hu.symm)
  have hram : ¬IsRamifiedAtPrime (-1) (-Units.mk0 p hp0) 2 := by
    rw [isRamifiedAtPrime_two_iff_of_eq_two_zpow_mul (α := 0) (β := 0) (u := -1) (v := -u)
      (by simp) (by simp [hu]), (serreEps_eq_zero_iff (-u)).2
      (by rw [toZModPow_three_neg hres]; decide)]
    simp
  have h := mem_classSevenRing_iff (Units.mk0 p hp0) x
  simp only [Units.val_mk0] at h
  simp [h, hram]

/-- If `q ∈ 3 + 4 ℤ_(2)`, then `ℍ[ℚ,-2p,q]` and `ℍ[ℚ,2p,q]` do not both ramify at `2`: the product
of their Hilbert symbols over `ℚ_2` is `(-4p², q) = (-1, q) = -1`. -/
private theorem not_isRamifiedAtPrime_two_and_isRamifiedAtPrime_two (p : ℚˣ) {q : ℚˣ}
    (hq : ∃ z : ℤ_[2], ((q : ℚ) : ℚ_[2]) = 3 + 4 * z) :
    ¬(IsRamifiedAtPrime (Units.mk0 (-2) (by norm_num) * p) q 2 ∧
      IsRamifiedAtPrime (Units.mk0 2 two_ne_zero * p) q 2) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨z, hz⟩ := hq
  rw [isRamifiedAtPrime_def] at h₁ h₂
  let φ : ℚˣ →* ℚ_[2]ˣ := Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom
  have hprod : φ (Units.mk0 (-2) (by norm_num) * p) * φ (Units.mk0 2 two_ne_zero * p) =
      -1 * φ (Units.mk0 2 two_ne_zero * p) ^ 2 := by
    ext
    simp [φ]
    ring
  have hw : (((-1 + 4 * (z + 1) : ℤ_[2])) : ℚ_[2]) = 3 + 4 * (z : ℚ_[2]) := by
    trans -1 + 4 * ((z : ℚ_[2]) + 1)
    · norm_cast
    · ring
  have hneg : hilbertSymbol (-1) (φ q) = -1 :=
    hilbertSymbol_neg_one_padicTwo_of_eq_neg_one_add_four_mul (w := z + 1) (by
      rw [hw, ← hz]
      simp [φ])
  have h := hilbertSymbol_mul_left two_ne_zero (φ q) (φ (Units.mk0 (-2) (by norm_num) * p))
    (φ (Units.mk0 2 two_ne_zero * p))
  rw [hprod, hilbertSymbol_mul_sq_left, hneg, h₁, h₂] at h
  exact absurd h (by decide)

/-- **Koenigsmann's Proposition 10, class `1`.** If `q ∈ 3 + 4 ℤ_(2)`, then `2` is not a common
ramification prime of `ℍ[ℚ,-2p,q]` and `ℍ[ℚ,2p,q]`, so `R¹_{p,q}` is the intersection of `ℤ_(ℓ)`
over `ℓ ∈ P(p, q)` (all of `ℚ` when `P(p, q)` is empty). This covers Koenigsmann's guards
`p ∈ 1 + 8 ℤ_(2)` and `q ∈ 3 + 8 ℤ_(2)`; the guard on `p` is not needed for it. -/
theorem mem_classOneRing_iff_of_eq_three_add_four_mul (p : ℚˣ) {q : ℚˣ}
    (hq : ∃ z : ℤ_[2], ((q : ℚ) : ℚ_[2]) = 3 + 4 * z) (x : ℚ) :
    x ∈ classOneRing p q ↔
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ classOneSupport p q → ‖(x : ℚ_[ℓ])‖ ≤ 1 := by
  rw [mem_classOneRing_iff]
  refine ⟨fun h ℓ _ hℓ ↦ ?_, fun h ℓ _ h₁ h₂ ↦ ?_⟩
  · obtain ⟨-, h₁, h₂⟩ := mem_classOneSupport.1 hℓ
    exact h ℓ h₁ h₂
  · rcases eq_or_ne ℓ 2 with rfl | hℓ
    · exact absurd ⟨h₁, h₂⟩ (not_isRamifiedAtPrime_two_and_isRamifiedAtPrime_two p hq)
    · exact h ℓ (mem_classOneSupport.2 ⟨hℓ, h₁, h₂⟩)

/-! ### Empty supports and singleton supports -/

/-- If `p ∈ 3 + 8 ℤ_(2)` and `P^[3](p)` is empty, then `R³_p = ℚ`. -/
theorem classThreeRing_eq_univ_of_primeClassSupport_eq_empty {p : ℚ}
    (hp : ∃ z : ℤ_[2], (p : ℚ_[2]) = 3 + 8 * z) (h : primeClassSupport 3 p = ∅) :
    classThreeRing p = Set.univ := by
  ext x
  simp [mem_classThreeRing_iff_of_eq_three_add_eight_mul hp, h]

/-- If `p ∈ 5 + 8 ℤ_(2)` and `P^[5](p)` is empty, then `R⁵_p = ℚ`. -/
theorem classFiveRing_eq_univ_of_primeClassSupport_eq_empty {p : ℚ}
    (hp : ∃ z : ℤ_[2], (p : ℚ_[2]) = 5 + 8 * z) (h : primeClassSupport 5 p = ∅) :
    classFiveRing p = Set.univ := by
  ext x
  simp [mem_classFiveRing_iff_of_eq_five_add_eight_mul hp, h]

/-- If `p ∈ 7 + 8 ℤ_(2)` and `P^[7](p)` is empty, then `R⁷_p = ℚ`. -/
theorem classSevenRing_eq_univ_of_primeClassSupport_eq_empty {p : ℚ}
    (hp : ∃ z : ℤ_[2], (p : ℚ_[2]) = 7 + 8 * z) (h : primeClassSupport 7 p = ∅) :
    classSevenRing p = Set.univ := by
  ext x
  simp [mem_classSevenRing_iff_of_eq_seven_add_eight_mul hp, h]

/-- If `q ∈ 3 + 4 ℤ_(2)` and `P(p, q)` is empty, then `R¹_{p,q} = ℚ`. -/
theorem classOneRing_eq_univ_of_classOneSupport_eq_empty (p : ℚˣ) {q : ℚˣ}
    (hq : ∃ z : ℤ_[2], ((q : ℚ) : ℚ_[2]) = 3 + 4 * z) (h : classOneSupport p q = ∅) :
    classOneRing p q = Set.univ := by
  ext x
  simp [mem_classOneRing_iff_of_eq_three_add_four_mul p hq, h]

/-- The intersection of `ℤ_(ℓ)` over the singleton support `{p}` is `ℤ_(p)`. -/
private theorem forall_mem_singleton_iff (p : ℕ) [Fact p.Prime] (x : ℚ) :
    (∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∈ ({p} : Finset ℕ) → ‖(x : ℚ_[ℓ])‖ ≤ 1) ↔
      ‖(x : ℚ_[p])‖ ≤ 1 := by
  refine ⟨fun h ↦ h p (Finset.mem_singleton_self p), fun h ℓ _ hℓ ↦ ?_⟩
  obtain rfl := Finset.mem_singleton.1 hℓ
  exact h

/-- For a prime `p ≡ 3 (mod 8)`, `R³_p = ℤ_(p)`. -/
theorem mem_classThreeRing_natCast_iff {p : ℕ} [Fact p.Prime] (hp : p % 8 = 3) (x : ℚ) :
    x ∈ classThreeRing p ↔ ‖(x : ℚ_[p])‖ ≤ 1 := by
  have hsupp := primeClassSupport_natCast (Fact.out : p.Prime)
  rw [hp] at hsupp
  rw [mem_classThreeRing_iff_of_eq_three_add_eight_mul
    (by simpa [hp] using PadicInt.exists_natCast_eq_mod_add_mul (p := 2) p 8), hsupp,
    forall_mem_singleton_iff]

/-- For a prime `p ≡ 5 (mod 8)`, `R⁵_p = ℤ_(p)`. -/
theorem mem_classFiveRing_natCast_iff {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) (x : ℚ) :
    x ∈ classFiveRing p ↔ ‖(x : ℚ_[p])‖ ≤ 1 := by
  have hsupp := primeClassSupport_natCast (Fact.out : p.Prime)
  rw [hp] at hsupp
  rw [mem_classFiveRing_iff_of_eq_five_add_eight_mul
    (by simpa [hp] using PadicInt.exists_natCast_eq_mod_add_mul (p := 2) p 8), hsupp,
    forall_mem_singleton_iff]

/-- For a prime `p ≡ 7 (mod 8)`, `R⁷_p = ℤ_(p)`. -/
theorem mem_classSevenRing_natCast_iff {p : ℕ} [Fact p.Prime] (hp : p % 8 = 7) (x : ℚ) :
    x ∈ classSevenRing p ↔ ‖(x : ℚ_[p])‖ ≤ 1 := by
  have hsupp := primeClassSupport_natCast (Fact.out : p.Prime)
  rw [hp] at hsupp
  rw [mem_classSevenRing_iff_of_eq_seven_add_eight_mul
    (by simpa [hp] using PadicInt.exists_natCast_eq_mod_add_mul (p := 2) p 8), hsupp,
    forall_mem_singleton_iff]

/-! ### Examples showing the role of the guards -/

/-- `R³_5 = ℤ_(2)`: `P^[3](5)` is empty, but `5 ∉ 3 + 8 ℤ_(2)` and both `ℍ[ℚ,-1,-5]` and
`ℍ[ℚ,2,-5]` ramify at `2`, so the dyadic condition survives. -/
theorem mem_classThreeRing_five_iff (x : ℚ) : x ∈ classThreeRing 5 ↔ ‖(x : ℚ_[2])‖ ≤ 1 := by
  have h := mem_classThreeRing_iff (Units.mk0 5 (by norm_num)) x
  simp only [Units.val_mk0] at h
  have hsupp : primeClassSupport 3 (5 : ℚ) = ∅ := by
    ext ℓ
    simp only [Finset.notMem_empty, iff_false, mem_primeClassSupport]
    rintro ⟨hℓ, h3, hv⟩
    have := Fact.mk hℓ
    have h5 := padicValRat.eq_of_odd_natCast (q := 5) Nat.prime_five (by exact_mod_cast hv)
    omega
  have h₁ : IsRamifiedAtPrime (-1) (-Units.mk0 5 (by norm_num)) 2 := by
    rw [isRamifiedAtPrime_two_iff (α := 0) (β := 0) (m := -1) (n := -5) (by decide) (by decide)
      (by simp) (by simp)]
    decide
  have h₂ : IsRamifiedAtPrime (Units.mk0 2 two_ne_zero) (-Units.mk0 5 (by norm_num)) 2 := by
    rw [isRamifiedAtPrime_two_iff (α := 1) (β := 0) (m := 1) (n := -5) (by decide) (by decide)
      (by simp) (by simp)]
    decide
  simp [h, hsupp, h₁, h₂]

/-- `P(1, 3)` is empty: the only odd prime at which `ℍ[ℚ,2,3]` ramifies is `3`, where `ℍ[ℚ,-2,3]`
splits. -/
theorem classOneSupport_one_three : classOneSupport 1 (Units.mk0 3 (by norm_num)) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun ℓ hℓ ↦ ?_
  have := Fact.mk (prime_of_mem_classOneSupport hℓ)
  obtain ⟨hℓ2, h₁, h₂⟩ := mem_classOneSupport.1 hℓ
  rw [mul_one, isRamifiedAtPrime_neg_two_left_iff_of_ne_two hℓ2] at h₁
  rw [mul_one, isRamifiedAtPrime_two_left_iff_of_ne_two hℓ2] at h₂
  have h3 := padicValRat.eq_of_odd_natCast (q := 3) Nat.prime_three (by simpa using h₁.1)
  omega

/-- `R¹_{1,3} = ℚ`, since `P(1, 3)` is empty. -/
theorem classOneRing_one_three : classOneRing 1 3 = Set.univ := by
  simpa using classOneRing_eq_univ_of_classOneSupport_eq_empty 1 (q := Units.mk0 3 (by norm_num))
    ⟨0, by simp⟩ classOneSupport_one_three

end TauCeti

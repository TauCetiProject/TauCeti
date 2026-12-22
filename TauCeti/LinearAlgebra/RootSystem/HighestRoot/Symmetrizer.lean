/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer

import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Indivisible
import TauCeti.LinearAlgebra.RootSystem.InvariantSubmodule

/-!
# Symmetrizers of an irreducible root pairing and its highest root

Let `P` be a finite irreducible crystallographic root pairing over a domain of characteristic zero,
with a base, highest root `θ`, highest short root `θ_s` and lacing number `m`
(`RootPairing.Base.lacingNumber`). Such a pairing is reduced (`RootPairing.Base.isReduced`). This
file proves that a symmetrizer `d` of `P` (`RootPairing.IsSymmetrizer`) satisfies
`d_(θ_s) ≤ d_β ≤ d_θ` for every root `β`, that it takes no values other than `d_(θ_s)` and `d_θ`,
and that `d_θ = m d_(θ_s)` with `m ∈ {1, 2, 3}`. In particular, if `d` takes the value `1`, then
every `d_β` is `1` or `m`.

The possible ratios of two values of `d`, and the statement that there are at most two values, adapt
Mathlib's `RootPairing.InvariantForm.apply_eq_or_aux`, `RootPairing.InvariantForm.apply_eq_or` and
`RootPairing.InvariantForm.exists_apply_eq_or` from the root lengths of an invariant form to
symmetrizers.

## Main results

* `RootPairing.IsSymmetrizer.apply_eq_apply_highestShortRoot_or_eq_apply_highestRoot`: `d_β` is
  `d_(θ_s)` or `d_θ`.
* `RootPairing.IsSymmetrizer.apply_highestRoot`: `d_θ = m d_(θ_s)`.
* `RootPairing.Base.lacingNumber_eq_one_or_two_or_three`: `m ∈ {1, 2, 3}`.
* `RootPairing.Base.rootLength_highestShortRoot_le_rootLength`: the highest short root is short.
* `RootPairing.IsSymmetrizer.coprime_of_not_lacingNumber_dvd`,
  `RootPairing.IsSymmetrizer.dvd_of_lacingNumber_dvd`: if `d` takes the value `1`, then every `d_β`
  is prime to `ℓ` when `m ∤ ℓ`, and divides `ℓ` when `m ∣ ℓ`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.4, Proposition 12, and §1.8.
* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2.
-/

public section

open TauCeti

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsIrreducible]

namespace IsSymmetrizer

variable [P.IsCrystallographic] {d : ι → ℕ} [IsDomain R] [Finite ι]

/-- Two values of a symmetrizer of a finite reduced irreducible root pairing have ratio `1`, `2` or
`3`, in one order or the other. This adapts Mathlib's `RootPairing.InvariantForm.apply_eq_or` and
`RootPairing.InvariantForm.apply_eq_or_aux` from the root lengths of an invariant form to
symmetrizers. -/
private theorem ratio [P.IsReduced] (hd : P.IsSymmetrizer d) (i j : ι) :
    d i = d j ∨ d i = 2 * d j ∨ d i = 3 * d j ∨ d j = 2 * d i ∨ d j = 3 * d i := by
  obtain ⟨k, hk, h⟩ := exists_apply_eq_and_pairingIn_ne_zero hd.apply_reflectionPerm i j
  rw [← hk]
  have h₁ := hd.mul_pairingIn i k
  have h₂ := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₂
  rcases h₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | h₂ <;>
    rw [h₂.1, h₂.2] at h₁ <;> omega

section Base

variable [Nonempty ι] (hd : P.IsSymmetrizer d) (b : P.Base)
include hd

/-- A symmetrizer is largest at the highest root. -/
theorem apply_le_apply_highestRoot (i : ι) : d i ≤ d b.highestRoot := by
  have := b.isReduced
  have := Fintype.ofFinite ι
  let B := P.posRootForm ℤ
  have h := hd.mul_rootLength_eq_mul_rootLength B i b.highestRoot
  have hle := mul_le_mul_of_nonneg_left (b.rootLength_le_rootLength_highestRoot B i)
    (Int.natCast_nonneg (d b.highestRoot))
  exact_mod_cast le_of_mul_le_mul_right (h.trans_le hle) (B.rootLength_pos b.highestRoot)

/-- A symmetrizer is smallest at the highest short root. -/
theorem apply_highestShortRoot_le (i : ι) : d b.highestShortRoot ≤ d i := by
  have := Fintype.ofFinite ι
  have := b.flip.isReduced
  let B := P.flip.posRootForm ℤ
  have h := hd.mul_eq_mul_of_flip B.isSymmetrizer b.highestShortRoot i
  have hle := Int.toNat_le_toNat (b.flip.rootLength_le_rootLength_highestRoot B i)
  rw [← b.highestShortRoot_def] at hle
  exact Nat.le_of_mul_le_mul_right (h.trans_le (Nat.mul_le_mul_left _ hle))
    (B.isSymmetrizer.pos b.highestShortRoot)

/-- **A symmetrizer of a finite irreducible root pairing with a base takes at most two values**,
those at the highest short root and at the highest root. For the root lengths of an invariant form,
Mathlib's `RootPairing.InvariantForm.exists_apply_eq_or` gives two roots whose lengths are the only
ones; here the two roots are identified. -/
theorem apply_eq_apply_highestShortRoot_or_eq_apply_highestRoot (i : ι) :
    d i = d b.highestShortRoot ∨ d i = d b.highestRoot := by
  have := b.isReduced
  have h₁ := hd.ratio i b.highestShortRoot
  have h₂ := hd.ratio i b.highestRoot
  have h₃ := hd.ratio b.highestRoot b.highestShortRoot
  have h₄ := hd.apply_highestShortRoot_le b i
  have h₅ := hd.apply_le_apply_highestRoot b i
  have h₆ := hd.pos b.highestShortRoot
  omega

private theorem exists_lacingNumber_eq [Fintype ι] :
    ∃ m : ℕ, (m = 1 ∨ m = 2 ∨ m = 3) ∧ d b.highestRoot = m * d b.highestShortRoot ∧
      b.lacingNumber = m := by
  have := b.isReduced
  have h₁ := hd.ratio b.highestRoot b.highestShortRoot
  have h₂ := hd.apply_highestShortRoot_le b b.highestRoot
  have h₃ := hd.pos b.highestShortRoot
  obtain ⟨m, hm, h⟩ : ∃ m : ℕ, (m = 1 ∨ m = 2 ∨ m = 3) ∧
      d b.highestRoot = m * d b.highestShortRoot := by
    rcases h₁ with h | h | h | h | h
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, h⟩
    · exact ⟨3, by omega, h⟩
    · omega
    · omega
  refine ⟨m, hm, h, ?_⟩
  let B := P.posRootForm ℤ
  -- the lengths of `θ` and `θ_s` have the same ratio as the values of `d`
  have hB := hd.mul_rootLength_eq_mul_rootLength B b.highestRoot b.highestShortRoot
  rw [h, Nat.cast_mul, mul_comm (m : ℤ), mul_assoc] at hB
  rw [b.lacingNumber_def, ← mul_left_cancel₀ (Int.natCast_ne_zero.mpr h₃.ne') hB,
    Int.mul_ediv_cancel _ (B.rootLength_pos _).ne']

/-- **The value of a symmetrizer at the highest root is the lacing number times its value at the
highest short root.** -/
theorem apply_highestRoot [Fintype ι] :
    (d b.highestRoot : ℤ) = b.lacingNumber * d b.highestShortRoot := by
  obtain ⟨m, -, h, hm⟩ := hd.exists_lacingNumber_eq b
  rw [hm, h, Nat.cast_mul]

/-- A symmetrizer that takes the value `1` is `1` at the highest short root. -/
theorem apply_highestShortRoot_eq_one (h : ∃ i, d i = 1) : d b.highestShortRoot = 1 := by
  obtain ⟨i, hi⟩ := h
  exact le_antisymm (hi ▸ hd.apply_highestShortRoot_le b i) (hd.pos _)

/-- **A symmetrizer that takes the value `1` has no values other than `1` and the lacing
number.** -/
theorem apply_eq_one_or_eq_lacingNumber [Fintype ι] (h : ∃ i, d i = 1) (i : ι) :
    d i = 1 ∨ (d i : ℤ) = b.lacingNumber := by
  have h₁ := hd.apply_highestShortRoot_eq_one b h
  refine (hd.apply_eq_apply_highestShortRoot_or_eq_apply_highestRoot b i).imp (·.trans h₁)
    fun hi ↦ ?_
  rw [hi, hd.apply_highestRoot, h₁, Nat.cast_one, mul_one]

end Base

end IsSymmetrizer

variable [IsDomain R] [P.IsCrystallographic] [Finite ι] [Nonempty ι]

/-- **The lacing number is `1`, `2` or `3`.** -/
theorem Base.lacingNumber_eq_one_or_two_or_three [Fintype ι] (b : P.Base) :
    b.lacingNumber = 1 ∨ b.lacingNumber = 2 ∨ b.lacingNumber = 3 := by
  obtain ⟨m, hm, -, h⟩ := (P.posRootForm ℤ).isSymmetrizer.exists_lacingNumber_eq b
  omega

/-- **The highest short root is short**: no root is shorter, for any root-positive form. -/
theorem Base.rootLength_highestShortRoot_le_rootLength {S : Type*} [CommRing S] [LinearOrder S]
    [IsStrictOrderedRing S] [Algebra S R] [FaithfulSMul S R] [Module S M] [IsScalarTower S R M]
    [P.IsValuedIn S] (b : P.Base) (B : P.RootPositiveForm S) (i : ι) :
    B.rootLength b.highestShortRoot ≤ B.rootLength i := by
  have := Fintype.ofFinite ι
  have hd := (P.posRootForm ℤ).isSymmetrizer
  have h := hd.mul_rootLength_eq_mul_rootLength B i b.highestShortRoot
  have hle := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := S).mpr (hd.apply_highestShortRoot_le b i))
    (B.rootLength_pos i).le
  exact le_of_mul_le_mul_left (h.trans_le hle) (Nat.cast_pos.mpr (hd.pos i))

namespace IsSymmetrizer

variable {d : ι → ℕ} [Fintype ι] (hd : P.IsSymmetrizer d) (b : P.Base) (h : ∃ i, d i = 1) {ℓ : ℕ}
include hd h

/-- If the lacing number does not divide `ℓ`, then `ℓ` is prime to every value of a symmetrizer that
takes the value `1`. -/
theorem coprime_of_not_lacingNumber_dvd (hℓ : ¬ b.lacingNumber ∣ ℓ) (i : ι) :
    ℓ.Coprime (d i) := by
  rcases hd.apply_eq_one_or_eq_lacingNumber b h i with hi | hi
  · rw [hi]
    exact ℓ.coprime_one_right
  · rw [← hi, Int.natCast_dvd_natCast] at hℓ
    have hp : d i = 1 ∨ (d i).Prime := by
      rcases b.lacingNumber_eq_one_or_two_or_three with hm | hm | hm <;> rw [hm] at hi
      · exact .inl (by exact_mod_cast hi)
      · exact .inr ((by exact_mod_cast hi : d i = 2) ▸ Nat.prime_two)
      · exact .inr ((by exact_mod_cast hi : d i = 3) ▸ Nat.prime_three)
    rcases hp with hp | hp
    · exact absurd (hp ▸ one_dvd ℓ) hℓ
    · exact (hp.coprime_iff_not_dvd.mpr hℓ).symm

/-- If the lacing number divides `ℓ`, then so does every value of a symmetrizer that takes the
value `1`. -/
theorem dvd_of_lacingNumber_dvd (hℓ : b.lacingNumber ∣ ℓ) (i : ι) : d i ∣ ℓ := by
  rcases hd.apply_eq_one_or_eq_lacingNumber b h i with hi | hi
  · exact hi ▸ one_dvd ℓ
  · exact Int.natCast_dvd_natCast.mp (hi ▸ hℓ)

end IsSymmetrizer

end RootPairing

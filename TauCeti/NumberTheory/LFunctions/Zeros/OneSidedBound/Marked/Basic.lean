/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimeOrder
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SmallNonsplitPrimes
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

/-!
# Exceptional primes and marked sets of induced primes

Let `D` be admissible data with chain length `m = 2 ^ D.e`, and let `p` be a prime. The number
`𝔯(p)` is the least `r` with `m ≤ p ^ r`, and `o₀(p)` is the order of the class of the label
`u(-p)` modulo `q₀`. The prime `p` is *exceptional* if it is inert in `K`, is not `±1` modulo
`m`, and `o₀(p)` is odd and at most `𝔯(p)`.

Fix a `p`-adic embedding `ι` of `ℂ`. Every cyclotomic label `σ` induces a prime `w_σ` of the host
above `p` (`TauCeti.OneSidedBound.Parameters.hostPadicPrime`). A finite set `Λ` of primes of the
host is *marked* if `p` is exceptional and small nonsplit, `Λ` meets no conjugate of its members,
and every member of `Λ` is induced by an a-place; it is a *full mark* if moreover it contains
`w_τ` or its conjugate for every a-place `τ`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.ceilLogLifts`: `𝔯(p) = ⌈log_p m⌉`.
* `TauCeti.OneSidedBound.AdmissibleData.o₀`: the order of `u(-p)` modulo `q₀`.
* `TauCeti.OneSidedBound.AdmissibleData.IsSmallNonsplit`: `p < x₁` and `χ_K(p) ≠ 1`.
* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional`: the exceptional primes.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked`,
  `TauCeti.OneSidedBound.AdmissibleData.IsFullMark`: marked sets and full marks.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.ceilLogLifts_le_iff`: `𝔯(p) ≤ r ↔ m ≤ p ^ r`.
* `TauCeti.OneSidedBound.AdmissibleData.o₀_eq_orderOf_unitOrOne`: `o₀(p)` does not depend on
  the level of the tower.
* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional.two_pow_dvd_orderOf_neg_pow_o₀`: at an
  exceptional prime, `2 ^ D.e` divides the order of `(-p) ^ o₀(p)` modulo `q₁`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.card_le`: a marked set has at most
  `towerDeg (22 * D.e)` members.
* `TauCeti.OneSidedBound.AdmissibleData.IsFullMark.card_image_hostPadicPrime_le`: the primes
  induced by the a-places number at most twice the members of a full mark.

## References

* TauCetiRoadmap, ShortGRH/CompositeThetaLiftsAndShortForms, §2.1 (d) (small non-split primes),
  (e) (`𝔯`, `o₀`), (f) (exceptional primes), and §2.4 (a), (b).
* The definitions follow the formal proof in the folder `grh/src` of
  <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic, PBC)
  at commit `72fead102f663d5c7a407964a13dc0cf9d977207`:
  `New.Data.IsSmallNonsplit`, `New.Data.ceilLogLifts`, `New.Data.o₀` and
  `New.Data.IsExceptional` in `New/UpperBound/Size/ShortColumns.lean`, and
  `New.Data.IsMarked` and `New.Data.IsFullMark` in
  `New/UpperBound/Divisibility/MarkedPrimes.lean`. The induced prime `New.Data.inducedPlace` of
  §2.4 (a) is `TauCeti.OneSidedBound.Parameters.hostPadicPrime` at level `22 * D.e`.
-/

public noncomputable section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

/-! ### Exceptional primes -/

/-- The number `𝔯(p)`: the least `r` with `2 ^ D.e ≤ p ^ r`. -/
def ceilLogLifts (p : ℕ) : ℕ := Nat.clog p (2 ^ D.e)

/-- `𝔯(p)` is the ceiling logarithm of the chain length to base `p`. -/
theorem ceilLogLifts_def (p : ℕ) : D.ceilLogLifts p = Nat.clog p (2 ^ D.e) := (rfl)

/-- For `p > 1`, `𝔯(p) ≤ r` exactly when the chain length is at most `p ^ r`. -/
theorem ceilLogLifts_le_iff {p r : ℕ} (hp : 1 < p) :
    D.ceilLogLifts p ≤ r ↔ 2 ^ D.e ≤ p ^ r :=
  Nat.clog_le_iff_le_pow hp

/-- The number `o₀(p)`: the order of the base class of the label of `-p`. -/
def o₀ (p : ℕ) : ℕ :=
  orderOf (ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) (P.placeOfInt (22 * D.e) (-(p : ℤ))))

/-- `o₀(p)` is the order of the reduction modulo `q₀` of the label of `-p`. -/
theorem o₀_def (p : ℕ) : D.o₀ p =
    orderOf (ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) (P.placeOfInt (22 * D.e) (-(p : ℤ)))) :=
  (rfl)

/-- `o₀(p)` is the order of `-p` in `(ℤ/q₀)ˣ`, with the identity for `p` not prime to `q₀`. -/
theorem o₀_eq_orderOf_unitOrOne (p : ℕ) :
    D.o₀ p = orderOf (Units.unitOrOne ((-p : ℤ) : ZMod P.q₀)) := by
  rw [o₀_def, P.unitsMap_placeOfInt]

/-- `p` is *small nonsplit*: below the second cutoff and not split in the quadratic base. -/
def IsSmallNonsplit (p : ℕ) : Prop := p < D.x₁ ∧ legendreSym P.d p ≠ 1

/-- Unfold the small nonsplit condition. -/
theorem isSmallNonsplit_iff (p : ℕ) :
    D.IsSmallNonsplit p ↔ p < D.x₁ ∧ legendreSym P.d p ≠ 1 := Iff.rfl

/-- For a prime, being small nonsplit is membership in `smallNonsplitPrimes P.d D.x₁`. -/
theorem isSmallNonsplit_iff_mem_smallNonsplitPrimes {p : ℕ} (hp : p.Prime) :
    D.IsSmallNonsplit p ↔ (⟨p, hp⟩ : Nat.Primes) ∈ smallNonsplitPrimes P.d D.x₁ :=
  (D.isSmallNonsplit_iff p).trans (mem_smallNonsplitPrimes (p := ⟨p, hp⟩)).symm

/-- `p` is *exceptional*: inert in the quadratic base, neither `1` nor `-1` modulo the chain
length `2 ^ D.e`, and `o₀(p)` is odd and at most `𝔯(p)`. -/
structure IsExceptional (p : ℕ) : Prop where
  /-- `p` is inert in the quadratic base. -/
  legendreSym_eq_neg_one : legendreSym P.d p = -1
  /-- `p` is not `1` modulo the chain length. -/
  not_dvd_sub_one : ¬ 2 ^ D.e ∣ p - 1
  /-- `p` is not `-1` modulo the chain length. -/
  not_dvd_add_one : ¬ 2 ^ D.e ∣ p + 1
  /-- The order `o₀(p)` is odd. -/
  odd_o₀ : Odd (D.o₀ p)
  /-- The order `o₀(p)` is at most `𝔯(p)`. -/
  o₀_le_ceilLogLifts : D.o₀ p ≤ D.ceilLogLifts p

/-- An exceptional prime does not split in the quadratic base. -/
theorem IsExceptional.legendreSym_ne_one {D : AdmissibleData P vacuumBound x} {p : ℕ}
    (h : D.IsExceptional p) : legendreSym P.d p ≠ 1 := by
  rw [h.legendreSym_eq_neg_one]
  decide

/-- At an exceptional prime the chain length `2 ^ D.e` divides the order of `(-p) ^ o₀(p)` modulo
`q₁` at level `22 * D.e`: `p` is not `±1` modulo `2 ^ D.e` and `o₀(p)` is odd. -/
theorem IsExceptional.two_pow_dvd_orderOf_neg_pow_o₀ {D : AdmissibleData P vacuumBound x}
    {p : ℕ} (h : D.IsExceptional p) :
    2 ^ D.e ∣ orderOf ((-(p : ZMod (P.q₁ (22 * D.e)))) ^ D.o₀ p) :=
  P.two_pow_dvd_orderOf_neg_natCast_pow_q₁ h.not_dvd_sub_one h.not_dvd_add_one h.odd_o₀

/-! ### Marked sets -/

variable {F : Type*} [NormedDivisionRing F]

/-- A finite set `Λ` of primes of the host is *marked* at `p` and `ι` if `p` is exceptional and
small nonsplit, no conjugate of a member of `Λ` lies in `Λ`, and every member of `Λ` is the prime
induced at `ι` by an a-place. -/
structure IsMarked (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) : Prop where
  /-- `p` is exceptional. -/
  isExceptional : D.IsExceptional p
  /-- `p` is small nonsplit. -/
  isSmallNonsplit : D.IsSmallNonsplit p
  /-- `Λ` is disjoint from its set of conjugates. -/
  conjPlace_notMem : ∀ l ∈ Λ, l.conjPlace ∉ Λ
  /-- Every member of `Λ` is induced by an a-place. -/
  exists_mem_aPlaces : ∀ l ∈ Λ, ∃ τ ∈ D.aPlaces, P.hostPadicPrime (22 * D.e) p ι τ = l

/-- A marked set has at most as many members as there are a-places, since every member is
induced by one. -/
theorem IsMarked.card_le_card_aPlaces {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    (h : D.IsMarked p ι Λ) : Λ.card ≤ D.aPlaces.card := by
  classical
  calc Λ.card ≤ (D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι)).card :=
        Finset.card_le_card fun l hl ↦ by
          obtain ⟨τ, hτ, rfl⟩ := h.exists_mem_aPlaces l hl
          exact Finset.mem_image_of_mem _ hτ
    _ ≤ D.aPlaces.card := Finset.card_image_le

/-- A marked set has at most `towerDeg (22 * D.e)` members, the number of a-places. -/
theorem IsMarked.card_le {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    (h : D.IsMarked p ι Λ) : Λ.card ≤ towerDeg (22 * D.e) :=
  D.card_aPlaces ▸ h.card_le_card_aPlaces

/-- A *full mark*: a marked set containing, for every a-place `τ`, the prime `w_τ` induced by
`τ` or its conjugate. -/
structure IsFullMark (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) : Prop extends D.IsMarked p ι Λ where
  /-- Every a-place induces a member of `Λ` or the conjugate of a member of `Λ`. -/
  mem_or_conjPlace_mem : ∀ τ ∈ D.aPlaces, P.hostPadicPrime (22 * D.e) p ι τ ∈ Λ ∨
    (P.hostPadicPrime (22 * D.e) p ι τ).conjPlace ∈ Λ

/-- The primes induced by the a-places number at most twice the members of a full mark: each
lies in `Λ` or is the conjugate of a member of `Λ`. -/
theorem IsFullMark.card_image_hostPadicPrime_le {D : AdmissibleData P vacuumBound x} {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    [DecidableEq (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))] (h : D.IsFullMark p ι Λ) :
    (D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι)).card ≤ 2 * Λ.card := by
  have hsub : D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι) ⊆
      Λ ∪ Λ.image HeightOneSpectrum.conjPlace := by
    intro w hw
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hw
    rcases h.mem_or_conjPlace_mem τ hτ with hmem | hconj
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hconj,
        HeightOneSpectrum.conjPlace_conjPlace _⟩)
  calc _ ≤ (Λ ∪ Λ.image HeightOneSpectrum.conjPlace).card := Finset.card_le_card hsub
    _ ≤ Λ.card + (Λ.image HeightOneSpectrum.conjPlace).card := Finset.card_union_le _ _
    _ ≤ Λ.card + Λ.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * Λ.card := (two_mul _).symm

end TauCeti.OneSidedBound.AdmissibleData

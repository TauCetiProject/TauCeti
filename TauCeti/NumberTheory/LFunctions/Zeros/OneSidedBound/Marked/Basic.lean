/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SmallNonsplitPrimes
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

import TauCeti.Data.Finset.Image
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Uniformizer
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Marked sets of induced primes

Let `D` be admissible data and `p` a prime. Fix a `p`-adic embedding `ι` of `ℂ`. Every
cyclotomic label `σ` induces a prime `w_σ` of the host above `p`
(`TauCeti.OneSidedBound.Parameters.hostPadicPrime`). A finite set `Λ` of primes of the host is
*marked* if `p` is exceptional (`TauCeti.OneSidedBound.AdmissibleData.IsExceptional`) and lies in
`smallNonsplitPrimes P.d D.x₁`, `Λ` meets no conjugate of its members, and every member of `Λ`
is induced by an a-place; it is a *full mark* if moreover it contains `w_τ` or its conjugate for
every a-place `τ`.

A marked set selects, among the primes above `p` induced by the a-places, one prime from each
conjugate pair. The scaled Hecke operators of the marked-prime estimates are indexed by the
members of `Λ`, so their number is at most the number of a-places. A full mark selects a prime
from every such pair, so the induced primes number at most twice the members of `Λ`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.IsMarked`,
  `TauCeti.OneSidedBound.AdmissibleData.IsFullMark`: marked sets and full marks.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.subset_image`: a marked set lies in the set of
  primes induced by the a-places.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.conjPlace_ne`: the members of a marked set are
  split.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.natCast_mem_asIdeal`: every prime of a marked set
  at `p` contains `p`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.irreducible_natCast_adicCompletionIntegers`: `p`
  is a uniformizer at every prime of a marked set at `p`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.card_le`: a marked set has at most
  `towerDeg (22 * D.e)` members.
* `TauCeti.OneSidedBound.AdmissibleData.IsFullMark.image_subset`: the primes induced by the
  a-places lie in `Λ ∪ conj(Λ)` for a full mark `Λ`.
* `TauCeti.OneSidedBound.AdmissibleData.IsFullMark.card_image_hostPadicPrime_le`: the primes
  induced by the a-places number at most twice the members of a full mark.

## References

* The definitions follow the formal proof in the folder `grh/src` of
  <https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic, PBC)
  at commit `72fead102f663d5c7a407964a13dc0cf9d977207`: `New.Data.IsMarked`,
  `New.Data.IsFullMark` and `New.Data.IsMarked.card_le` in
  `New/UpperBound/Divisibility/MarkedPrimes.lean`. The induced prime `New.Data.inducedPlace` is
  `TauCeti.OneSidedBound.Parameters.hostPadicPrime` at level `22 * D.e`.
-/

public noncomputable section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable {F : Type*} [NormedDivisionRing F]

/-- A finite set `Λ` of primes of the host is *marked* at `p` and `ι` if `p` is exceptional and
small nonsplit, no conjugate of a member of `Λ` lies in `Λ`, and every member of `Λ` is the prime
induced at `ι` by an a-place. -/
structure IsMarked (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) : Prop where
  /-- `p` is exceptional. -/
  isExceptional : D.IsExceptional p
  /-- `p` is small nonsplit: below `D.x₁` and not split in the quadratic base. -/
  mem_smallNonsplitPrimes : (⟨p, Fact.out⟩ : Nat.Primes) ∈ smallNonsplitPrimes P.d D.x₁
  /-- `Λ` is disjoint from its set of conjugates. -/
  conjPlace_notMem : ∀ l ∈ Λ, l.conjPlace ∉ Λ
  /-- Every member of `Λ` is induced by an a-place. -/
  exists_mem_aPlaces : ∀ l ∈ Λ, ∃ τ ∈ D.aPlaces, P.hostPadicPrime (22 * D.e) p ι τ = l

/-- A marked set lies in the set of primes induced by the a-places. -/
theorem IsMarked.subset_image {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    [DecidableEq (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))] (h : D.IsMarked p ι Λ) :
    Λ ⊆ D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι) := fun l hl ↦
  Finset.mem_image.mpr (h.exists_mem_aPlaces l hl)

/-- The members of a marked set are split: no member is its own conjugate. -/
theorem IsMarked.conjPlace_ne {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))} (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))} (hl : l ∈ Λ) : l.conjPlace ≠ l :=
  fun h' ↦ h.conjPlace_notMem l hl (by rwa [h'])

/-- Every prime of a marked set at `p` contains `p`. -/
theorem IsMarked.natCast_mem_asIdeal {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))} (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))} (hl : l ∈ Λ) :
    (p : 𝓞 (P.hostField (22 * D.e))) ∈ l.asIdeal := by
  obtain ⟨τ, -, rfl⟩ := h.exists_mem_aPlaces l hl
  exact P.natCast_mem_hostPadicPrime (22 * D.e) ι τ

/-- The rational prime `p` is a uniformizer of the completion at every member of a marked set. -/
theorem IsMarked.irreducible_natCast_adicCompletionIntegers {D : AdmissibleData P vacuumBound x}
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))} (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))} (hl : l ∈ Λ) :
    Irreducible (p : l.adicCompletionIntegers (P.hostField (22 * D.e))) := by
  have : l.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    obtain ⟨τ, -, rfl⟩ := h.exists_mem_aPlaces l hl
    infer_instance
  exact (Valuation.irreducible_iff_isUniformizer _ _).2 <|
    TauCeti.isUniformizer_adicCompletion_iff.mpr <|
      P.valued_natCast_hostField_eq_exp_neg_one_of_legendreSym_eq_neg_one
        h.isExceptional.legendreSym_eq_neg_one l

/-- A marked set has at most as many members as there are a-places, since every member is
induced by one. -/
theorem IsMarked.card_le_card_aPlaces {D : AdmissibleData P vacuumBound x} {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    (h : D.IsMarked p ι Λ) : Λ.card ≤ D.aPlaces.card :=
  Finset.card_le_card_of_surjOn (P.hostPadicPrime (22 * D.e) p ι) h.exists_mem_aPlaces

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

/-- Every induced prime of an a-place is in a full mark `Λ` or the conjugate of a member. -/
theorem IsFullMark.forall_mem_image {D : AdmissibleData P vacuumBound x} {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    [DecidableEq (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))] (h : D.IsFullMark p ι Λ) :
    ∀ w ∈ D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι), w ∈ Λ ∨ w.conjPlace ∈ Λ :=
  Finset.forall_mem_image.mpr h.mem_or_conjPlace_mem

/-- The primes induced by the a-places lie in `Λ ∪ conj(Λ)` for a full mark `Λ`. -/
theorem IsFullMark.image_subset {D : AdmissibleData P vacuumBound x} {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    [DecidableEq (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))] (h : D.IsFullMark p ι Λ) :
    D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι) ⊆
      Λ ∪ Λ.image HeightOneSpectrum.conjPlace :=
  Finset.subset_union_image_of_forall_mem_or_mem HeightOneSpectrum.conjPlace_conjPlace
    h.forall_mem_image

/-- The primes induced by the a-places number at most twice the members of a full mark: each
lies in `Λ` or is the conjugate of a member of `Λ`. -/
theorem IsFullMark.card_image_hostPadicPrime_le {D : AdmissibleData P vacuumBound x} {p : ℕ}
    [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}
    {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}
    [DecidableEq (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))] (h : D.IsFullMark p ι Λ) :
    (D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι)).card ≤ 2 * Λ.card :=
  Finset.card_le_two_mul_card_of_forall_mem_or_mem HeightOneSpectrum.conjPlace_conjPlace
    h.forall_mem_image

end TauCeti.OneSidedBound.AdmissibleData

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.InducedPrime
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace

/-!
# Places inducing a marked set, the Hecke scaling exponents, and neighbour charges

Fix a prime `p` and a `p`-adic embedding `ι` of `ℂ`, so that every cyclotomic label `σ` induces a
prime `w_σ` of the host above `p` (`TauCeti.OneSidedBound.Parameters.hostPadicPrime`). For a
finite set `Λ` of primes of the host, `Φ(Λ)` is the set of labels `σ` with `w_σ ∈ Λ`. The scaling
exponent of a prime `𝔩` is `A_𝔩 = a · #{τ ∈ Φ_a | w_τ = 𝔩}`, with `a = x · b`; summed over `Λ`
it is `a` times the number of a-places in `Φ(Λ)`.

Suppose first that `Λ` is disjoint from its conjugates. A theta lift evaluated at a neighbour, an
element that is `diag(p · 1_J, 1)` on sets `J 𝔩` of indices at the primes `𝔩 ∈ Λ`, its
conjugate-inverse at the conjugates and `1` elsewhere, weights the box with index `b` at the label
`σ` by `p` to the power `-neighborExponent`. The exponent is `0` off the marked indices; on them it
is the indicator of `w_σ ∈ Λ` minus the indicator of `w_σ.conjPlace ∈ Λ`. The definition makes sense
for every `Λ`. If both primes lie in `Λ`, the description above prescribes the component of the
neighbour at `w_σ` twice, and the value `0` on the marked indices is a convention, with which the
bounds below hold without the disjointness.

The divisibility of the jets is counted with charges (`neighborCharge`). At a label inducing a
prime `𝔩` of `Λ`, exponents and charges together cost one per column of height one and at most
`#(J 𝔩)` per other column whose filling is injective; elsewhere they cancel.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.placesInducing`: the labels `Φ(Λ)` inducing a prime of
  `Λ`.
* `TauCeti.OneSidedBound.AdmissibleData.heckeScalingExponent`: the exponent `A_𝔩`.
* `TauCeti.OneSidedBound.AdmissibleData.markedIndices`,
  `TauCeti.OneSidedBound.AdmissibleData.neighborExponent`,
  `TauCeti.OneSidedBound.AdmissibleData.neighborCharge`: the marked indices read at a label, and
  the exponent and charge of a box at a neighbour.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.sum_heckeScalingExponent`: `∑_{𝔩 ∈ Λ} A_𝔩` is `a`
  times the number of a-places in `Φ(Λ)`.
* `TauCeti.OneSidedBound.AdmissibleData.neighborExponent_add_neighborCharge_of_mem`: at a label
  inducing a prime of `Λ`, exponent plus charge is `1` on the marked indices and on the boxes of
  columns of height one, and `0` elsewhere.
* `TauCeti.OneSidedBound.AdmissibleData.sum_neighborExponent_add_neighborCharge_le`: if each
  `J 𝔩`, `𝔩 ∈ Λ`, has at most `r` indices and every label of `Φ(Λ)`
  has at most `a` columns of height one, and none outside the a-places, then the exponents plus
  charges of the boxes of fillings with injective columns add up to at most
  `∑_{𝔩 ∈ Λ} A_𝔩 + r ·` the number of columns of height greater than one at the labels of
  `Φ(Λ)`.

## Provenance

The definitions follow the formal proof in the folder `grh` of
<https://github.com/lsernau/grh-lean> (Apache 2.0, Copyright 2026 Anthropic, PBC)
at commit `72fead102f663d5c7a407964a13dc0cf9d977207`: `New.Data.placesInducing`,
`New.Data.heckeScalingExponent` and `New.Data.sum_heckeScalingExponent` in
`New/UpperBound/Divisibility/MarkedPrimes.lean`; `New.Data.markedIndices`,
`New.Data.neighborExponent`, `New.Data.neighborCharge`, `New.Data.sum_card_boxes_le` and
`New.Data.IsMarked.sum_neighborExponent_add_neighborCharge_le` in
`New/UpperBound/Divisibility/ValuationAtNonSplitPrimes.lean`. There the columns are those of a
filling of the lift diagrams below the next rank; here they are an arbitrary family of columns
with injective fillings, with a bound on the number of columns of height one.
-/

public noncomputable section

open Finset IsDedekindDomain Function
open scoped NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)
  {F : Type*} [NormedDivisionRing F]

local notation "E" => P.hostField (22 * D.e)

open Classical in
/-- The labels `Φ(Λ)` whose induced prime at `ι` lies in `Λ`. -/
def placesInducing (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) : Finset (ZMod (P.q₁ (22 * D.e)))ˣ :=
  univ.filter fun σ ↦ P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ

open Classical in
/-- `Φ(Λ)` is the filter of all labels by membership of their induced prime in `Λ`. -/
theorem placesInducing_def (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) :
    D.placesInducing p ι Λ = univ.filter fun σ ↦ P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ :=
  (rfl)

/-- A label lies in `Φ(Λ)` exactly when its induced prime lies in `Λ`. -/
@[simp] theorem mem_placesInducing {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    {ι : ℂ →+* F} {Λ : Finset (HeightOneSpectrum (𝓞 E))} {σ : (ZMod (P.q₁ (22 * D.e)))ˣ} :
    σ ∈ D.placesInducing p ι Λ ↔ P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ := by
  simp [placesInducing_def]

open Classical in
/-- The scaling exponent `A_𝔩 = a · #{τ ∈ Φ_a | w_τ = 𝔩}` of a prime `𝔩`, with `a = x · b`. -/
def heckeScalingExponent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (l : HeightOneSpectrum (𝓞 E)) : ℕ :=
  x * D.b * #{τ ∈ D.aPlaces | P.hostPadicPrime (22 * D.e) p ι τ = l}

open Classical in
/-- `A_𝔩` is `x · b` times the number of a-places inducing `𝔩`. -/
theorem heckeScalingExponent_def (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (l : HeightOneSpectrum (𝓞 E)) : D.heckeScalingExponent p ι l =
      x * D.b * #{τ ∈ D.aPlaces | P.hostPadicPrime (22 * D.e) p ι τ = l} :=
  (rfl)

open Classical in
/-- The exponents `A_𝔩` over `𝔩 ∈ Λ` add up to `a` times the number of a-places in `Φ(Λ)`. -/
theorem sum_heckeScalingExponent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (Λ : Finset (HeightOneSpectrum (𝓞 E))) :
    ∑ l ∈ Λ, D.heckeScalingExponent p ι l = x * D.b * #(D.aPlaces ∩ D.placesInducing p ι Λ) := by
  simp only [heckeScalingExponent_def, ← mul_sum, placesInducing_def, inter_filter, inter_univ]
  exact congrArg _ (sum_card_fiberwise_eq_card_filter D.aPlaces Λ (P.hostPadicPrime (22 * D.e) p ι))

section Neighbor

variable {n : Type*}

open Classical in
/-- The marked indices read at the label `σ`: the set `J w_σ` if the induced prime `w_σ` lies in
`Λ`, and the set `J w_σ.conjPlace` of its conjugate otherwise. -/
def markedIndices (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) (J : HeightOneSpectrum (𝓞 E) → Finset n)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : Finset n :=
  if P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ then J (P.hostPadicPrime (22 * D.e) p ι σ)
  else J (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace

open Classical in
/-- Unfolding `markedIndices`. -/
theorem markedIndices_def (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) (J : HeightOneSpectrum (𝓞 E) → Finset n)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) : D.markedIndices p ι Λ J σ =
      if P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ then J (P.hostPadicPrime (22 * D.e) p ι σ)
      else J (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace :=
  (rfl)

open Classical in
/-- The exponent of `p` dividing the box with index `b` at the label `σ` at the neighbour given
by `J`. Off the marked indices it is `0`. On them it is the indicator of `w_σ ∈ Λ` minus the
indicator of `w_σ.conjPlace ∈ Λ`; in particular it is, by convention, `0` if both primes lie in
`Λ`. -/
def neighborExponent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) (J : HeightOneSpectrum (𝓞 E) → Finset n)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) (b : n) : ℤ :=
  (if P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ ∧ b ∈ D.markedIndices p ι Λ J σ then 1 else 0) -
    if (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ ∧ b ∈ D.markedIndices p ι Λ J σ
    then 1 else 0

open Classical in
/-- Unfolding `neighborExponent`. -/
theorem neighborExponent_def (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) (J : HeightOneSpectrum (𝓞 E) → Finset n)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) (b : n) : D.neighborExponent p ι Λ J σ b =
      (if P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ ∧ b ∈ D.markedIndices p ι Λ J σ then 1 else 0) -
        if (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ ∧ b ∈ D.markedIndices p ι Λ J σ
        then 1 else 0 :=
  (rfl)

open Classical in
/-- The charge of the box with index `b` in a column of height `h` at the label `σ`: `1` if
`w_σ ∈ Λ`, `h = 1` and `b` is not marked, or if `w_σ.conjPlace ∈ Λ` and `b` is marked;
`0` otherwise. -/
def neighborCharge (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) (J : HeightOneSpectrum (𝓞 E) → Finset n)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) (h : ℕ) (b : n) : ℕ :=
  if P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ ∧ h = 1 ∧ b ∉ D.markedIndices p ι Λ J σ ∨
      (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ ∧ b ∈ D.markedIndices p ι Λ J σ
  then 1 else 0

open Classical in
/-- Unfolding `neighborCharge`. -/
theorem neighborCharge_def (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) (J : HeightOneSpectrum (𝓞 E) → Finset n)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) (h : ℕ) (b : n) : D.neighborCharge p ι Λ J σ h b =
      if P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ ∧ h = 1 ∧ b ∉ D.markedIndices p ι Λ J σ ∨
          (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ ∧ b ∈ D.markedIndices p ι Λ J σ
      then 1 else 0 :=
  (rfl)

variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}

/-- At a label whose induced prime `w_σ` lies in `Λ`, the marked indices are `J w_σ`. -/
@[simp] theorem markedIndices_of_mem {Λ : Finset (HeightOneSpectrum (𝓞 E))}
    (J : HeightOneSpectrum (𝓞 E) → Finset n) {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ) :
    D.markedIndices p ι Λ J σ = J (P.hostPadicPrime (22 * D.e) p ι σ) := by
  simp [markedIndices_def, hσ]

/-- At a label whose induced prime `w_σ` does not lie in `Λ`, the marked indices are
`J w_σ.conjPlace`. -/
@[simp] theorem markedIndices_of_notMem {Λ : Finset (HeightOneSpectrum (𝓞 E))}
    (J : HeightOneSpectrum (𝓞 E) → Finset n) {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∉ Λ) :
    D.markedIndices p ι Λ J σ = J (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace := by
  simp [markedIndices_def, hσ]

/-- At a label `σ` that induces no prime of `Λ`, the exponent and the charge of every box
cancel. -/
theorem neighborExponent_add_neighborCharge_eq_zero {Λ : Finset (HeightOneSpectrum (𝓞 E))}
    {J : HeightOneSpectrum (𝓞 E) → Finset n} {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∉ Λ) (h : ℕ) (b : n) :
    D.neighborExponent p ι Λ J σ b + D.neighborCharge p ι Λ J σ h b = 0 := by
  classical
  simp only [neighborExponent_def, neighborCharge_def, hσ, false_and, false_or]
  split_ifs <;> simp_all

open Classical in
/-- At a label `σ` whose induced prime `w_σ` lies in `Λ`, the exponent plus the charge of a box is
`1` if its index is in `J w_σ` or its column has height one, and `0` otherwise. This does not depend
on whether `w_σ.conjPlace` also lies in `Λ`. -/
theorem neighborExponent_add_neighborCharge_of_mem {Λ : Finset (HeightOneSpectrum (𝓞 E))}
    {J : HeightOneSpectrum (𝓞 E) → Finset n} {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ) (h : ℕ) (b : n) :
    (D.neighborExponent p ι Λ J σ b + D.neighborCharge p ι Λ J σ h b : ℤ) =
      if b ∈ J (P.hostPadicPrime (22 * D.e) p ι σ) ∨ h = 1 then 1 else 0 := by
  by_cases hc : (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ <;>
    by_cases hb : b ∈ J (P.hostPadicPrime (22 * D.e) p ι σ) <;>
    simp [neighborExponent_def, neighborCharge_def, hσ, hc, hb]

/-- At any label `σ`, if `#(J w_σ) ≤ r` when the induced prime `w_σ` lies in `Λ`, the exponents
plus charges of the boxes of a family of columns with injective fillings cost at most `1` per column
of height one and at most `r` per column of height greater than one; the empty columns of height
zero cost nothing. -/
theorem sum_columns_neighborExponent_add_neighborCharge_le {C : Type*} [Fintype C]
    {Λ : Finset (HeightOneSpectrum (𝓞 E))}
    {J : HeightOneSpectrum (𝓞 E) → Finset n} {r : ℕ} {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hJ : P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ → #(J (P.hostPadicPrime (22 * D.e) p ι σ)) ≤ r)
    (ht : C → ℕ) (fill : (c : C) → Fin (ht c) → n) (hfill : ∀ c, Injective (fill c)) :
    ∑ c : C, ∑ b : Fin (ht c), (D.neighborExponent p ι Λ J σ (fill c b) +
        D.neighborCharge p ι Λ J σ (ht c) (fill c b) : ℤ) ≤
      #{c | ht c = 1} + r * #{c | 1 < ht c} := by
  classical
  by_cases hσ : P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ
  swap
  · simp only [D.neighborExponent_add_neighborCharge_eq_zero hσ, sum_const_zero]
    positivity
  -- Height one costs `1`; greater height costs its number of marked boxes; height zero costs `0`.
  have hcol (c : C) : ∑ b, (D.neighborExponent p ι Λ J σ (fill c b) +
      D.neighborCharge p ι Λ J σ (ht c) (fill c b) : ℤ) ≤
      (if ht c = 1 then 1 else 0) + if 1 < ht c then (r : ℤ) else 0 := by
    simp only [D.neighborExponent_add_neighborCharge_of_mem hσ]
    rcases lt_trichotomy (ht c) 1 with h | h | h
    · -- Height zero: the column is empty.
      have : IsEmpty (Fin (ht c)) := by rw [show ht c = 0 by omega]; infer_instance
      rw [Finset.univ_eq_empty, sum_empty]
      positivity
    · -- Height one: every box costs `1`.
      simp [h]
    · -- Greater height: the cost is the number of marked boxes.
      have hne : ht c ≠ 1 := by omega
      simp only [hne, h, or_false, sum_boole, reduceIte, zero_add]
      exact_mod_cast (card_le_card_of_injOn (fill c) (by simp [Set.MapsTo])
        (hfill c).injOn).trans (hJ hσ)
  refine (sum_le_sum fun c _ ↦ hcol c).trans_eq ?_
  rw [sum_add_distrib, sum_boole, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- **Neighbour exponents and charges are bounded by the scaling exponents and the columns of height
greater than one.** Suppose that each `J 𝔩`, `𝔩 ∈ Λ`, has at most `r` indices, and that at each
label `σ` of `Φ(Λ)` the fillings of the columns are injective and there are at most `a = x · b`
columns of height one, and none unless `σ` is an a-place. Then the exponents plus the charges of all
boxes, over all labels, add up to at most `∑_{𝔩 ∈ Λ} A_𝔩` plus `r` times the number of columns of
height greater than one at the labels of `Φ(Λ)`. -/
theorem sum_neighborExponent_add_neighborCharge_le {C : Type*} [Fintype C]
    {Λ : Finset (HeightOneSpectrum (𝓞 E))}
    {J : HeightOneSpectrum (𝓞 E) → Finset n} {r : ℕ}
    (hJ : ∀ l ∈ Λ, #(J l) ≤ r) (ht : (ZMod (P.q₁ (22 * D.e)))ˣ → C → ℕ)
    (fill : (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) → (c : C) → Fin (ht σ c) → n)
    (hfill : ∀ σ ∈ D.placesInducing p ι Λ, ∀ c, Injective (fill σ c))
    (hone : ∀ σ ∈ D.placesInducing p ι Λ,
      #{c | ht σ c = 1} ≤ if σ ∈ D.aPlaces then x * D.b else 0) :
    ∑ σ : (ZMod (P.q₁ (22 * D.e)))ˣ, ∑ c : C, ∑ b : Fin (ht σ c),
      (D.neighborExponent p ι Λ J σ (fill σ c b) +
        D.neighborCharge p ι Λ J σ (ht σ c) (fill σ c b) : ℤ) ≤
      ∑ l ∈ Λ, D.heckeScalingExponent p ι l +
        r * ∑ σ ∈ D.placesInducing p ι Λ, #{c | 1 < ht σ c} := by
  classical
  have h_count : ∑ l ∈ Λ, D.heckeScalingExponent p ι l =
      ∑ σ ∈ D.placesInducing p ι Λ, if σ ∈ D.aPlaces then x * D.b else 0 := by
    simp [sum_heckeScalingExponent, sum_ite_mem, inter_comm, mul_comm, -mem_aPlaces]
  rw [← sum_subset (subset_univ (D.placesInducing p ι Λ)) fun σ _ hσ ↦ by
    simp [D.neighborExponent_add_neighborCharge_eq_zero (D.mem_placesInducing.not.1 hσ)]]
  calc _ ≤ ∑ σ ∈ D.placesInducing p ι Λ,
        ((#{c | ht σ c = 1} : ℤ) + r * #{c | 1 < ht σ c}) :=
        sum_le_sum fun σ hσ ↦ D.sum_columns_neighborExponent_add_neighborCharge_le
          (hJ _) (ht σ) (fill σ) (hfill σ hσ)
    _ ≤ ∑ σ ∈ D.placesInducing p ι Λ,
        (((if σ ∈ D.aPlaces then x * D.b else 0 : ℕ) : ℤ) + r * #{c | 1 < ht σ c}) := by
        gcongr with σ hσ
        exact_mod_cast hone σ hσ
    _ = _ := by simp [h_count, sum_add_distrib, mul_sum]

end Neighbor

end TauCeti.OneSidedBound.AdmissibleData

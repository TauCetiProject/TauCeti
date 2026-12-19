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

A theta lift evaluated at a neighbour, an element that is `diag(p · 1_J, 1)` on sets `J 𝔩` of
indices at the primes `𝔩 ∈ Λ`, its conjugate-inverse at the conjugates and `1` elsewhere, weights
the box with index `b` at the label `σ` by `p` to the power `-neighborExponent`: the exponent is
`1` on the marked indices if `w_σ ∈ Λ`, `-1` on them if `w_σ.conjPlace ∈ Λ`, and `0` otherwise. The
divisibility of the jets is then counted with charges (`neighborCharge`). At a label inducing a
prime of `Λ`, exponents and charges together cost one per column of height one and at most
`#(J 𝔩)` per other column; elsewhere they cancel.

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
* `TauCeti.OneSidedBound.AdmissibleData.sum_neighborExponent_add_neighborCharge_le`: if each
  `J 𝔩`, `𝔩 ∈ Λ`, has at most `r` indices and every label
  has at most `a` columns of height one, and none outside the a-places, then the exponents plus
  charges of the boxes of fillings with injective columns add up to at most
  `∑_{𝔩 ∈ Λ} A_𝔩 + r ·` the number of columns of height other than one at the labels of `Φ(Λ)`.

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
/-- The exponent of `p` dividing the box with index `b` at the label `σ` at the neighbour given
by `J`: `1` on the marked indices if `w_σ ∈ Λ`, `-1` on them if `w_σ.conjPlace ∈ Λ`, and
`0` otherwise. -/
def neighborExponent (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F] (ι : ℂ →+* F)
    (Λ : Finset (HeightOneSpectrum (𝓞 E))) (J : HeightOneSpectrum (𝓞 E) → Finset n)
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) (b : n) : ℤ :=
  (if P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ ∧ b ∈ D.markedIndices p ι Λ J σ then 1 else 0) -
    if (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ ∧ b ∈ D.markedIndices p ι Λ J σ
    then 1 else 0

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

variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F] {ι : ℂ →+* F}

/-- At a label `σ` that induces no prime of `Λ`, the exponent and the charge of every box
cancel. -/
theorem neighborExponent_add_neighborCharge_eq_zero {Λ : Finset (HeightOneSpectrum (𝓞 E))}
    {J : HeightOneSpectrum (𝓞 E) → Finset n} {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∉ Λ) (h : ℕ) (b : n) :
    D.neighborExponent p ι Λ J σ b + D.neighborCharge p ι Λ J σ h b = 0 := by
  classical
  simp only [neighborExponent, neighborCharge, hσ, false_and, false_or]
  split_ifs <;> simp_all

/-- At a label `σ` whose induced prime `w_σ` lies in `Λ`, with `#(J w_σ) ≤ r`, the exponents
plus charges of the boxes of a family of columns with injective fillings cost `1` per column of
height one and at most `r` per other column. -/
theorem sum_neighborExponent_add_neighborCharge_le_of_mem {C : Type*} [Fintype C]
    {Λ : Finset (HeightOneSpectrum (𝓞 E))}
    {J : HeightOneSpectrum (𝓞 E) → Finset n} {r : ℕ} {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ)
    (hJ : #(J (P.hostPadicPrime (22 * D.e) p ι σ)) ≤ r) (ht : C → ℕ)
    (fill : (c : C) → Fin (ht c) → n) (hfill : ∀ c, Injective (fill c)) :
    ∑ c : C, ∑ b : Fin (ht c), (D.neighborExponent p ι Λ J σ (fill c b) +
        D.neighborCharge p ι Λ J σ (ht c) (fill c b) : ℤ) ≤
      #{c | ht c = 1} + r * #{c | ht c ≠ 1} := by
  classical
  set I := J (P.hostPadicPrime (22 * D.e) p ι σ)
  have hbox (h : ℕ) (b : n) :
      (D.neighborExponent p ι Λ J σ b + D.neighborCharge p ι Λ J σ h b : ℤ) =
        (if b ∈ I then 1 else 0) + if h = 1 ∧ b ∉ I then 1 else 0 := by
    by_cases hc : (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ <;>
      by_cases hb : b ∈ I <;> simp [neighborExponent, neighborCharge, markedIndices, hσ, hc, hb, I]
  -- A column of height one costs exactly `1`; another costs its number of marked boxes.
  have hcol (c : C) : ∑ b, (D.neighborExponent p ι Λ J σ (fill c b) +
      D.neighborCharge p ι Λ J σ (ht c) (fill c b) : ℤ) ≤ if ht c = 1 then 1 else (r : ℤ) := by
    simp only [hbox]
    split_ifs with h1
    · have h (b : Fin (ht c)) : ((if fill c b ∈ I then 1 else 0) +
          if ht c = 1 ∧ fill c b ∉ I then 1 else 0 : ℤ) = 1 := by
        by_cases hb : fill c b ∈ I <;> simp [hb, h1]
      rw [sum_congr rfl fun b _ ↦ h b]
      simp [h1]
    · simp only [h1, false_and, ite_false, add_zero, sum_boole]
      exact_mod_cast (card_le_card_of_injOn (fill c) (by simp [Set.MapsTo])
        (hfill c).injOn).trans hJ
  refine (sum_le_sum fun c _ ↦ hcol c).trans_eq ?_
  rw [sum_ite]
  simp [mul_comm]

/-- **Neighbour charges are counted by long rows and low columns.** Suppose that each `J 𝔩`,
`𝔩 ∈ Λ`, has at most `r` indices, and that at each label `σ` there are at most `a = x · b`
columns of height one, and none unless `σ` is an a-place. Then over a family of columns with
injective fillings at every label, the exponents plus the charges of all boxes add up to at most
`∑_{𝔩 ∈ Λ} A_𝔩` plus `r` times the number of columns of height other than one at the labels of
`Φ(Λ)`. -/
theorem sum_neighborExponent_add_neighborCharge_le {C : Type*} [Fintype C]
    {Λ : Finset (HeightOneSpectrum (𝓞 E))}
    {J : HeightOneSpectrum (𝓞 E) → Finset n} {r : ℕ}
    (hJ : ∀ l ∈ Λ, #(J l) ≤ r) (ht : (ZMod (P.q₁ (22 * D.e)))ˣ → C → ℕ)
    (fill : (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) → (c : C) → Fin (ht σ c) → n)
    (hfill : ∀ σ c, Injective (fill σ c))
    (hone : ∀ σ, #{c | ht σ c = 1} ≤ if σ ∈ D.aPlaces then x * D.b else 0) :
    ∑ σ : (ZMod (P.q₁ (22 * D.e)))ˣ, ∑ c : C, ∑ b : Fin (ht σ c),
      (D.neighborExponent p ι Λ J σ (fill σ c b) +
        D.neighborCharge p ι Λ J σ (ht σ c) (fill σ c b) : ℤ) ≤
      ∑ l ∈ Λ, D.heckeScalingExponent p ι l +
        r * ∑ σ ∈ D.placesInducing p ι Λ, #{c | ht σ c ≠ 1} := by
  classical
  rw [← sum_subset (subset_univ (D.placesInducing p ι Λ)) fun σ _ hσ ↦ by
    simp [D.neighborExponent_add_neighborCharge_eq_zero (D.mem_placesInducing.not.1 hσ)]]
  calc _ ≤ ∑ σ ∈ D.placesInducing p ι Λ,
        ((#{c | ht σ c = 1} : ℤ) + r * #{c | ht σ c ≠ 1}) :=
        sum_le_sum fun σ hσ ↦ D.sum_neighborExponent_add_neighborCharge_le_of_mem
          (D.mem_placesInducing.1 hσ)
          (hJ _ (D.mem_placesInducing.1 hσ)) (ht σ) (fill σ) (hfill σ)
    _ ≤ ∑ σ ∈ D.placesInducing p ι Λ,
        (((if σ ∈ D.aPlaces then x * D.b else 0 : ℕ) : ℤ) + r * #{c | ht σ c ≠ 1}) := by
        gcongr with σ
        exact_mod_cast hone σ
    _ = _ := by
        rw [sum_add_distrib, ← mul_sum, sum_heckeScalingExponent, ← Nat.cast_sum, sum_ite_mem,
          sum_const, inter_comm, smul_eq_mul]
        push_cast
        ring

end Neighbor

end TauCeti.OneSidedBound.AdmissibleData

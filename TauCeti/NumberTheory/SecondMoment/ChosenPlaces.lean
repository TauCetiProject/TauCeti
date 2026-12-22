/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.SecondMoment.Filling
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Borel
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.NumberTheory.LocalField.Haar.Pi

/-!
# The chosen places of filling data and their conjugates

Let `S` be filling data over a CM field `E` (`TauCeti.SecondMoment.Filling`), with base `b` and
the sets of `f` places chosen above the primes `p₀` and `p₁`. This file collects the chosen places
and their conjugates in one finite set, and shows that few integers at these places are not
units: there are at most `b` such places, each of norm at least `b¹⁰`, so for every subset `T` of
them the nonunits of `∏_{w ∈ T} O_w` have mass at most `b⁻⁹` for the Haar measure in which
`∏_{w ∈ T} O_w` has mass one.

## Main definitions

* `TauCeti.SecondMoment.Filling.chosenAndConj`: the chosen places and their conjugates.

## Main results

* `TauCeti.SecondMoment.Filling.mem_chosenAndConj`: membership.
* `TauCeti.SecondMoment.Filling.card_chosenAndConj_le`: there are at most `b` of them.
* `TauCeti.SecondMoment.Filling.pow_ten_le_absNorm_of_mem_chosenAndConj`: each has norm at least
  `b¹⁰`.
* `TauCeti.SecondMoment.Filling.measure_nonunits_le_inv_pow_nine`: at any set `T` of them, the
  nonunits of the product of the integer rings have mass at most `b⁻⁹`.

## References

* Adapted from `New.Filling.chosenPlacesAndConj`, `New.Filling.mem_chosenPlacesAndConj`,
  `New.Filling.b_pow_ten_le_q`, `New.Filling.card_le_b_of_subset_chosenPlacesAndConj` and
  `New.Filling.volume_integers_diff_intUnits_le` in `src/New/Spanning/Frames/FixedLines.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There the
  product of the completions carries a finite place structure and the estimate is stated for its
  normalised volume; here it is stated, as in
  `TauCeti.OneSidedBound.AdmissibleData.measure_nonunits_le_inv_pow_nine`, for any translation
  invariant measure that gives the product of the integer rings mass one.
-/

public section

open IsDedekindDomain Matrix MeasureTheory NumberField Set ValuativeRel
open scoped ENNReal NumberField

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

open scoped Classical in
/-- The places chosen above `p₀` and `p₁`, and their conjugates. -/
noncomputable def chosenAndConj : Finset (HeightOneSpectrum (𝓞 E)) :=
  Finset.univ.biUnion fun i ↦ S.chosen i ∪ (S.chosen i).image HeightOneSpectrum.conjPlace

variable {S}

/-- A place lies in `chosenAndConj` when it or its conjugate is a chosen place. -/
theorem mem_chosenAndConj {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ S.chosenAndConj ↔ ∃ i, w ∈ S.chosen i ∨ w.conjPlace ∈ S.chosen i := by
  classical
  have h (i : Fin 2) : w ∈ (S.chosen i).image HeightOneSpectrum.conjPlace ↔
      w.conjPlace ∈ S.chosen i := by
    rw [Finset.mem_image]
    refine ⟨?_, fun hw ↦ ⟨_, hw, HeightOneSpectrum.conjPlace_conjPlace w⟩⟩
    rintro ⟨s, hs, rfl⟩
    rwa [HeightOneSpectrum.conjPlace_conjPlace]
  simp [chosenAndConj, h]

/-- The set of chosen places and their conjugates is stable under conjugation. -/
@[simp]
theorem conjPlace_mem_chosenAndConj_iff {w : HeightOneSpectrum (𝓞 E)} :
    w.conjPlace ∈ S.chosenAndConj ↔ w ∈ S.chosenAndConj := by
  simp only [mem_chosenAndConj, HeightOneSpectrum.conjPlace_conjPlace, or_comm]

/-- The places chosen above `p_i` lie in `chosenAndConj`. -/
theorem chosen_subset_chosenAndConj (i : Fin 2) : S.chosen i ⊆ S.chosenAndConj :=
  fun _ hw ↦ mem_chosenAndConj.2 ⟨i, .inl hw⟩

/-- Every chosen place and every conjugate of one has norm `p₀` or `p₁`. -/
theorem exists_absNorm_eq_of_mem_chosenAndConj {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ S.chosenAndConj) : ∃ i, Ideal.absNorm w.asIdeal = S.p i := by
  obtain ⟨i, hw | hw⟩ := mem_chosenAndConj.1 hw
  · exact ⟨i, S.absNorm_of_mem_chosen hw⟩
  · exact ⟨i, by rw [← HeightOneSpectrum.absNorm_asIdeal_conjPlace, S.absNorm_of_mem_chosen hw]⟩

/-- Every chosen place and every conjugate of one has norm at least `b¹⁰`. -/
theorem pow_ten_le_absNorm_of_mem_chosenAndConj {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ S.chosenAndConj) : S.b ^ 10 ≤ Ideal.absNorm w.asIdeal := by
  obtain ⟨i, hi⟩ := exists_absNorm_eq_of_mem_chosenAndConj hw
  rw [hi]
  exact S.pow_ten_le_p i

variable (S) in
/-- There are at most `4f ≤ b` chosen places and conjugates of chosen places, `f` the number of
infinite places of `E`. -/
theorem card_chosenAndConj_le : (S.chosenAndConj.card : ℝ) ≤ S.b := by
  classical
  have h_card : S.chosenAndConj.card ≤ 4 * Fintype.card (InfinitePlace E) := by
    calc S.chosenAndConj.card
        ≤ ∑ i, (S.chosen i ∪ (S.chosen i).image HeightOneSpectrum.conjPlace).card := by
          rw [chosenAndConj]
          convert Finset.card_biUnion_le
      _ ≤ ∑ i : Fin 2, 2 * Fintype.card (InfinitePlace E) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          grw [Finset.card_union_le, Finset.card_image_le, S.card_chosen i, two_mul]
      _ = 4 * Fintype.card (InfinitePlace E) := by simp [← mul_assoc]
  have h_f := S.card_infinitePlace_le_div
  have h_b := S.thousand_le_b
  calc (S.chosenAndConj.card : ℝ) ≤ 4 * Fintype.card (InfinitePlace E) := by exact_mod_cast h_card
    _ ≤ S.b := by linarith

variable (S) in
/-- `2 ≤ b⁹`. -/
theorem two_le_b_pow_nine : 2 ≤ S.b ^ 9 := by
  have h_b := S.thousand_le_b
  calc (2 : ℝ) ≤ 1000 := by norm_num
    _ ≤ S.b := h_b
    _ ≤ S.b ^ 9 := le_self_pow₀ (by linarith) (by norm_num)

/-- **Few integers at the chosen places are not units.** Let `T` be a set of chosen places and
conjugates of chosen places of the filling data `S`, and `ν` a translation invariant measure on
`∏_{w ∈ T} E_w` that gives `∏_{w ∈ T} O_w` mass one. The nonunits of `∏_{w ∈ T} O_w` have mass at
most `b⁻⁹`. -/
theorem measure_nonunits_le_inv_pow_nine {T : Finset (HeightOneSpectrum (𝓞 E))}
    (hT : T ⊆ S.chosenAndConj) (ν : Measure (∀ w : T, w.val.adicCompletion E))
    [ν.IsAddLeftInvariant]
    (hν : ν (univ.pi fun w : T ↦ (𝒪[w.val.adicCompletion E] : Set (w.val.adicCompletion E))) = 1) :
    ν ((fun z : ∀ w : T, 𝒪[w.val.adicCompletion E] ↦
      fun w ↦ (z w : w.val.adicCompletion E)) '' {z | ¬ IsUnit z}) ≤
      (ENNReal.ofReal (S.b ^ 9))⁻¹ := by
  classical
  let K (w : T) := w.val.adicCompletion E
  let (w : T) : Finite (𝓞 E ⧸ w.val.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
  have hb : 0 < S.b := lt_of_lt_of_le (by norm_num) S.thousand_le_b
  -- Each of the at most `b` factors has at least `b¹⁰` residue classes.
  have h_res (w : T) : (Nat.card 𝓀[K w] : ℝ≥0∞)⁻¹ ≤ ENNReal.ofReal (S.b ^ 10)⁻¹ := by
    rw [w.val.natCard_residueField_adicCompletion_eq_absNorm,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_le_inv, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (pow_ten_le_absNorm_of_mem_chosenAndConj (hT w.prop))
  have h_card : (T.card : ℝ) ≤ S.b :=
    (Nat.cast_le.2 (Finset.card_le_card hT)).trans (S.card_chosenAndConj_le)
  rw [(Measure.eq_pi_localAddHaar_iff (K := K) ν).mpr hν]
  calc _ ≤ ∑ w : T, (Nat.card 𝓀[K w] : ℝ≥0∞)⁻¹ := pi_localAddHaar_nonunits_le K
    _ ≤ ∑ _ : T, ENNReal.ofReal (S.b ^ 10)⁻¹ := Finset.sum_le_sum fun w _ ↦ h_res w
    _ = ENNReal.ofReal (T.card * (S.b ^ 10)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, ← ENNReal.ofReal_nsmul,
        nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (S.b * (S.b ^ 10)⁻¹) := by gcongr
    _ = (ENNReal.ofReal (S.b ^ 9))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      field_simp

end TauCeti.SecondMoment.Filling

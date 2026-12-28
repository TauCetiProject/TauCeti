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
  nonunits of the product of the integer rings have mass at most `b⁻⁹`
  (with `TauCeti.SecondMoment.Filling.two_le_b_pow_nine`, `b⁹ ≥ 2`, in `Filling.lean`).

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
open scoped ENNReal NNReal NumberField

namespace TauCeti.SecondMoment.Filling

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] [MeasurableSpace (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))]
  {μ μq : Measure (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))))}
  (S : Filling E ϱ κ μ μq)

open scoped Classical in
/-- The places chosen above `p₀` and `p₁`, and their conjugates. -/
noncomputable def chosenAndConj : Finset (HeightOneSpectrum (𝓞 E)) :=
  Finset.univ.biUnion fun i ↦ S.chosen i ∪ (S.chosen i).image HeightOneSpectrum.conjPlace

open scoped Classical in
/-- The defining formula of `TauCeti.SecondMoment.Filling.chosenAndConj`. -/
theorem chosenAndConj_def : S.chosenAndConj =
    Finset.univ.biUnion fun i ↦ S.chosen i ∪ (S.chosen i).image HeightOneSpectrum.conjPlace :=
  (rfl)

variable {S}

/-- A place lies in `chosenAndConj` when it or its conjugate is a chosen place. -/
theorem mem_chosenAndConj {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ S.chosenAndConj ↔ ∃ i, w ∈ S.chosen i ∨ w.conjPlace ∈ S.chosen i := by
  simp [chosenAndConj_def, Function.Involutive.eq_iff HeightOneSpectrum.conjPlace_conjPlace]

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
/-- There are at most `b` chosen places and conjugates of chosen places. -/
theorem card_chosenAndConj_le : (S.chosenAndConj.card : ℝ) ≤ S.b := by
  classical
  -- Each of the two sets `chosen i ∪ conj (chosen i)` has at most `2f` places, and `4f ≤ b`.
  have h_card : S.chosenAndConj.card ≤ 2 * (2 * Fintype.card (InfinitePlace E)) := by
    rw [chosenAndConj_def]
    refine (Finset.card_biUnion_le_card_mul _ _ (2 * Fintype.card (InfinitePlace E))
      fun i _ ↦ ?_).trans_eq (by simp)
    exact (Finset.card_union_le _ _).trans (by grw [Finset.card_image_le, S.card_chosen i, two_mul])
  have h_f := S.card_infinitePlace_le_div
  have h_b := S.thousand_le_b
  calc (S.chosenAndConj.card : ℝ) ≤ 2 * (2 * Fintype.card (InfinitePlace E)) := by
        exact_mod_cast h_card
    _ ≤ S.b := by linarith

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
      (ENNReal.ofReal S.b ^ 9)⁻¹ := by
  classical
  let K (w : T) := w.val.adicCompletion E
  let (w : T) : Finite (𝓞 E ⧸ w.val.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
  have hb : 0 ≤ S.b := by linarith [S.thousand_le_b]
  -- There are at most `b` factors, each with at least `b¹⁰` residue classes.
  have h_card : (Fintype.card T : ℝ≥0) ≤ S.b.toNNReal := by
    rw [Real.le_toNNReal_iff_coe_le hb, NNReal.coe_natCast, Fintype.card_coe]
    exact (Nat.cast_le.2 (Finset.card_le_card hT)).trans (S.card_chosenAndConj_le)
  have h_res (w : T) : S.b.toNNReal ^ (9 + 1) ≤ Nat.card 𝓀[K w] := by
    rw [w.val.natCard_residueField_adicCompletion_eq_absNorm, ← Real.toNNReal_pow hb,
      Real.toNNReal_le_iff_le_coe, NNReal.coe_natCast]
    exact pow_ten_le_absNorm_of_mem_chosenAndConj (hT w.prop)
  rw [(Measure.eq_pi_localAddHaar_iff (K := K) ν).mpr hν]
  -- `ENNReal.ofReal S.b` is the coercion of `S.b.toNNReal`.
  exact pi_localAddHaar_nonunits_le_inv_pow K h_card h_res

end TauCeti.SecondMoment.Filling

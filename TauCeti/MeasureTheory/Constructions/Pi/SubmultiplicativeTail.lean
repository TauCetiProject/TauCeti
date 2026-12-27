/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi.Order
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Randomized tail bounds for submultiplicative laws on `ℕ∞`

For a probability (or zero) measure `ν` on `ℕ∞` whose upper tail `s ↦ ν {x | (s : ℕ∞) < x}` is
submultiplicative, induction over finite sets gives `ν {x | ∑ i ∈ s, z i < x} ≤ ∏ i ∈ s,
ν {x | z i < x}` for every finite family `z : ι → ℕ∞`. Combining this inequality with the
order-statistics symmetry of finite i.i.d. products
(`MeasureTheory.lintegral_measure_setOf_sup_lt_pow_le_inv_choose`) and the product formula for
lower integrals (`TauCeti.lintegral_fintype_prod_eq_prod`) yields Propp and Wilson's randomized
tail bounds for i.i.d. draws `y : ι → ℕ∞` from `ν` with a distinguished coordinate `i₀ : ι`:

* `P(y i₀ > j · max_{i ≠ i₀} y i) ≤ ((j + (Fintype.card ι - 1)).choose j)⁻¹` for every `j : ℕ`,
* `P(y i₀ > ∑_{i ≠ i₀} y i) ≤ (2⁻¹) ^ (Fintype.card ι - 1)`.

## Main statements

* `MeasureTheory.measure_sum_lt_le_prod_of_submultiplicative`: submultiplicativity over arbitrary
  finite sums in `ℕ∞`.
* `MeasureTheory.measure_pi_mul_sup_lt_le_of_submultiplicative`: randomized maximum tail bound for
  i.i.d. draws from a submultiplicative law on `ℕ∞`.
* `MeasureTheory.measure_pi_sum_lt_le_of_submultiplicative`: randomized sum tail bound for i.i.d.
  draws from a submultiplicative law on `ℕ∞`.

## References

* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223–252, Section 5.1.
-/

public section

open Finset
open scoped ENNReal

namespace MeasureTheory

/-- A probability (or zero) measure `ν` on `ℕ∞` with a submultiplicative upper tail satisfies
`ν {x | ∑ i ∈ s, z i < x} ≤ ∏ i ∈ s, ν {x | z i < x}` for every finite set `s` and family
`z : ι → ℕ∞`. -/
theorem measure_sum_lt_le_prod_of_submultiplicative (ν : Measure ℕ∞)
    [IsZeroOrProbabilityMeasure ν]
    (hsub : Submultiplicative fun s : ℕ => ν {x | (s : ℕ∞) < x}) {ι : Type*}
    (s : Finset ι) (z : ι → ℕ∞) :
    ν {x | ∑ i ∈ s, z i < x} ≤ ∏ i ∈ s, ν {x | z i < x} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact prob_le_one
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    generalize z a = p
    generalize ∑ i ∈ s, z i = q at ih ⊢
    cases p using ENat.recTopCoe with
    | top => simp
    | coe p =>
      cases q using ENat.recTopCoe with
      | top => simp
      | coe q =>
        rw [← Nat.cast_add]
        exact (hsub p q).trans (mul_le_mul_right ih _)

/-- **Randomized maximum tail bound for submultiplicative laws on `ℕ∞`.** For any probability (or
zero) measure `ν` on `ℕ∞` with a submultiplicative tail and i.i.d. samples `y : ι → ℕ∞` of law `ν`,
`P(y i₀ > j · max_{i ≠ i₀} y i) ≤ ((j + (Fintype.card ι - 1)).choose j)⁻¹`. -/
theorem measure_pi_mul_sup_lt_le_of_submultiplicative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure ℕ∞) [IsZeroOrProbabilityMeasure ν]
    (hsub : Submultiplicative fun s : ℕ => ν {x | (s : ℕ∞) < x}) (i₀ : ι) (j : ℕ) :
    Measure.pi (fun _ : ι => ν)
        {y | (j : ℕ∞) * (Finset.univ.erase i₀).sup y < y i₀} ≤
      ((j + (Fintype.card ι - 1)).choose j : ℝ≥0∞)⁻¹ := by
  let S : Set (ℕ∞ × ({i : ι // i ≠ i₀} → ℕ∞)) := {p | (j : ℕ∞) * Finset.univ.sup p.snd < p.fst}
  have hpre : MeasurableEquiv.piSplitAt i₀ (fun _ : ι => ℕ∞) ⁻¹' S =
      {y : ι → ℕ∞ | (j : ℕ∞) * (Finset.univ.erase i₀).sup y < y i₀} := by
    ext y
    have hsup : Finset.univ.sup (fun i : {i : ι // i ≠ i₀} => y i.val) =
        (Finset.univ.erase i₀).sup y := by
      refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_erase.mpr
          ⟨i.property, Finset.mem_univ _⟩))
        (Finset.sup_le fun i hi => Finset.le_sup (f := fun k : {k // k ≠ i₀} => y k.val)
          (Finset.mem_univ ⟨i, (Finset.mem_erase.mp hi).left⟩))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, MeasurableEquiv.piSplitAt_apply, hsup]
  have hcard : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
    simp [Fintype.card_subtype_compl]
  rw [← hpre, (TauCeti.measurePreserving_piSplitAt (fun _ : ι => ν) i₀).measure_preimage_equiv S,
    Measure.prod_apply_symm (Set.to_countable S).measurableSet]
  refine (lintegral_mono fun z => ?_).trans
    ((lintegral_measure_setOf_sup_lt_pow_le_inv_choose (ι := {i : ι // i ≠ i₀}) ν
      (Set.to_countable _).measurableSet.nullMeasurableSet j).trans_eq (by rw [hcard]))
  simpa [S] using measure_sum_lt_le_prod_of_submultiplicative ν hsub
    (Finset.univ : Finset (Fin j)) (fun _ => Finset.univ.sup z)

/-- **Randomized sum tail bound for submultiplicative laws on `ℕ∞`.** For any probability (or zero)
measure `ν` on `ℕ∞` with a submultiplicative tail and i.i.d. samples `y : ι → ℕ∞` of law `ν`,
`P(y i₀ > ∑_{i ≠ i₀} y i) ≤ (2⁻¹) ^ (Fintype.card ι - 1)`. -/
theorem measure_pi_sum_lt_le_of_submultiplicative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure ℕ∞) [IsZeroOrProbabilityMeasure ν]
    (hsub : Submultiplicative fun s : ℕ => ν {x | (s : ℕ∞) < x}) (i₀ : ι) :
    Measure.pi (fun _ : ι => ν) {y | ∑ i ∈ Finset.univ.erase i₀, y i < y i₀} ≤
      (2 : ℝ≥0∞)⁻¹ ^ (Fintype.card ι - 1) := by
  have hhalf : ∫⁻ t : ℕ∞, ν {y0 | t < y0} ∂ν ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h1 := lintegral_measure_setOf_sup_lt_pow_le_inv_choose (ι := Fin 1) ν
      (Set.to_countable _).measurableSet.nullMeasurableSet 1
    have huniq := measurePreserving_funUnique ν (Fin 1)
    rw [← huniq.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine (lintegral_congr fun z => ?_).trans_le (h1.trans_eq (by norm_num [Nat.choose]))
    simp [MeasurableEquiv.funUnique]
  let S : Set (ℕ∞ × ({i : ι // i ≠ i₀} → ℕ∞)) := {p | ∑ i, p.snd i < p.fst}
  have hpre : MeasurableEquiv.piSplitAt i₀ (fun _ : ι => ℕ∞) ⁻¹' S =
      {y : ι → ℕ∞ | ∑ i ∈ Finset.univ.erase i₀, y i < y i₀} := by
    ext y
    have hsum : ∑ i : {i : ι // i ≠ i₀}, y i.val = ∑ i ∈ Finset.univ.erase i₀, y i := by
      rw [← Finset.sum_subtype (Finset.univ.erase i₀) (fun i => by simp)]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, MeasurableEquiv.piSplitAt_apply, hsum]
  have hcard : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
    simp [Fintype.card_subtype_compl]
  rw [← hpre, (TauCeti.measurePreserving_piSplitAt (fun _ : ι => ν) i₀).measure_preimage_equiv S,
    Measure.prod_apply_symm (Set.to_countable S).measurableSet]
  calc ∫⁻ z : {i : ι // i ≠ i₀} → ℕ∞, ν {y0 | ∑ i, z i < y0}
          ∂Measure.pi (fun _ : {i : ι // i ≠ i₀} => ν)
      ≤ ∫⁻ z : {i : ι // i ≠ i₀} → ℕ∞, ∏ i, ν {y0 | z i < y0}
          ∂Measure.pi (fun _ : {i : ι // i ≠ i₀} => ν) :=
        lintegral_mono fun z => measure_sum_lt_le_prod_of_submultiplicative ν hsub Finset.univ z
    _ = (∫⁻ t : ℕ∞, ν {y0 | t < y0} ∂ν) ^ (Fintype.card ι - 1) :=
        (TauCeti.lintegral_fintype_prod_eq_prod (f := fun _ t => ν {y0 | t < y0})
          (fun _ : {i : ι // i ≠ i₀} => ν) fun _ => Measurable.of_discrete).trans
          (by simp [hcard])
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (Fintype.card ι - 1) := by gcongr

end MeasureTheory

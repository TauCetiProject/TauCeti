/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.Restrict.Singleton
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Independence.Basic

/-!
# Conditioning a finite product measure

Let `μ` be a finite measure on `α` and `S` a measurable set with `μ S ≠ 0`. Under the product
`Measure.pi fun _ : ι ↦ μ`, the set of coordinates lying outside `S` is random. Fixing it to be
exactly `T`, the coordinates outside `T` become independent with the conditional law `μ[|S]`. This
file records that factorization and the truncation bound it yields. It also records two facts on a
finite product conditioned on an event: its invariance under the permutations of the coordinates
that preserve the event, and the masses of points.

## Main results

* `MeasureTheory.Measure.pi_restrict_eq_pow_smul_pi_cond`: for `μ S ≠ ∞`, the product of copies
  of `μ` restricted to `S` is `μ S ^ card ι` times the product of copies of `μ[|S]`.
* `MeasureTheory.Measure.pi_eq_pow_mul_pi_cond_of_subset_univ_pi`: for a σ-finite measure `μ`,
  `μ S ≠ ∞`, and a set `B ⊆ univ.pi fun _ ↦ S`, the product measure of `B` under `μ`
  equals `μ S ^ card ι` times its product measure under `μ[|S]`.
* `MeasureTheory.Measure.pi_inter_setOf_forall_mem_iff_eq_mul`: for an event `A` that does not
  depend on the coordinates in `T`, the product measure of `A` together with the configuration
  "the coordinates outside `S` are exactly those in `T`" is the measure of the configuration
  times the measure of `A` under `Measure.pi fun _ ↦ μ[|S]`.
* `MeasureTheory.Measure.pi_le_pi_lt_card_add_of_forall_card_le`: an event that forces, for
  each configuration `T` with at most `M` elements, an event `A T` not depending on the
  coordinates in `T`, has probability at most the probability of more than `M` coordinates
  outside `S` plus a uniform bound on the probabilities of the `A T` under the conditional
  product.
* `MeasureTheory.Measure.pi_le_choose_mul_pow_add_of_forall_card_le`: the same bound with the
  probability of more than `M` coordinates outside `S` replaced by
  `(card ι).choose (M + 1) * μ Sᶜ ^ (M + 1)`.
* `MeasureTheory.Measure.pi_le_pi_cond_add_card_mul`: the case `M = 0`, for arbitrary sets: an
  event has probability at most its probability under `Measure.pi fun _ ↦ μ[|S]` plus
  `card ι * μ Sᶜ`.
* `MeasureTheory.Measure.measurePreserving_comp_perm_cond_pi`: conditioning a product of copies of
  `μ` on a set of families that is invariant under a permutation of the coordinates gives a measure
  invariant under this permutation.
* `ProbabilityTheory.cond_pi_real_singleton`: the real mass of a point under a finite product
  measure conditioned on an event `s` is the product of the masses of the coordinates divided by
  the mass of `s` when the point is in `s`, and `0` otherwise.
* `ProbabilityTheory.cond_pi_univ_pi`: a finite product of σ-finite measures conditioned on a box is
  the product of the conditioned factors.
* `ProbabilityTheory.cond_pi_preimage_eval_singleton`: conditioning a finite product of probability
  measures on a value `a` of positive mass of one coordinate has the effect of overwriting that
  coordinate by `a`.

## Implementation notes

This is the conditioning step in the truncation arguments for random vectors with finite
variance entries: Tao and Vu, *Random matrices: the circular law* (2008), Proposition 5.1, and
Bordenave and Chafaï, *Around the circular law* (2012), Lemma 4.13, condition on the set of
large entries of a random vector and apply a concentration inequality to the remaining
entries, whose conditional law is bounded. A union bound over all possible sets `T` would lose
a factor of the number of such sets; conditioning on the exact configuration avoids it, since
the configurations are disjoint. The binomial bound on the number of coordinates outside `S`
comes from `TauCeti.Probability.measure_exists_le_card_filter_mem_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

/-- For a set `S` of finite measure, the product of copies of the restriction of `μ` to `S` is
the product of copies of the conditional law `μ[|S]`, scaled by `μ S` to the power of the number
of factors. -/
theorem pi_restrict_eq_pow_smul_pi_cond (μ : Measure α) (S : Set α) (hμS : μ S ≠ ∞) :
    Measure.pi (fun _ : ι ↦ μ.restrict S) =
      μ S ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ μ[|S]) := by
  have hrestrict : μ.restrict S = (μ S).toNNReal • μ[|S] := by
    rw [ENNReal.smul_def, ENNReal.coe_toNNReal hμS, ProbabilityTheory.measure_smul_cond hμS]
  rw [hrestrict, Measure.pi_smul, Finset.prod_const, Finset.card_univ, ENNReal.smul_def,
    ENNReal.coe_pow, ENNReal.coe_toNNReal hμS]

/-- For a σ-finite measure `μ`, a set `S` of finite measure, and a set
`B ⊆ univ.pi fun _ ↦ S`, the product measure of `B` under `μ` equals `μ S ^ card ι` times its
product measure under the conditional law `μ[|S]`. -/
theorem pi_eq_pow_mul_pi_cond_of_subset_univ_pi (μ : Measure α) [SigmaFinite μ]
    {S : Set α} (hμS : μ S ≠ ∞) {B : Set (ι → α)}
    (hBS : B ⊆ univ.pi fun _ : ι ↦ S) :
    Measure.pi (fun _ : ι ↦ μ) B =
      μ S ^ Fintype.card ι * Measure.pi (fun _ : ι ↦ μ[|S]) B := by
  calc Measure.pi (fun _ : ι ↦ μ) B
      = (Measure.pi fun _ : ι ↦ μ).restrict (univ.pi fun _ : ι ↦ S) B :=
        (Measure.restrict_eq_self _ hBS).symm
    _ = μ S ^ Fintype.card ι * Measure.pi (fun _ : ι ↦ μ[|S]) B := by
        rw [Measure.restrict_pi_pi, pi_restrict_eq_pow_smul_pi_cond μ S hμS, smul_apply,
          smul_eq_mul]

/-- Conditioning a product of copies of `μ` on the exact set `T` of coordinates outside `S`:
for an event `A` that does not depend on the coordinates in `T`, the product measure of
`A` together with this configuration factors as the measure of the configuration times the
probability of `A` when every coordinate has the conditional law `μ[|S]`. -/
theorem pi_inter_setOf_forall_mem_iff_eq_mul (μ : Measure α) [IsFiniteMeasure μ]
    {S : Set α} (hS : MeasurableSet S) (hμS : μ S ≠ 0) (T : Finset ι) {A : Set (ι → α)}
    (hA : MeasurableSet A) (hAT : DependsOn (· ∈ A) (↑T : Set ι)ᶜ) :
    Measure.pi (fun _ : ι ↦ μ) ({x | ∀ j, x j ∈ S ↔ j ∉ T} ∩ A) =
      Measure.pi (fun _ : ι ↦ μ) {x | ∀ j, x j ∈ S ↔ j ∉ T} *
        Measure.pi (fun _ : ι ↦ μ[|S]) A := by
  classical
  -- Split the coordinates into those in `T` and those outside `T`. After the split, `A` is the
  -- cylinder over its trace `A'` on the coordinates outside `T`, and the configuration is the
  -- box `Sᶜ` on `T` times `S` outside `T`. Both product measures factor along the split, and on
  -- the coordinates outside `T` the restriction of `μ` to `S` is `μ S` times `μ[|S]`.
  have := cond_isProbabilityMeasure (μ := μ) hμS
  obtain ⟨a, -⟩ := nonempty_of_measure_ne_zero hμS
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ α) (· ∈ T)
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ) (· ∈ T)
  have he' := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ[|S]) (· ∈ T)
  let A' : Set ({i // i ∉ T} → α) := {y | e.symm (fun _ ↦ a, y) ∈ A}
  have hA' : MeasurableSet A' :=
    hA.preimage (e.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hsymm (y : {i // i ∉ T} → α) (j : ι) (hj : j ∉ T) :
      e.symm (fun _ ↦ a, y) j = y ⟨j, hj⟩ := by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hj]
  have hAeq : A = e ⁻¹' (univ ×ˢ A') := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, true_and, A', mem_ofPred_eq]
    exact (hAT fun j hj ↦ by
      simp [hsymm _ j hj, e, MeasurableEquiv.piEquivPiSubtypeProd_apply]).to_iff
  have hBeq : {x : ι → α | ∀ j, x j ∈ S ↔ j ∉ T} =
      e ⁻¹' ((univ.pi fun _ ↦ Sᶜ) ×ˢ (univ.pi fun _ ↦ S)) := by
    -- The configuration is the box with factor `Sᶜ` on `T` and `S` off `T`, which `e` splits.
    have hbox :
        {x : ι → α | ∀ j, x j ∈ S ↔ j ∉ T} = univ.pi fun j ↦ if j ∈ T then Sᶜ else S := by
      ext x
      simp only [mem_ofPred_eq, mem_univ_pi]
      exact forall_congr' fun j ↦ by split_ifs with hj <;> simp [hj]
    have hsplit : e.symm ⁻¹' (univ.pi fun j ↦ if j ∈ T then Sᶜ else S) =
        (univ.pi fun _ ↦ Sᶜ) ×ˢ (univ.pi fun _ ↦ S) :=
      (Equiv.preimage_piEquivPiSubtypeProd_symm_pi (β := fun _ : ι ↦ α) (· ∈ T) _).trans <|
        congrArg₂ (· ×ˢ ·) (pi_congr rfl fun i _ ↦ ite_eq_left i.property)
          (pi_congr rfl fun i _ ↦ ite_eq_right i.property)
    rw [hbox, ← hsplit, ← preimage_comp, e.symm_comp_self, preimage_id]
  have hcyl : Measure.pi (fun _ : {i // i ∉ T} ↦ μ) ((univ.pi fun _ ↦ S) ∩ A') =
      μ S ^ Fintype.card {i // i ∉ T} * Measure.pi (fun _ : {i // i ∉ T} ↦ μ[|S]) A' := by
    rw [inter_comm, ← Measure.restrict_apply hA', Measure.restrict_pi_pi,
      pi_restrict_eq_pow_smul_pi_cond μ S (measure_ne_top μ S), smul_apply, smul_eq_mul]
  have hmeas₁ : MeasurableSet ((univ.pi fun _ : {i // i ∈ T} ↦ Sᶜ) ×ˢ
      ((univ.pi fun _ : {i // i ∉ T} ↦ S) ∩ A')) :=
    (MeasurableSet.univ_pi fun _ ↦ hS.compl).prod ((MeasurableSet.univ_pi fun _ ↦ hS).inter hA')
  have hmeas₂ : MeasurableSet ((univ.pi fun _ : {i // i ∈ T} ↦ Sᶜ) ×ˢ
      (univ.pi fun _ : {i // i ∉ T} ↦ S)) :=
    (MeasurableSet.univ_pi fun _ ↦ hS.compl).prod (MeasurableSet.univ_pi fun _ ↦ hS)
  have hinter : {x : ι → α | ∀ j, x j ∈ S ↔ j ∉ T} ∩ A = e ⁻¹' ((univ.pi fun _ ↦ Sᶜ) ×ˢ
      ((univ.pi fun _ ↦ S) ∩ A')) := by
    rw [hBeq, hAeq, ← preimage_inter, prod_inter_prod, inter_univ]
  -- The measures of the intersection, of the configuration and of `A` under the conditional
  -- product, each computed along the split.
  have h₁ := he.measure_preimage hmeas₁.nullMeasurableSet
  have h₂ := he.measure_preimage hmeas₂.nullMeasurableSet
  have h₃ := he'.measure_preimage (MeasurableSet.univ.prod hA').nullMeasurableSet
  rw [Measure.prod_prod] at h₁ h₂ h₃
  rw [hinter, h₁, hcyl, hBeq, h₂, hAeq, h₃, measure_univ, one_mul, mul_assoc]
  simp only [Measure.pi_pi, Finset.prod_const, Finset.card_univ]

open scoped Classical in
/-- Truncation by conditioning on the set of large coordinates. Let `E` be an event in the
product of copies of `μ` such that, on `E`, whenever the set `T` of coordinates outside `S`
has at most `M` elements, the event `A T` occurs, where `A T` does not depend on the
coordinates in `T`. If each such `A T` has probability at most `b` when every coordinate has
the conditional law `μ[|S]`, then `E` has probability at most `b` plus the probability that
more than `M` coordinates lie outside `S`. -/
theorem pi_le_pi_lt_card_add_of_forall_card_le (μ : Measure α) [IsProbabilityMeasure μ]
    {S : Set α} (hS : MeasurableSet S) (hμS : μ S ≠ 0) (M : ℕ) {E : Set (ι → α)}
    (A : Finset ι → Set (ι → α)) (hA : ∀ T : Finset ι, T.card ≤ M → MeasurableSet (A T))
    (hAT : ∀ T : Finset ι, T.card ≤ M → DependsOn (· ∈ A T) (↑T : Set ι)ᶜ)
    (hEA : ∀ x ∈ E, (Finset.univ.filter fun j ↦ x j ∉ S).card ≤ M →
      x ∈ A (Finset.univ.filter fun j ↦ x j ∉ S))
    {b : ℝ≥0∞} (hb : ∀ T : Finset ι, T.card ≤ M → Measure.pi (fun _ : ι ↦ μ[|S]) (A T) ≤ b) :
    Measure.pi (fun _ : ι ↦ μ) E ≤
      Measure.pi (fun _ : ι ↦ μ) {x | M < (Finset.univ.filter fun j ↦ x j ∉ S).card} + b := by
  let J (x : ι → α) : Finset ι := Finset.univ.filter fun j ↦ x j ∉ S
  let B (T : Finset ι) : Set (ι → α) := {x | ∀ j, x j ∈ S ↔ j ∉ T}
  let Ts := (Finset.univ : Finset (Finset ι)).filter fun T ↦ T.card ≤ M
  have hB (T : Finset ι) : B T = {x | J x = T} := by
    ext x
    simp only [B, J, mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact forall_congr' fun j ↦ by tauto
  have hBm (T : Finset ι) : MeasurableSet (B T) := by
    simp only [B, ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j hS).iff (.const (j ∉ T))
  have hcover : E ⊆ {x | M < (J x).card} ∪ ⋃ T ∈ Ts, B T ∩ A T := by
    intro x hx
    by_cases hM : M < (J x).card
    · exact Or.inl hM
    · refine Or.inr (mem_iUnion₂.2 ⟨J x, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        not_lt.1 hM⟩, ?_, hEA x hx (not_lt.1 hM)⟩)
      rw [hB, mem_ofPred_eq]
  have hdisj : (Ts : Set (Finset ι)).PairwiseDisjoint B := by
    convert Set.pairwiseDisjoint_fiber J (Ts : Set (Finset ι)) using 1
    exact funext hB
  calc Measure.pi (fun _ : ι ↦ μ) E
      ≤ Measure.pi (fun _ : ι ↦ μ) {x | M < (J x).card} +
          Measure.pi (fun _ : ι ↦ μ) (⋃ T ∈ Ts, B T ∩ A T) :=
        (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ Measure.pi (fun _ : ι ↦ μ) {x | M < (J x).card} +
          ∑ T ∈ Ts, Measure.pi (fun _ : ι ↦ μ) (B T) * b := by
        gcongr
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun T hT ↦ ?_)
        have hT := (Finset.mem_filter.1 hT).2
        rw [pi_inter_setOf_forall_mem_iff_eq_mul μ hS hμS T (hA T hT) (hAT T hT)]
        gcongr
        exact hb T hT
    _ ≤ Measure.pi (fun _ : ι ↦ μ) {x | M < (J x).card} + b := by
        gcongr
        rw [← Finset.sum_mul, ← measure_biUnion_finset hdisj fun T _ ↦ hBm T]
        exact mul_le_of_le_one_left' prob_le_one

open scoped Classical in
/-- Truncation by conditioning on the set of large coordinates, with the number of large
coordinates bounded by the union bound over `(M + 1)`-element sets of coordinates: under the
hypotheses of `MeasureTheory.Measure.pi_le_pi_lt_card_add_of_forall_card_le`, the event `E` has
probability at most `(card ι).choose (M + 1) * μ Sᶜ ^ (M + 1) + b`. -/
theorem pi_le_choose_mul_pow_add_of_forall_card_le (μ : Measure α) [IsProbabilityMeasure μ]
    {S : Set α} (hS : MeasurableSet S) (hμS : μ S ≠ 0) (M : ℕ) {E : Set (ι → α)}
    (A : Finset ι → Set (ι → α)) (hA : ∀ T : Finset ι, T.card ≤ M → MeasurableSet (A T))
    (hAT : ∀ T : Finset ι, T.card ≤ M → DependsOn (· ∈ A T) (↑T : Set ι)ᶜ)
    (hEA : ∀ x ∈ E, (Finset.univ.filter fun j ↦ x j ∉ S).card ≤ M →
      x ∈ A (Finset.univ.filter fun j ↦ x j ∉ S))
    {b : ℝ≥0∞} (hb : ∀ T : Finset ι, T.card ≤ M → Measure.pi (fun _ : ι ↦ μ[|S]) (A T) ≤ b) :
    Measure.pi (fun _ : ι ↦ μ) E ≤
      ((Fintype.card ι).choose (M + 1) : ℝ≥0∞) * μ Sᶜ ^ (M + 1) + b := by
  refine (pi_le_pi_lt_card_add_of_forall_card_le μ hS hμS M A hA hAT hEA hb).trans ?_
  gcongr
  have hind : iIndepSet (fun j : ι ↦ (fun x : ι → α ↦ x j) ⁻¹' Sᶜ)
      (Measure.pi fun _ : ι ↦ μ) :=
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).iIndepSet_preimage
      fun _ ↦ hS.compl
  have hcount := TauCeti.Probability.measure_exists_le_card_filter_mem_le (ι := Unit)
    (fun _ j ↦ (fun x : ι → α ↦ x j) ⁻¹' Sᶜ) (fun _ ↦ hind) (p := μ Sᶜ)
    (fun _ j ↦ ((measurePreserving_eval (fun _ : ι ↦ μ) j).measure_preimage
      hS.compl.nullMeasurableSet).le) (M + 1)
  calc Measure.pi (fun _ : ι ↦ μ) {x | M < (Finset.univ.filter fun j ↦ x j ∉ S).card}
      = Measure.pi (fun _ : ι ↦ μ) {x | ∃ _ : Unit, M + 1 ≤
          (Finset.univ.filter fun j ↦ x ∈ (fun x : ι → α ↦ x j) ⁻¹' Sᶜ).card} := by
        simp only [mem_preimage, mem_compl_iff, exists_const, Nat.lt_iff_add_one_le]
    _ ≤ _ := hcount
    _ = _ := by rw [Fintype.sum_unique]

/-- **Truncating every coordinate.** Replacing the law `μ` of each of the i.i.d. coordinates by
its conditioning `μ[|S]` on a set `S` lowers the probability of an event by at most
`card ι * μ Sᶜ`, the union bound on the probability that some coordinate leaves `S`. Neither the
event nor `S` need be measurable. -/
theorem pi_le_pi_cond_add_card_mul (μ : Measure α) [IsProbabilityMeasure μ] (S : Set α)
    (E : Set (ι → α)) :
    Measure.pi (fun _ : ι ↦ μ) E ≤ Measure.pi (fun _ : ι ↦ μ[|S]) E + Fintype.card ι * μ Sᶜ := by
  classical
  -- Pass to a measurable hull `S'` of `S`, which has the same conditional law and a smaller
  -- complement, and to a measurable hull `E'` of `E` for the conditioned product.
  set S' := toMeasurable μ S
  have hS' : MeasurableSet S' := measurableSet_toMeasurable μ S
  have hcompl : μ S'ᶜ ≤ μ Sᶜ := measure_mono (compl_subset_compl.2 (subset_toMeasurable μ S))
  set E' := toMeasurable (Measure.pi fun _ : ι ↦ μ[|S']) E
  have hE' : MeasurableSet E' := measurableSet_toMeasurable _ E
  rw [← cond_toMeasurable_eq, ← measure_toMeasurable (μ := Measure.pi fun _ : ι ↦ μ[|S']) E]
  suffices h : Measure.pi (fun _ : ι ↦ μ) E' ≤
      Measure.pi (fun _ : ι ↦ μ[|S']) E' + Fintype.card ι * μ S'ᶜ from
    (measure_mono (subset_toMeasurable _ E)).trans (h.trans (by gcongr))
  rcases eq_or_ne (μ S') 0 with h0 | h0
  · -- If `S` is null, the bound is trivial unless there are no coordinates at all, in which case
    -- both product measures are the point mass on the unique point.
    rcases isEmpty_or_nonempty ι with hι | hι
    · rw [Measure.pi_of_empty, Measure.pi_of_empty]
      exact le_self_add
    · have h1 : μ S'ᶜ = 1 := by rw [prob_compl_eq_one_sub hS', h0, tsub_zero]
      calc Measure.pi (fun _ : ι ↦ μ) E' ≤ 1 := prob_le_one
        _ ≤ Fintype.card ι * μ S'ᶜ := by
            rw [h1, mul_one]
            exact_mod_cast Fintype.card_pos
        _ ≤ _ := le_add_self
  -- Otherwise this is the case `M = 0` of the conditioning bound, where the only configuration
  -- of at most `0` coordinates outside `S'` is the empty one.
  have h := pi_le_choose_mul_pow_add_of_forall_card_le μ hS' h0 0 (E := E') (fun _ ↦ E')
    (fun _ _ ↦ hE') (fun T hT ↦ ?_) (fun x hx _ ↦ hx) (fun _ _ ↦ le_rfl)
  · simp only [zero_add, Nat.choose_one_right, pow_one] at h
    exact h.trans_eq (add_comm _ _)
  · rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hT), Finset.coe_empty, compl_empty]
    exact dependsOn_univ _

/-- **Exchangeability of conditioned independent coordinates.** Let `S` be a set of families
`x : ι → α` that is invariant under the permutation `e` of the coordinates. Then this permutation
preserves the product of copies of `μ` conditioned on `S`. The measure `μ` is arbitrary and `S` need
not be measurable. -/
theorem measurePreserving_comp_perm_cond_pi (μ : Measure α) (e : Equiv.Perm ι) {S : Set (ι → α)}
    (hS : ∀ x, x ∘ e ∈ S ↔ x ∈ S) :
    MeasurePreserving (fun x : ι → α ↦ x ∘ e)
      (Measure.pi fun _ : ι ↦ μ)[|S] (Measure.pi fun _ : ι ↦ μ)[|S] := by
  have hpi : (Measure.pi fun _ : ι ↦ μ).map (fun x : ι → α ↦ x ∘ e) = Measure.pi fun _ : ι ↦ μ :=
    (TauCeti.measurePreserving_pi_comp_equiv (fun _ : ι ↦ μ) e).map_eq
  have hemb : MeasurableEmbedding fun x : ι → α ↦ x ∘ e :=
    MeasurableEquiv.coe_arrowCongr'_symm_refl (β := α) e ▸
      (MeasurableEquiv.arrowCongr' e.symm (.refl α)).measurableEmbedding
  have hpre : (fun x : ι → α ↦ x ∘ e) ⁻¹' S = S := Set.ext hS
  refine ⟨hemb.measurable, ?_⟩
  conv_lhs => rw [← hpre]
  rw [hemb.map_cond_preimage, hpi]

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- The real mass of a point `w` under a finite product of σ-finite measures conditioned on an
event `s` is the product of the real masses of the coordinates of `w` divided by the real mass
of `s` when `w ∈ s`, and `0` otherwise. The event `s` need not be measurable. -/
theorem cond_pi_real_singleton {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (s : Set (∀ i, α i)) (w : ∀ i, α i)
    [Decidable (w ∈ s)] :
    (Measure.pi μ)[|s].real {w} =
      if w ∈ s then (∏ i, (μ i).real {w i}) / (Measure.pi μ).real s else 0 := by
  rw [cond_real_singleton]
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

/-- Conditioning a finite product of σ-finite measures on a measurable box `univ.pi s` conditions
each factor on its side: the conditional law is the product of the laws `(μ i)[|s i]`. If some side
has measure zero or infinity, both measures are zero. -/
theorem cond_pi_univ_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {s : ∀ i, Set (α i)} (hs : ∀ i, MeasurableSet (s i)) :
    (Measure.pi μ)[|univ.pi s] = Measure.pi fun i ↦ (μ i)[|s i] := by
  refine (Measure.pi_eq fun t _ ↦ ?_).symm
  simp_rw [cond_apply (.univ_pi hs), cond_apply (hs _), ← pi_inter_distrib, Measure.pi_pi]
  by_cases h0 : ∃ i, μ i (s i) = 0
  · obtain ⟨i, hi⟩ := h0
    have hit : μ i (s i ∩ t i) = 0 := measure_inter_null_of_null_left _ hi
    have hprod : ∏ i, μ i (s i ∩ t i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hit
    rw [hprod, mul_zero]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hit, mul_zero])).symm
  · rw [ENNReal.prod_inv_distrib fun i _ _ _ _ ↦ .inl (not_exists.1 h0 i),
      ← Finset.prod_mul_distrib]

/-- Conditioning a finite product of probability measures on the event that the `i`-th coordinate
is a point `a` of positive mass overwrites the `i`-th coordinate by `a` and keeps the law of the
others. -/
theorem cond_pi_preimage_eval_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {i : ι} {a : α i} (hm : MeasurableSet {a}) (ha : μ i {a} ≠ 0) :
    (Measure.pi μ)[|Function.eval i ⁻¹' {a}] =
      (Measure.pi μ).map fun x ↦ Function.update x i a := by
  have hdirac : (μ i)[|{a}] = Measure.dirac a := by
    rw [cond, Measure.inv_smul_restrict_singleton _ ha (measure_ne_top _ _)]
  have hbox (j : ι) : MeasurableSet (Function.update (fun j ↦ (univ : Set (α j))) i {a} j) := by
    rcases eq_or_ne j i with rfl | hj
    · simpa using hm
    · simp [hj]
  have hfactor : (fun j ↦ (μ j)[|Function.update (fun j ↦ (univ : Set (α j))) i {a} j]) =
      Function.update μ i (Measure.dirac a) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hdirac]
    · simp [hj]
  rw [← univ_pi_update_univ, cond_pi_univ_pi μ hbox, hfactor,
    ← (TauCeti.measurePreserving_update_prod_pi_update μ i (Measure.dirac a)).map_eq,
    Measure.prod_dirac, Measure.map_map measurable_update' (by fun_prop), Function.comp_def]

end ProbabilityTheory

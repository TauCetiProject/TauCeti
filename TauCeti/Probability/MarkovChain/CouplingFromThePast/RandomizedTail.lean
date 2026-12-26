/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.MarkovChain.CouplingFromThePast.Coalescence
import Mathlib.Data.Finset.Powerset
import Mathlib.Probability.Independence.InfinitePi

/-!
# Randomized tail bounds for independent backward coalescence times

For an update `f : S → ξ → S` and independent identically distributed noise sequences
`k ↦ U (i, k)` (`i : Fin (m + 1)`), let `T_i = backwardCoalescenceTime f (fun k => U (i, k) ω)` be
the backward coalescence time of row `i`. No monotonicity and no Markov kernel representation are
assumed; the only measurability assumption is that `backwardCoalescenceTime f` is almost everywhere
measurable under the product law `Measure.infinitePi (fun _ : ℕ => ρ)` (which holds automatically
via `TauCeti.Probability.measurable_backwardCoalescenceTime` on any countable state space with
measurable singletons and jointly measurable `f`).

Because the backward composition `F_{s + t}` is constant as soon as either its first `s` maps or
its remaining `t` maps compose to a constant map, the common law `ν` of the coalescence times `T_i`
on `ℕ∞` has a submultiplicative tail: `ν {x | s + t < x} ≤ ν {x | s < x} * ν {x | t < x}`.
Combining submultiplicativity with order-statistics symmetry for independent identically
distributed samples yields Propp and Wilson's randomized tail bounds:

* `P(T₀ > j · max(T₁, …, T_m)) ≤ 1 / (j + m).choose j` for every `j : ℕ`,
* `P(T₀ > T₁ + ⋯ + T_m) ≤ (1 / 2) ^ m`.

Here products, maxima, and sums are taken in `ℕ∞`, with the empty maximum equal to `0` and the
empty sum equal to `0`.

## Main statements

* `TauCeti.Probability.measure_pi_forall_lt_le_inv_choose`: under a finite i.i.d. product on a
  measurable preorder, the probability that the coordinates in a subset `A` of size `k` strictly
  exceed all coordinates outside `A` is at most `(n.choose k)⁻¹`.
* `TauCeti.Probability.measure_pi_mul_sup_lt_le_of_submultiplicative`,
  `TauCeti.Probability.measure_pi_sum_lt_le_of_submultiplicative`: the two randomized tail bounds
  for any probability measure on `ℕ∞` with a submultiplicative tail.
* `TauCeti.Probability.measure_mul_sup_lt_backwardCoalescenceTime_le`,
  `TauCeti.Probability.measureReal_mul_sup_lt_backwardCoalescenceTime_le`: Propp and Wilson's
  randomized maximum tail bound `P(T₀ > j · max(T₁, …, T_m)) ≤ 1 / C(j + m, j)` in `ℝ≥0∞` and `ℝ`.
* `TauCeti.Probability.measure_sum_lt_backwardCoalescenceTime_le`,
  `TauCeti.Probability.measureReal_sum_lt_backwardCoalescenceTime_le`: Propp and Wilson's
  randomized sum tail bound `P(T₀ > T₁ + ⋯ + T_m) ≤ (1 / 2) ^ m` in `ℝ≥0∞` and `ℝ`.

## References

* J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to
  statistical mechanics*, Random Structures Algorithms 9 (1996), 223–252, Section 5.1, Theorems 6
  and 8 and the estimates following Lemma 7.
-/

public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped ENNReal

namespace TauCeti.Probability

/-! ### Order-statistics symmetry for finite i.i.d. products -/

section OrderStatistics

/-- Two subsets of `Fin n` of the same cardinality are related by a permutation of `Fin n`. -/
private theorem exists_perm_mem_iff_of_card_eq {n : ℕ} {A B : Finset (Fin n)}
    (hcard : B.card = A.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ A ↔ i ∈ B := by
  have h1 : Fintype.card {i : Fin n // i ∈ B} = Fintype.card {i : Fin n // i ∈ A} := by
    simpa only [Fintype.card_coe] using hcard
  have h2 : Fintype.card {i : Fin n // i ∉ B} = Fintype.card {i : Fin n // i ∉ A} := by
    simp [Fintype.card_subtype_compl, h1]
  let e1 := Fintype.equivOfCardEq h1
  let e2 := Fintype.equivOfCardEq h2
  refine ⟨(Equiv.sumCompl (· ∈ B)).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl (· ∈ A))),
    fun i => ?_⟩
  by_cases hi : i ∈ B
  · simp [Equiv.sumCompl_symm_apply_of_pos hi, (e1 ⟨i, hi⟩).property, hi]
  · simp [Equiv.sumCompl_symm_apply_of_neg hi, (e2 ⟨i, hi⟩).property, hi]

/-- The events that a `k`-element subset of coordinates strictly exceeds all other coordinates
are pairwise disjoint over `k`-element subsets of `Fin n`. -/
private theorem pairwiseDisjoint_forall_lt {α : Type*} [Preorder α] {n k : ℕ} :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n)) : Set (Finset (Fin n)))).PairwiseDisjoint
      fun B => {x : Fin n → α | ∀ a ∈ B, ∀ b ∉ B, x b < x a} := by
  intro B hB C hC hBC
  have hcardB : B.card = k := (Finset.mem_powersetCard.mp hB).right
  have hcardC : C.card = k := (Finset.mem_powersetCard.mp hC).right
  have hnotBC : ¬ B ⊆ C := fun h => hBC (Finset.eq_of_subset_of_card_le h (by omega))
  have hnotCB : ¬ C ⊆ B := fun h => hBC.symm (Finset.eq_of_subset_of_card_le h (by omega))
  obtain ⟨a, haB, haC⟩ := Finset.not_subset.mp hnotBC
  obtain ⟨b, hbC, hbB⟩ := Finset.not_subset.mp hnotCB
  exact Set.disjoint_left.mpr fun x hxB hxC => lt_asymm (hxB a haB b hbB) (hxC b hbC a haC)

/-- Under a finite i.i.d. product, two subsets of `Fin n` of the same cardinality have the same
probability of being the strict top coordinates. -/
private theorem measure_pi_forall_lt_eq_of_card_eq {α : Type*} [Preorder α] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} {A B : Finset (Fin n)}
    (hcard : B.card = A.card) :
    Measure.pi (fun _ : Fin n => ν) {x | ∀ a ∈ B, ∀ b ∉ B, x b < x a} =
      Measure.pi (fun _ : Fin n => ν) {x | ∀ a ∈ A, ∀ b ∉ A, x b < x a} := by
  obtain ⟨σ, hσ⟩ := exists_perm_mem_iff_of_card_eq hcard
  have happ (x : Fin n → α) (i : Fin n) :
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) σ x i = x (σ.symm i) := by
    simpa only [Equiv.apply_symm_apply] using
      MeasurableEquiv.piCongrLeft_apply_apply (e := σ) (β := fun _ => α) (x := x) (i := σ.symm i)
  have hpre : MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) σ ⁻¹'
      {x | ∀ a ∈ A, ∀ b ∉ A, x b < x a} = {x | ∀ a ∈ B, ∀ b ∉ B, x b < x a} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, happ]
    refine ⟨fun h a ha b hb => ?_, fun h a ha b hb => ?_⟩
    · simpa only [Equiv.symm_apply_apply] using h (σ a) ((hσ a).mpr ha) (σ b) (mt (hσ b).mp hb)
    · exact h (σ.symm a) ((hσ (σ.symm a)).mp (by simpa using ha))
        (σ.symm b) (mt (hσ (σ.symm b)).mpr (by simpa using hb))
  rw [← hpre]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n => ν) σ).measure_preimage_equiv _

/-- **Order-statistics symmetry bound.** Under the product of `n` copies of a probability measure
`ν` on a preorder whose strict order relation is measurable in the product σ-algebra, the event
that every coordinate in a subset `A` of size `k` strictly exceeds every coordinate outside `A`
has probability at most `(n.choose k)⁻¹`. -/
theorem measure_pi_forall_lt_le_inv_choose {α : Type*} [Preorder α] [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (hlt : MeasurableSet {p : α × α | p.fst < p.snd})
    {n : ℕ} (A : Finset (Fin n)) :
    Measure.pi (fun _ : Fin n => ν) {x | ∀ a ∈ A, ∀ b ∉ A, x b < x a} ≤
      (n.choose A.card : ℝ≥0∞)⁻¹ := by
  let μ : Measure (Fin n → α) := Measure.pi fun _ : Fin n => ν
  let E (B : Finset (Fin n)) : Set (Fin n → α) := {x | ∀ a ∈ B, ∀ b ∉ B, x b < x a}
  let Q : Finset (Finset (Fin n)) := Finset.powersetCard A.card Finset.univ
  have hmeas (B : Finset (Fin n)) : MeasurableSet (E B) := by
    have hEq : E B = ⋂ a ∈ B, ⋂ b ∈ Bᶜ,
        (fun x : Fin n → α => (x b, x a)) ⁻¹' {p : α × α | p.fst < p.snd} := by
      ext x
      simp [E]
    rw [hEq]
    exact MeasurableSet.biInter B.countable_toSet fun a _ =>
      MeasurableSet.biInter Bᶜ.countable_toSet fun b _ =>
        hlt.preimage ((measurable_pi_apply b).prodMk (measurable_pi_apply a))
  have hsum : (n.choose A.card : ℝ≥0∞) * μ (E A) ≤ 1 := by
    calc (n.choose A.card : ℝ≥0∞) * μ (E A)
        = ∑ B ∈ Q, μ (E B) := by
            rw [Finset.sum_congr rfl fun B hB =>
                measure_pi_forall_lt_eq_of_card_eq ν (Finset.mem_powersetCard.mp hB).right,
              Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_fin]
      _ = μ (⋃ B ∈ Q, E B) :=
            (measure_biUnion_finset pairwiseDisjoint_forall_lt fun B _ => hmeas B).symm
      _ ≤ 1 := prob_le_one
  have hpos : (n.choose A.card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by simpa using Finset.card_le_univ A)).ne'
  rw [← one_div, ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]
  exact hsum

end OrderStatistics

/-! ### Tail bounds for submultiplicative probability measures on `ℕ∞` -/

section Submultiplicative

/-- A submultiplicative tail on `ℕ∞` satisfies `ν {x | j * k < x} ≤ ν {x | k < x} ^ j` for all
`j : ℕ` and `k : ℕ∞`. -/
private theorem measure_mul_lt_le_pow_of_submultiplicative (ν : Measure ℕ∞)
    [IsProbabilityMeasure ν]
    (hsub : ∀ s t : ℕ, ν {x | ((s + t : ℕ) : ℕ∞) < x} ≤
      ν {x | (s : ℕ∞) < x} * ν {x | (t : ℕ∞) < x}) (j : ℕ) (k : ℕ∞) :
    ν {x | (j : ℕ∞) * k < x} ≤ ν {x | k < x} ^ j := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact prob_le_one
  | succ j ih =>
    induction k using ENat.recTopCoe with
    | top =>
      simp
    | coe n =>
      have hmul : ((j + 1 : ℕ) : ℕ∞) * (n : ℕ∞) = ((n + j * n : ℕ) : ℕ∞) := by
        push_cast
        ring
      rw [hmul, pow_succ']
      refine (hsub n (j * n)).trans ?_
      gcongr
      simpa only [Nat.cast_mul] using ih

/-- A submultiplicative tail on `ℕ∞` satisfies
`ν {x | ∑ i, z i < x} ≤ ∏ i, ν {x | z i < x}` for every finite tuple `z : Fin m → ℕ∞`. -/
private theorem measure_sum_lt_le_prod_of_submultiplicative (ν : Measure ℕ∞)
    [IsProbabilityMeasure ν]
    (hsub : ∀ s t : ℕ, ν {x | ((s + t : ℕ) : ℕ∞) < x} ≤
      ν {x | (s : ℕ∞) < x} * ν {x | (t : ℕ∞) < x}) :
    ∀ {m : ℕ} (z : Fin m → ℕ∞),
      ν {x | ∑ i : Fin m, z i < x} ≤ ∏ i : Fin m, ν {x | z i < x}
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty]
    exact prob_le_one
  | m + 1, z => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    generalize ha : z 0 = a
    generalize hb : ∑ i : Fin m, z i.succ = b
    cases a using ENat.recTopCoe with
    | top => simp
    | coe p =>
      cases b using ENat.recTopCoe with
      | top => simp
      | coe q =>
        rw [← Nat.cast_add]
        refine (hsub p q).trans ?_
        gcongr
        rw [← hb]
        exact measure_sum_lt_le_prod_of_submultiplicative ν hsub (fun i => z i.succ)

/-- Under the product of `m` copies of a probability measure on `ℕ∞`, the lower Lebesgue integral of
a product of identical coordinate functions is the `m`-th power of the one-dimensional integral. -/
private theorem lintegral_pi_prod_eq_pow (ν : Measure ℕ∞) [IsProbabilityMeasure ν]
    (g : ℕ∞ → ℝ≥0∞) :
    ∀ m : ℕ, ∫⁻ z : Fin m → ℕ∞, ∏ i : Fin m, g (z i) ∂Measure.pi (fun _ : Fin m => ν) =
      (∫⁻ t, g t ∂ν) ^ m
  | 0 => by
    simp
  | m + 1 => by
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    have hfun : (fun p : ℕ∞ × (Fin m → ℕ∞) =>
        ∏ i : Fin (m + 1), g ((MeasurableEquiv.piFinSuccAbove (fun _ => ℕ∞) 0).symm p i)) =
        fun p => g p.fst * ∏ i : Fin m, g (p.snd i) := by
      funext ⟨a, z⟩
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    rw [hfun]
    calc ∫⁻ p : ℕ∞ × (Fin m → ℕ∞), g p.fst * ∏ i : Fin m, g (p.snd i)
            ∂ν.prod (Measure.pi fun _ : Fin m => ν)
        = (∫⁻ a : ℕ∞, g a ∂ν) *
            ∫⁻ z : Fin m → ℕ∞, ∏ i : Fin m, g (z i) ∂Measure.pi (fun _ : Fin m => ν) :=
          lintegral_prod_mul (f := g) (g := fun z : Fin m → ℕ∞ => ∏ i, g (z i))
            Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      _ = (∫⁻ t, g t ∂ν) ^ (m + 1) := by
          rw [lintegral_pi_prod_eq_pow ν g m, pow_succ']

/-- Splitting `Fin (j + m) → ℕ∞` into `(Fin j → ℕ∞) × (Fin m → ℕ∞)` identifies the event that the
first `j` coordinates strictly exceed the last `m` with the subset event for `Fin.castAdd m`. -/
private theorem preimage_split_forall_lt (j m : ℕ) :
    ((MeasurableEquiv.piCongrLeft (fun _ : Fin (j + m) => ℕ∞) finSumFinEquiv).symm.trans
        (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin j ⊕ Fin m => ℕ∞)) ⁻¹'
      {p : (Fin j → ℕ∞) × (Fin m → ℕ∞) | ∀ a : Fin j, ∀ b : Fin m, p.snd b < p.fst a} =
      {x : Fin (j + m) → ℕ∞ |
        ∀ a ∈ Finset.univ.map (Fin.castAddEmb m),
          ∀ b ∉ Finset.univ.map (Fin.castAddEmb m), x b < x a} := by
  let e : (Fin (j + m) → ℕ∞) ≃ᵐ (Fin j → ℕ∞) × (Fin m → ℕ∞) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (j + m) => ℕ∞) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin j ⊕ Fin m => ℕ∞)
  have he1 (x : Fin (j + m) → ℕ∞) (a : Fin j) : (e x).fst a = x (Fin.castAdd m a) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (e := finSumFinEquiv) (β := fun _ => ℕ∞)
      (x := (MeasurableEquiv.piCongrLeft (fun _ : Fin (j + m) => ℕ∞) finSumFinEquiv).symm x)
      (i := Sum.inl a)
    simpa [e, MeasurableEquiv.coe_sumPiEquivProdPi] using h.symm
  have he2 (x : Fin (j + m) → ℕ∞) (b : Fin m) : (e x).snd b = x (Fin.natAdd j b) := by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (e := finSumFinEquiv) (β := fun _ => ℕ∞)
      (x := (MeasurableEquiv.piCongrLeft (fun _ : Fin (j + m) => ℕ∞) finSumFinEquiv).symm x)
      (i := Sum.inr b)
    simpa [e, MeasurableEquiv.coe_sumPiEquivProdPi] using h.symm
  ext x
  change (∀ a : Fin j, ∀ b : Fin m, (e x).snd b < (e x).fst a) ↔ _
  simp only [he1, he2, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.castAddEmb_apply]
  refine ⟨fun h a ⟨a', ha'⟩ b hb => ?_, fun h a b => h _ ⟨a, rfl⟩ _ ?_⟩
  · have hjb : j ≤ b.val := by
      by_contra hlt
      exact hb ⟨⟨b.val, Nat.lt_of_not_ge hlt⟩, Fin.ext rfl⟩
    let b' : Fin m := ⟨b.val - j, by omega⟩
    have hb' : Fin.natAdd j b' = b := Fin.ext (by simp [b']; omega)
    simpa only [ha', hb'] using h a' b'
  · rintro ⟨a', ha'⟩
    have hval := congrArg Fin.val ha'
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    have := a'.isLt
    omega

/-- For `m ≥ 1` i.i.d. samples `z : Fin m → ℕ∞` with law `ν`, the expectation of
`ν {t | max z < t} ^ j` is at most `((j + m).choose j)⁻¹`. -/
private theorem lintegral_measure_Ioi_sup_pow_le_inv_choose (ν : Measure ℕ∞)
    [IsProbabilityMeasure ν] {m : ℕ} (hm : m ≠ 0) (j : ℕ) :
    ∫⁻ z : Fin m → ℕ∞, ν {t | Finset.univ.sup z < t} ^ j ∂Measure.pi (fun _ : Fin m => ν) ≤
      ((j + m).choose j : ℝ≥0∞)⁻¹ := by
  have hpow (z : Fin m → ℕ∞) :
      ν {t | Finset.univ.sup z < t} ^ j =
        Measure.pi (fun _ : Fin j => ν) {w : Fin j → ℕ∞ | ∀ a : Fin j, ∀ b : Fin m, z b < w a} := by
    have hset : {w : Fin j → ℕ∞ | ∀ a : Fin j, ∀ b : Fin m, z b < w a} =
        Set.univ.pi fun _ : Fin j => {t | Finset.univ.sup z < t} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
      refine forall_congr' fun a => ?_
      let b0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      exact ⟨fun h => (Finset.sup_lt_iff (bot_le.trans_lt (h b0))).mpr fun b _ => h b,
        fun h b => (Finset.le_sup (Finset.mem_univ b)).trans_lt h⟩
    rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let S : Set ((Fin j → ℕ∞) × (Fin m → ℕ∞)) := {p | ∀ a : Fin j, ∀ b : Fin m, p.snd b < p.fst a}
  have hprod : ∫⁻ z : Fin m → ℕ∞, ν {t | Finset.univ.sup z < t} ^ j
      ∂Measure.pi (fun _ : Fin m => ν) =
      ((Measure.pi fun _ : Fin j => ν).prod (Measure.pi fun _ : Fin m => ν)) S := by
    rw [Measure.prod_apply_symm (Set.to_countable S).measurableSet]
    refine lintegral_congr fun z => ?_
    exact hpow z
  let e : (Fin (j + m) → ℕ∞) ≃ᵐ (Fin j → ℕ∞) × (Fin m → ℕ∞) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (j + m) => ℕ∞) finSumFinEquiv).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin j ⊕ Fin m => ℕ∞)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (j + m) => ν)
      ((Measure.pi fun _ : Fin j => ν).prod (Measure.pi fun _ : Fin m => ν)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin j ⊕ Fin m => ν)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin (j + m) => ν) finSumFinEquiv).symm
  rw [hprod, ← he.measure_preimage_equiv S, preimage_split_forall_lt]
  have hcard : (Finset.univ.map (Fin.castAddEmb m) : Finset (Fin (j + m))).card = j := by simp
  exact (measure_pi_forall_lt_le_inv_choose ν (Set.to_countable _).measurableSet
    (Finset.univ.map (Fin.castAddEmb m))).trans_eq (by rw [hcard])

/-- **Randomized maximum tail bound for submultiplicative laws on `ℕ∞`.** For any probability
measure `ν` on `ℕ∞` with a submultiplicative tail and i.i.d. samples `y 0, …, y m` of law `ν`,
`P(y 0 > j · max(y 1, …, y m)) ≤ ((j + m).choose j)⁻¹`. -/
theorem measure_pi_mul_sup_lt_le_of_submultiplicative (ν : Measure ℕ∞) [IsProbabilityMeasure ν]
    (hsub : ∀ s t : ℕ, ν {x | ((s + t : ℕ) : ℕ∞) < x} ≤
      ν {x | (s : ℕ∞) < x} * ν {x | (t : ℕ∞) < x}) (m j : ℕ) :
    Measure.pi (fun _ : Fin (m + 1) => ν)
        {y | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m => y i.succ) < y 0} ≤
      ((j + m).choose j : ℝ≥0∞)⁻¹ := by
  by_cases hm : m = 0
  · subst hm
    simp only [add_zero, Nat.choose_self, Nat.cast_one, inv_one]
    exact prob_le_one
  let S : Set (ℕ∞ × (Fin m → ℕ∞)) := {p | (j : ℕ∞) * Finset.univ.sup p.snd < p.fst}
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
  have hpre : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ∞) 0 ⁻¹' S =
      {y | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m => y i.succ) < y 0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  rw [← hpre, hmp.measure_preimage_equiv S,
    Measure.prod_apply_symm (Set.to_countable S).measurableSet]
  refine (lintegral_mono fun z => ?_).trans (lintegral_measure_Ioi_sup_pow_le_inv_choose ν hm j)
  exact measure_mul_lt_le_pow_of_submultiplicative ν hsub j (Finset.univ.sup z)

/-- **Randomized sum tail bound for submultiplicative laws on `ℕ∞`.** For any probability measure
`ν` on `ℕ∞` with a submultiplicative tail and i.i.d. samples `y 0, …, y m` of law `ν`,
`P(y 0 > y 1 + ⋯ + y m) ≤ (2⁻¹) ^ m`. -/
theorem measure_pi_sum_lt_le_of_submultiplicative (ν : Measure ℕ∞) [IsProbabilityMeasure ν]
    (hsub : ∀ s t : ℕ, ν {x | ((s + t : ℕ) : ℕ∞) < x} ≤
      ν {x | (s : ℕ∞) < x} * ν {x | (t : ℕ∞) < x}) (m : ℕ) :
    Measure.pi (fun _ : Fin (m + 1) => ν) {y | ∑ i : Fin m, y i.succ < y 0} ≤
      (2 : ℝ≥0∞)⁻¹ ^ m := by
  let S : Set (ℕ∞ × (Fin m → ℕ∞)) := {p | ∑ i : Fin m, p.snd i < p.fst}
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) 0
  have hpre : MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℕ∞) 0 ⁻¹' S =
      {y | ∑ i : Fin m, y i.succ < y 0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  have hhalf : ∫⁻ t : ℕ∞, ν {y0 | t < y0} ∂ν ≤ (2 : ℝ≥0∞)⁻¹ := by
    have h1 := lintegral_measure_Ioi_sup_pow_le_inv_choose ν (m := 1) one_ne_zero 1
    have huniq := measurePreserving_funUnique ν (Fin 1)
    rw [← huniq.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine (lintegral_congr fun z => ?_).trans_le (h1.trans_eq (by norm_num [Nat.choose]))
    simp [MeasurableEquiv.funUnique]
  rw [← hpre, hmp.measure_preimage_equiv S,
    Measure.prod_apply_symm (Set.to_countable S).measurableSet]
  calc ∫⁻ z : Fin m → ℕ∞, ν ((fun y0 => (y0, z)) ⁻¹' S) ∂Measure.pi (fun _ : Fin m => ν)
      ≤ ∫⁻ z : Fin m → ℕ∞, ∏ i : Fin m, ν {y0 | z i < y0} ∂Measure.pi (fun _ : Fin m => ν) :=
        lintegral_mono fun z => measure_sum_lt_le_prod_of_submultiplicative ν hsub z
    _ = (∫⁻ t : ℕ∞, ν {y0 | t < y0} ∂ν) ^ m :=
        lintegral_pi_prod_eq_pow ν (fun t => ν {y0 | t < y0}) m
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by gcongr

end Submultiplicative

/-! ### Randomized tail bounds for independent backward coalescence times -/

section CoalescenceTail

variable {S ξ Ω : Type*} [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S}
  {m : ℕ} {U : Fin (m + 1) × ℕ → Ω → ξ} {P : Measure Ω} {ρ : Measure ξ}

/-- The law of `backwardCoalescenceTime f` under the product of copies of `ρ` has a
submultiplicative tail. -/
private theorem map_backwardCoalescenceTime_submultiplicative [IsProbabilityMeasure ρ]
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (s t : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f)
        {x | ((s + t : ℕ) : ℕ∞) < x} ≤
      (Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f) {x | (s : ℕ∞) < x} *
        (Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f) {x | (t : ℕ∞) < x} := by
  have hind : iIndepFun (fun k (u : ℕ → ξ) => u k) (Measure.infinitePi fun _ : ℕ => ρ) :=
    iIndepFun_infinitePi (X := fun _ y => y) fun _ => measurable_id
  have hlaw (k : ℕ) : HasLaw (fun u : ℕ → ξ => u k) ρ (Measure.infinitePi fun _ : ℕ => ρ) :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  rw [Measure.map_apply_of_aemeasurable hTm .of_discrete,
    Measure.map_apply_of_aemeasurable hTm .of_discrete,
    Measure.map_apply_of_aemeasurable hTm .of_discrete]
  exact measure_lt_backwardCoalescenceTime_add_le hind hlaw s t
    (hTm.nullMeasurable (.of_discrete : MeasurableSet (Set.Ioi (s : ℕ∞))))
    (hTm.nullMeasurable (.of_discrete : MeasurableSet (Set.Ioi (t : ℕ∞))))

/-- The backward coalescence times of `m + 1` independent i.i.d. noise rows have the finite product
law `Measure.pi (fun _ => ν)`, where `ν` is the law of a single backward coalescence time. -/
private theorem hasLaw_pi_backwardCoalescenceTime
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    HasLaw (fun ω (i : Fin (m + 1)) => backwardCoalescenceTime f (fun k => U (i, k) ω))
      (Measure.pi fun _ : Fin (m + 1) =>
        (Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f)) P := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw (0, 0)).isProbabilityMeasure_iff.mp inferInstance
  let μ : Measure (ℕ → ξ) := Measure.infinitePi fun _ : ℕ => ρ
  let T : (ℕ → ξ) → ℕ∞ := backwardCoalescenceTime f
  let T' : (ℕ → ξ) → ℕ∞ := hTm.mk T
  have hU : AEMeasurable (fun ω p => U p ω) P :=
    aemeasurable_pi_iff.mpr fun p => (hlaw p).aemeasurable
  have hrows : HasLaw (fun ω (i : Fin (m + 1)) (k : ℕ) => U (i, k) ω)
      (Measure.pi fun _ : Fin (m + 1) => μ) P := by
    have hcurry : HasLaw (MeasurableEquiv.curry (Fin (m + 1)) ℕ ξ ∘ fun ω p => U p ω)
        ((Measure.infinitePi fun _ : Fin (m + 1) × ℕ => ρ).map
          (MeasurableEquiv.curry (Fin (m + 1)) ℕ ξ)) P :=
      (hasLaw_map (MeasurableEquiv.measurable _).aemeasurable).comp
        (hindep.hasLaw_infinitePi hlaw hU)
    have hmap : (Measure.infinitePi fun _ : Fin (m + 1) × ℕ => ρ).map
        (MeasurableEquiv.curry (Fin (m + 1)) ℕ ξ) = Measure.pi fun _ : Fin (m + 1) => μ := by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (fun (_ : Fin (m + 1)) (_ : ℕ) => ρ)
    rwa [hmap] at hcurry
  have hT' : HasLaw (fun ω (i : Fin (m + 1)) => T' (fun k => U (i, k) ω))
      (Measure.pi fun _ : Fin (m + 1) => μ.map T) P := by
    have hmap : (Measure.pi fun _ : Fin (m + 1) => μ).map (fun x i => T' (x i)) =
        Measure.pi fun _ : Fin (m + 1) => μ.map T := by
      rw [Measure.pi_map_pi fun _ => hTm.measurable_mk.aemeasurable]
      congr 1
      funext _
      exact Measure.map_congr hTm.ae_eq_mk.symm
    have hmeas : Measurable fun x : Fin (m + 1) → ℕ → ξ => fun i => T' (x i) :=
      measurable_pi_iff.mpr fun i => hTm.measurable_mk.comp (measurable_pi_apply i)
    simpa only [comp_def, hmap] using (hasLaw_map hmeas.aemeasurable).comp hrows
  have hae_pi : (fun x : Fin (m + 1) → ℕ → ξ => fun i => T (x i)) =ᵐ[Measure.pi fun _ => μ]
      fun x i => T' (x i) :=
    Measure.ae_eq_pi fun _ => hTm.ae_eq_mk
  have hae : (fun ω (i : Fin (m + 1)) => T (fun k => U (i, k) ω)) =ᵐ[P]
      fun ω i => T' (fun k => U (i, k) ω) := by
    rw [← hrows.map_eq] at hae_pi
    exact ae_of_ae_map hrows.aemeasurable hae_pi
  exact hT'.congr hae

/-- **Propp and Wilson's randomized maximum tail bound (in `ℝ≥0∞`).** If `T₀, T₁, …, T_m` are the
backward coalescence times of `m + 1` independent i.i.d. noise sequences whose common coalescence
time is almost everywhere measurable under the product noise law, then
`P(T₀ > j · max(T₁, …, T_m)) ≤ ((j + m).choose j)⁻¹` for every `j : ℕ`. -/
theorem measure_mul_sup_lt_backwardCoalescenceTime_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (j : ℕ) :
    P {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m =>
        backwardCoalescenceTime f (fun k => U (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤
      ((j + m).choose j : ℝ≥0∞)⁻¹ := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw (0, 0)).isProbabilityMeasure_iff.mp inferInstance
  have hpi := hasLaw_pi_backwardCoalescenceTime hTm hindep hlaw
  have : IsProbabilityMeasure
      ((Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f)) :=
    (Measure.isProbabilityMeasure_map_iff hTm).mpr inferInstance
  let E : Set (Fin (m + 1) → ℕ∞) :=
    {y | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m => y i.succ) < y 0}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  calc P {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m =>
          backwardCoalescenceTime f (fun k => U (i.succ, k) ω)) <
        backwardCoalescenceTime f (fun k => U (0, k) ω)}
      = Measure.pi (fun _ : Fin (m + 1) =>
          (Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f)) E := by
        rw [← hpi.map_eq, Measure.map_apply_of_aemeasurable hpi.aemeasurable hE]
        rfl
    _ ≤ ((j + m).choose j : ℝ≥0∞)⁻¹ :=
        measure_pi_mul_sup_lt_le_of_submultiplicative _
          (map_backwardCoalescenceTime_submultiplicative hTm) m j

/-- **Propp and Wilson's randomized maximum tail bound.** If `T₀, T₁, …, T_m` are the backward
coalescence times of `m + 1` independent i.i.d. noise sequences whose common coalescence time is
almost everywhere measurable under the product noise law, then
`P(T₀ > j · max(T₁, …, T_m)) ≤ 1 / (j + m).choose j` for every `j : ℕ`. On a countable state space
with measurable singletons and jointly measurable `f`, `hTm` is discharged by
`TauCeti.Probability.measurable_backwardCoalescenceTime`. -/
theorem measureReal_mul_sup_lt_backwardCoalescenceTime_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) (j : ℕ) :
    P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m =>
        backwardCoalescenceTime f (fun k => U (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤
      1 / ((j + m).choose j : ℝ) := by
  have hpos : ((j + m).choose j : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right j m)).ne'
  rw [measureReal_def, one_div, ← ENNReal.toReal_natCast, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hpos)
    (measure_mul_sup_lt_backwardCoalescenceTime_le hTm hindep hlaw j)

/-- **Propp and Wilson's randomized sum tail bound (in `ℝ≥0∞`).** If `T₀, T₁, …, T_m` are the
backward coalescence times of `m + 1` independent i.i.d. noise sequences whose common coalescence
time is almost everywhere measurable under the product noise law, then
`P(T₀ > T₁ + ⋯ + T_m) ≤ (2⁻¹) ^ m`. -/
theorem measure_sum_lt_backwardCoalescenceTime_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    P {ω | ∑ i : Fin m, backwardCoalescenceTime f (fun k => U (i.succ, k) ω) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
  have := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ρ := (hlaw (0, 0)).isProbabilityMeasure_iff.mp inferInstance
  have hpi := hasLaw_pi_backwardCoalescenceTime hTm hindep hlaw
  have : IsProbabilityMeasure
      ((Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f)) :=
    (Measure.isProbabilityMeasure_map_iff hTm).mpr inferInstance
  let E : Set (Fin (m + 1) → ℕ∞) := {y | ∑ i : Fin m, y i.succ < y 0}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  calc P {ω | ∑ i : Fin m, backwardCoalescenceTime f (fun k => U (i.succ, k) ω) <
        backwardCoalescenceTime f (fun k => U (0, k) ω)}
      = Measure.pi (fun _ : Fin (m + 1) =>
          (Measure.infinitePi fun _ : ℕ => ρ).map (backwardCoalescenceTime f)) E := by
        rw [← hpi.map_eq, Measure.map_apply_of_aemeasurable hpi.aemeasurable hE]
        rfl
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
        measure_pi_sum_lt_le_of_submultiplicative _
          (map_backwardCoalescenceTime_submultiplicative hTm) m

/-- **Propp and Wilson's randomized sum tail bound.** If `T₀, T₁, …, T_m` are the backward
coalescence times of `m + 1` independent i.i.d. noise sequences whose common coalescence time is
almost everywhere measurable under the product noise law, then
`P(T₀ > T₁ + ⋯ + T_m) ≤ (1 / 2) ^ m`. On a countable state space with measurable singletons and
jointly measurable `f`, `hTm` is discharged by
`TauCeti.Probability.measurable_backwardCoalescenceTime`. -/
theorem measureReal_sum_lt_backwardCoalescenceTime_le
    (hTm : AEMeasurable (backwardCoalescenceTime f) (Measure.infinitePi fun _ : ℕ => ρ))
    (hindep : iIndepFun U P) (hlaw : ∀ i, HasLaw (U i) ρ P) :
    P.real {ω | ∑ i : Fin m, backwardCoalescenceTime f (fun k => U (i.succ, k) ω) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤ (1 / 2 : ℝ) ^ m := by
  have hne : (2 : ℝ≥0∞)⁻¹ ^ m ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
  have hrhs : (1 / 2 : ℝ) ^ m = ((2 : ℝ≥0∞)⁻¹ ^ m).toReal := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [measureReal_def, hrhs]
  exact ENNReal.toReal_mono hne (measure_sum_lt_backwardCoalescenceTime_le hTm hindep hlaw)

end CoalescenceTail

/-! ### Checks and sharpness examples -/

section Checks

/-- On a countable state space with measurable singletons, a jointly measurable update immediately
satisfies the measurability hypothesis of both randomized tail bounds. -/
example {S ξ Ω : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    [MeasurableSpace ξ] [MeasurableSpace Ω] {f : S → ξ → S} (hf : Measurable (uncurry f))
    {m : ℕ} {U : Fin (m + 1) × ℕ → Ω → ξ} {P : Measure Ω} (hindep : iIndepFun U P)
    {ρ : Measure ξ} (hlaw : ∀ i, HasLaw (U i) ρ P) (j : ℕ) :
    P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin m =>
        backwardCoalescenceTime f (fun k => U (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤ 1 / ((j + m).choose j : ℝ) ∧
    P.real {ω | ∑ i : Fin m, backwardCoalescenceTime f (fun k => U (i.succ, k) ω) <
      backwardCoalescenceTime f (fun k => U (0, k) ω)} ≤ (1 / 2 : ℝ) ^ m :=
  ⟨measureReal_mul_sup_lt_backwardCoalescenceTime_le
      (measurable_backwardCoalescenceTime hf).aemeasurable hindep hlaw j,
    measureReal_sum_lt_backwardCoalescenceTime_le
      (measurable_backwardCoalescenceTime hf).aemeasurable hindep hlaw⟩

/-- **Boundary cases for a permutation update (`T_i = ⊤`).** On `Bool` with `f x _ = !x`, every
backward composition is a bijection, so `T_i = ⊤` for every noise sequence. When `j = 0` and
`m = 1`, `0 * ⊤ = 0 < ⊤` so the event is the whole space and attains `1 / C(1, 0) = 1`; when
`j ≥ 1` and `m = 1`, `j * ⊤ = ⊤` so the event is empty; when `m = 0`, the empty maximum and empty
sum are both `0 < ⊤`, attaining `1 / C(j, j) = 1` and `(1 / 2) ^ 0 = 1`. -/
example (j : ℕ) :
    let f : Bool → Unit → Bool := fun x _ => !x
    let P : Measure Unit := Measure.dirac ()
    let U1 : Fin 2 × ℕ → Unit → Unit := fun _ _ => ()
    let U0 : Fin 1 × ℕ → Unit → Unit := fun _ _ => ()
    (j = 0 → P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin 1 =>
        backwardCoalescenceTime f (fun k => U1 (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U1 (0, k) ω)} = 1 / ((j + 1).choose j : ℝ)) ∧
    (0 < j → P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin 1 =>
        backwardCoalescenceTime f (fun k => U1 (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U1 (0, k) ω)} = 0) ∧
    P.real {ω | (j : ℕ∞) * Finset.univ.sup (fun i : Fin 0 =>
        backwardCoalescenceTime f (fun k => U0 (i.succ, k) ω)) <
      backwardCoalescenceTime f (fun k => U0 (0, k) ω)} = 1 / ((j + 0).choose j : ℝ) ∧
    P.real {ω | ∑ i : Fin 0, backwardCoalescenceTime f (fun k => U0 (i.succ, k) ω) <
      backwardCoalescenceTime f (fun k => U0 (0, k) ω)} = (1 / 2 : ℝ) ^ 0 := by
  intro f P U1 U0
  have hT (u : ℕ → Unit) : backwardCoalescenceTime f u = ⊤ := by
    rw [backwardCoalescenceTime_eq_top_iff]
    intro t h
    have hinj : ∀ t : ℕ, Function.Injective (backwardMap f u t) := by
      intro t
      induction t with
      | zero => simpa only [backwardMap_zero] using Function.injective_id
      | succ t ih =>
        have hstep : backwardMap f u (t + 1) = backwardMap f u t ∘ not := by
          funext x
          simp [backwardMap_succ, f]
        rw [hstep]
        exact ih.comp Bool.involutive_not.injective
    exact Bool.false_ne_true (hinj t (h false true))
  refine ⟨?_, ?_, by simp [hT, P], by simp [hT, P]⟩
  · rintro rfl
    simp [hT, P]
  · intro hj
    have hne : (j : ℕ∞) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    simp [hT, ENat.mul_top hne, P]

/-- **Strict inequality `<` cannot be weakened to `≤`.** For the constant update `f _ _ = false` on
`Bool`, every `T_i = 1`, so `P(T₀ ≥ T₁) = 1 > 1 / 2 = 1 / C(1 + 1, 1)`. -/
example :
    let f : Bool → Unit → Bool := fun _ _ => false
    let P : Measure Unit := Measure.dirac ()
    let U : Fin 2 × ℕ → Unit → Unit := fun _ _ => ()
    (1 / 2 : ℝ) < P.real {ω | backwardCoalescenceTime f (fun k => U (1, k) ω) ≤
      backwardCoalescenceTime f (fun k => U (0, k) ω)} := by
  intro f P U
  have hT (u : ℕ → Unit) : backwardCoalescenceTime f u = 1 := by
    rw [← Nat.cast_one, backwardCoalescenceTime_eq_natCast_iff]
    refine ⟨fun x y => by simp [f], fun s hs => ?_⟩
    obtain rfl : s = 0 := Nat.lt_one_iff.mp hs
    exact fun h => Bool.false_ne_true (by simpa [backwardMap_zero] using h false true)
  simp only [hT, le_refl, Set.ofPred_true, P, measureReal_def, measure_univ, ENNReal.toReal_one]
  norm_num

/-- Reset-or-identity update on `Bool`: `true` resets every state to `false`, `false` fixes all
states. -/
private def resetUpdate (x v : Bool) : Bool := if v then false else x

/-- `resetUpdate` coalesces in one step on the all-`true` noise. -/
private theorem backwardCoalescenceTime_resetUpdate_true :
    backwardCoalescenceTime resetUpdate (fun _ => true) = 1 := by
  rw [← Nat.cast_one, backwardCoalescenceTime_eq_natCast_iff]
  refine ⟨fun _ _ => by simp [resetUpdate], fun s hs => ?_⟩
  obtain rfl : s = 0 := Nat.lt_one_iff.mp hs
  exact fun h => Bool.false_ne_true (by simpa [backwardMap_zero] using h false true)

/-- `resetUpdate` never coalesces on the all-`false` noise. -/
private theorem backwardCoalescenceTime_resetUpdate_false :
    backwardCoalescenceTime resetUpdate (fun _ => false) = ⊤ := by
  rw [backwardCoalescenceTime_eq_top_iff]
  intro t h
  have hid : ∀ t x, backwardMap resetUpdate (fun _ => false) t x = x := by
    intro t
    induction t with
    | zero => intro _; simp [backwardMap_zero]
    | succ t ih => intro x; rw [backwardMap_succ]; exact ih x
  exact Bool.false_ne_true (by simpa [hid] using h false true)

/-- **Necessity of almost everywhere measurability (`hTm`).** Equipping `ξ = Bool` with the
indiscrete σ-algebra `⊥` and `ρ = (Measure.dirac true).trim bot_le`, the coordinate family on
`Measure.infinitePi (fun _ : Fin 2 × ℕ => ρ)` is i.i.d. with law `ρ`, yet for `resetUpdate`
the event `{ω | T₁ ω < T₀ ω}` is nonempty and hence has outer probability `1 > 1 / 2`. -/
example :
    ∃ (mξ : MeasurableSpace Bool) (ρ : @Measure Bool mξ)
      (P : @Measure ((Fin 2 × ℕ) → Bool) (@MeasurableSpace.pi _ _ fun _ => mξ)),
      let _ := mξ
      iIndepFun (fun i (ω : (Fin 2 × ℕ) → Bool) => ω i) P ∧
      (∀ i, HasLaw (fun ω : (Fin 2 × ℕ) → Bool => ω i) ρ P) ∧
      (1 / 2 : ℝ) < P.real {ω |
        backwardCoalescenceTime resetUpdate (fun k => ω (1, k)) <
        backwardCoalescenceTime resetUpdate (fun k => ω (0, k))} := by
  let _ : MeasurableSpace Bool := ⊥
  let ρ : @Measure Bool ⊥ :=
    (@Measure.dirac Bool ⊤ true).trim (bot_le : ⊥ ≤ (⊤ : MeasurableSpace Bool))
  have hρ : IsProbabilityMeasure ρ :=
    ⟨by rw [trim_measurableSet_eq (bot_le : ⊥ ≤ (⊤ : MeasurableSpace Bool)) MeasurableSet.univ,
      measure_univ]⟩
  let P : Measure ((Fin 2 × ℕ) → Bool) := Measure.infinitePi fun _ => ρ
  refine ⟨⊥, ρ, P, iIndepFun_infinitePi (X := fun _ y => y) fun _ => measurable_id,
    fun i => ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩, ?_⟩
  let E : Set ((Fin 2 × ℕ) → Bool) :=
    {ω | backwardCoalescenceTime resetUpdate (fun k => ω (1, k)) <
      backwardCoalescenceTime resetUpdate (fun k => ω (0, k))}
  have hne : E.Nonempty := ⟨fun p => p.fst == 1, by
    simp [E, backwardCoalescenceTime_resetUpdate_true, backwardCoalescenceTime_resetUpdate_false]⟩
  have hbot : (MeasurableSpace.pi : MeasurableSpace ((Fin 2 × ℕ) → Bool)) = ⊥ := by
    change (⨆ a : Fin 2 × ℕ, MeasurableSpace.comap (fun b : (Fin 2 × ℕ) → Bool => b a) ⊥) = ⊥
    simp
  have hP1 : P E = 1 := by
    rw [← measure_toMeasurable E]
    have hm : MeasurableSet[⊥] (toMeasurable P E) := hbot ▸ measurableSet_toMeasurable P E
    rcases MeasurableSpace.measurableSet_bot_iff.mp hm with h0 | hu
    · obtain ⟨ω, hω⟩ := hne
      have hmem : ω ∈ (∅ : Set ((Fin 2 × ℕ) → Bool)) := h0 ▸ subset_toMeasurable P E hω
      exact hmem.elim
    · rw [hu, measure_univ]
  rw [measureReal_def, hP1, ENNReal.toReal_one]
  norm_num

/-- **Necessity of independence (`hindep`).** Taking `U (0, _) = Prod.fst` and
`U (1, _) = Prod.snd` on `Bool × Bool` with independent fair coins makes every `U p` have the
same fair-coin law `ρ` and makes row `0` independent of row `1`, while breaking independence
within each row; for `resetUpdate` and `j = 4`,
`P(T₀ > 4 · T₁) = 1 / 4 > 1 / 5 = 1 / C(4 + 1, 4)`. -/
example :
    let ρ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
    let P : Measure (Bool × Bool) := ρ.prod ρ
    let U : Fin 2 × ℕ → Bool × Bool → Bool := fun p ω => if p.fst = 0 then ω.fst else ω.snd
    (∀ p, HasLaw (U p) ρ P) ∧
    (1 / ((4 + 1).choose 4 : ℝ)) < P.real {ω |
      (4 : ℕ∞) * Finset.univ.sup (fun i : Fin 1 =>
        backwardCoalescenceTime resetUpdate (fun k => U (i.succ, k) ω)) <
      backwardCoalescenceTime resetUpdate (fun k => U (0, k) ω)} := by
  intro ρ P U
  have hρ : IsProbabilityMeasure ρ := ⟨by
    simp only [ρ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  constructor
  · intro ⟨i, k⟩
    by_cases hi : i = 0
    · simpa [U, hi] using (MeasureTheory.measurePreserving_fst (μ := ρ) (ν := ρ)).hasLaw
    · simpa [U, hi] using (MeasureTheory.measurePreserving_snd (μ := ρ) (ν := ρ)).hasLaw
  · have h4 : (4 : ℕ∞) < ⊤ := ENat.natCast_lt_top 4
    have hset : {ω : Bool × Bool | (4 : ℕ∞) * Finset.univ.sup (fun i : Fin 1 =>
        backwardCoalescenceTime resetUpdate (fun k => U (i.succ, k) ω)) <
        backwardCoalescenceTime resetUpdate (fun k => U (0, k) ω)} = {(false, true)} := by
      ext ⟨a, b⟩
      cases a <;> cases b <;>
        simp [U, backwardCoalescenceTime_resetUpdate_true,
          backwardCoalescenceTime_resetUpdate_false, ENat.mul_top, h4]
    rw [hset, ← Set.singleton_prod_singleton, measureReal_prod_prod]
    simp [ρ, measureReal_def]
    norm_num

/-- **Necessity of the common law (`hlaw`).** If row `0` is identically `false` (`T₀ = ⊤`) while
row `1` is identically `true` (`T₁ = 1`), the deterministic family `U` is mutually independent and
the update `resetUpdate` is measurable, yet `P(T₀ > T₁) = 1 > 1 / 2`. -/
example :
    let P : Measure Unit := Measure.dirac ()
    let U : Fin 2 × ℕ → Unit → Bool := fun p _ => p.fst == 1
    iIndepFun U P ∧
    (1 / 2 : ℝ) < P.real {ω |
      backwardCoalescenceTime resetUpdate (fun k => U (1, k) ω) <
      backwardCoalescenceTime resetUpdate (fun k => U (0, k) ω)} := by
  intro P U
  have hind : iIndepFun U P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases h : ∀ i ∈ s, () ∈ U i ⁻¹' sets i
    · have h1 : () ∈ ⋂ i ∈ s, U i ⁻¹' sets i := Set.mem_iInter₂.mpr h
      simp only [P, Measure.dirac_apply' _ .of_discrete, Set.indicator_of_mem h1, Pi.one_apply]
      symm
      exact Finset.prod_eq_one fun i hi => by
        simp [Set.indicator_of_mem (h i hi)]
    · push Not at h
      obtain ⟨i, hi, hni⟩ := h
      have h1 : () ∉ ⋂ j ∈ s, U j ⁻¹' sets j := fun hmem => hni (Set.mem_iInter₂.mp hmem i hi)
      rw [Measure.dirac_apply' () .of_discrete, Set.indicator_of_notMem h1]
      symm
      exact Finset.prod_eq_zero hi (by simp [P, Measure.dirac_apply' _ .of_discrete, hni])
  refine ⟨hind, ?_⟩
  have hset : {ω : Unit | backwardCoalescenceTime resetUpdate (fun k => U (1, k) ω) <
      backwardCoalescenceTime resetUpdate (fun k => U (0, k) ω)} = Set.univ := by
    ext ⟨⟩
    simp [U, backwardCoalescenceTime_resetUpdate_true, backwardCoalescenceTime_resetUpdate_false]
  rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one]
  norm_num

end Checks

end TauCeti.Probability

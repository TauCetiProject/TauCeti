/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Exchangeability.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Fintype.Fin
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Exchangeability.Contractability
import TauCeti.Probability.Process.Cylinder

/-!
# Pólya urns: the word probabilities and exchangeability

A Pólya urn has a finite set `ι` of colours and initial weights `a c` for `c ∈ ι`. A ball is
drawn with probability proportional to its weight, returned, and one more unit of its colour is
added. The probability that the first `n` draws spell the word `w : Fin n → ι` is
`polyaWordProb a w`, the product over `i < n` of
`(a (w i) + #{j < i | w j = w i}) / (∑ c, a c + i)`. A process `X : ℕ → Ω → ι` is the draw
sequence of a Pólya urn with positive weights `a` (`IsPolyaUrn μ X a`) when its draws are
measurable and every prefix word has this probability; no conditional probability enters the
definition.

## Main definitions

* `polyaWordProb a w`: the probability of the word `w`, for weights in any semifield.
* `IsPolyaUrn μ X a`: `X` is the draw sequence of a Pólya urn with positive initial weights `a`.

## Main results

* `polyaWordProb_eq`: `polyaWordProb a w = (∏ c, (a c)⁽ᵏᶜ⁾) / A⁽ⁿ⁾` with rising factorials,
  `k_c` the number of letters `c` in `w` and `A = ∑ c, a c`; no hypothesis on `a`.
* `polyaWordProb_snoc`: appending a letter multiplies the probability by the predictive
  probability of that letter.
* `polyaWordProb_append`: appending a word `v` multiplies the probability by that of `v` in the
  urn with the weights reached so far.
* `polyaWordProb_comp_equiv`: the word probability is invariant under permuting the letters.
* `sum_polyaWordProb_comp_eq`: merging colours along any map `f` gives the word probabilities
  of the urn with the merged weights.
* `IsPolyaUrn.isProbabilityMeasure`, `IsPolyaUrn.measureReal_prefix_mem`: an urn lives on a
  probability space, and the prefix of length `n` lies in a set `T` of words with probability
  `∑ w ∈ T, polyaWordProb a w`.
* `IsPolyaUrn.exchangeable`: the draws of a Pólya urn are exchangeable.
* `IsPolyaUrn.measureReal_setOf_forall_eq`: the draws at any `n` distinct times spell a word `w`
  with probability `polyaWordProb a w`. `IsPolyaUrn.measureReal_setOf_eq` and
  `IsPolyaUrn.measureReal_setOf_eq_and_eq` are the formulas for one draw and for two draws.
* `IsPolyaUrn.not_indepFun`: no two draws of an urn with at least two colours are independent.
* `IsPolyaUrn.cond_prefix`: given the first `n` draws, the later draws form a Pólya urn started
  from the weights reached after those draws.
* `IsPolyaUrn.comp_surjective`: merging colours along a surjection gives a Pólya urn.

## References

* R. Pemantle, *A survey of random processes with reinforcement*, Probability Surveys 4 (2007),
  §2.2, equation (2.5) and Lemma 2.5.
* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press,
  2019, §4.3.2, p. 226.
-/

public section

noncomputable section

open MeasureTheory Finset ProbabilityTheory

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section WordProb

variable {K : Type*} [Semifield K]

/-- The probability that a Pólya urn with initial weights `a` produces the word `w` of length
`n` as its first `n` draws: the product over the draws of the current weight
`a (w i) + #{j < i | w j = w i}` of the colour drawn divided by the current total weight
`∑ c, a c + i`. Division is that of the semifield, with `x / 0 = 0`. -/
def polyaWordProb (a : ι → K) {n : ℕ} (w : Fin n → ι) : K :=
  ∏ i : Fin n,
    (a (w i) + (#{j | j < i ∧ w j = w i} : ℕ)) / (∑ c, a c + ((i : ℕ) : K))

theorem polyaWordProb_def (a : ι → K) {n : ℕ} (w : Fin n → ι) :
    polyaWordProb a w = ∏ i : Fin n,
      (a (w i) + (#{j | j < i ∧ w j = w i} : ℕ)) / (∑ c, a c + ((i : ℕ) : K)) :=
  (rfl)

/-- The empty word has probability `1`. -/
@[simp]
theorem polyaWordProb_zero (a : ι → K) (w : Fin 0 → ι) : polyaWordProb a w = 1 := by
  simp [polyaWordProb_def]

/-- Appending the letter `c` to a word `w` of length `n` multiplies its probability by
`(a c + #{i | w i = c}) / (∑ d, a d + n)`, the probability that the next draw has colour `c`
given that the first `n` draws spell `w`. -/
theorem polyaWordProb_snoc (a : ι → K) {n : ℕ} (w : Fin n → ι) (c : ι) :
    polyaWordProb a (Fin.snoc w c : Fin (n + 1) → ι) =
      polyaWordProb a w * ((a c + (#{i | w i = c} : ℕ)) / (∑ d, a d + (n : K))) := by
  have h1 (i : Fin n) : #{j | j < i.castSucc ∧ (Fin.snoc w c : Fin (n + 1) → ι) j = w i} =
      #{j | j < i ∧ w j = w i} := by
    rw [Fin.card_filter_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last i).not_gt,
      false_and, ite_false, add_zero]
  have h2 : #{j | j < Fin.last n ∧ (Fin.snoc w c : Fin (n + 1) → ι) j = c} = #{j | w j = c} := by
    rw [Fin.card_filter_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.castSucc_lt_last, true_and, lt_self_iff_false, false_and,
      ite_false, add_zero]
  simp only [polyaWordProb_def, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, h1, h2,
    Fin.val_castSucc, Fin.val_last]

/-- The word probability of a Pólya urn depends only on the colour counts `k_c` of the word:
it is `∏ c, (a c)⁽ᵏᶜ⁾ / (∑ c, a c)⁽ⁿ⁾` with rising factorials `x⁽ᵏ⁾ = x (x + 1) ⋯ (x + k - 1)`
(`ascPochhammer`). There is no hypothesis on `a`: a vanishing denominator gives `0` on both
sides. -/
theorem polyaWordProb_eq (a : ι → K) {n : ℕ} (w : Fin n → ι) :
    polyaWordProb a w =
      (∏ c, (ascPochhammer K #{i | w i = c}).eval (a c)) /
        (ascPochhammer K n).eval (∑ c, a c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨w, c, rfl⟩ : ∃ (w' : Fin n → ι) (c : ι), Fin.snoc w' c = w :=
      ⟨Fin.init w, w (Fin.last n), Fin.snoc_init_self w⟩
    have hcount (d : ι) : (ascPochhammer K #{i | (Fin.snoc w c : Fin (n + 1) → ι) i = d}).eval
        (a d) = (ascPochhammer K #{i | w i = d}).eval (a d) *
          if c = d then a d + (#{i | w i = d} : ℕ) else 1 := by
      have hk : #{i | (Fin.snoc w c : Fin (n + 1) → ι) i = d} =
          #{i | w i = d} + if c = d then 1 else 0 := by
        rw [Fin.card_filter_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      split_ifs at hk ⊢ with hcd
      · rw [hk, ascPochhammer_succ_eval]
      · rw [hk, add_zero, mul_one]
    rw [polyaWordProb_snoc, ih, ascPochhammer_succ_eval, Fintype.prod_congr _ _ hcount,
      prod_mul_distrib, Fintype.prod_ite_eq, mul_div_mul_comm]

/-- **Restarting an urn, for words.** The probability of the word `w` followed by the word `v` is
the probability of `w` times that of `v` in the urn whose initial weights are the weights
`a c + #{i | w i = c}` reached after drawing `w`. -/
theorem polyaWordProb_append (a : ι → K) {m n : ℕ} (w : Fin m → ι) (v : Fin n → ι) :
    polyaWordProb a (Fin.append w v) =
      polyaWordProb a w * polyaWordProb (fun c => a c + (#{i | w i = c} : ℕ)) v := by
  induction v using Fin.snocInduction with
  | elim0 => simp
  | @snoc n v c ih =>
    have htotal : ∑ d, (a d + (#{i | w i = d} : ℕ)) = ∑ d, a d + (m : K) := by
      rw [sum_add_distrib, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun i _ => mem_univ (w i),
        card_univ, Fintype.card_fin]
    rw [Fin.append_snoc, polyaWordProb_snoc a (Fin.append w v), ih, polyaWordProb_snoc,
      Fin.card_filter_append w v (· = c), htotal, mul_assoc]
    push_cast
    simp only [add_assoc]

/-- With positive weights in an ordered semifield, every word has positive probability. -/
theorem polyaWordProb_pos [LinearOrder K] [IsStrictOrderedRing K] {a : ι → K} (ha : ∀ c, 0 < a c)
    {n : ℕ} (w : Fin n → ι) : 0 < polyaWordProb a w := by
  rw [polyaWordProb_def]
  exact prod_pos fun i _ => div_pos (add_pos_of_pos_of_nonneg (ha _) (Nat.cast_nonneg _))
    (add_pos_of_pos_of_nonneg (sum_pos (fun c _ => ha c) ⟨w i, mem_univ _⟩) (Nat.cast_nonneg _))

/-- Permuting the letters of a word does not change its probability. -/
theorem polyaWordProb_comp_equiv (a : ι → K) {n : ℕ} (w : Fin n → ι) (σ : Fin n ≃ Fin n) :
    polyaWordProb a (w ∘ σ) = polyaWordProb a w := by
  have hcount (c : ι) : #{i | (w ∘ σ) i = c} = #{i | w i = c} := by
    simpa only [card_filter, Function.comp_apply] using
      σ.sum_comp fun i => if w i = c then 1 else 0
  simp only [polyaWordProb_eq, hcount]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Merging the colours of a Pólya urn along a map `f : ι → κ`: the words over `ι` that `f`
sends to a word `v` over `κ` have total probability `polyaWordProb b v`, where `b j` is the sum
of the weights of the colours sent to `j`. The map need not be surjective. -/
theorem sum_polyaWordProb_comp_eq (a : ι → K) (f : ι → κ) {n : ℕ} (v : Fin n → κ) :
    ∑ w with f ∘ w = v, polyaWordProb a w =
      polyaWordProb (fun j => ∑ c with f c = j, a c) v := by
  induction n with
  | zero => simp [Subsingleton.elim _ v]
  | succ n ih =>
    obtain ⟨v, j, rfl⟩ : ∃ (v' : Fin n → κ) (j : κ), Fin.snoc v' j = v :=
      ⟨Fin.init v, v (Fin.last n), Fin.snoc_init_self v⟩
    have key (w : Fin n → ι) (hw : f ∘ w = v) :
        ∑ c with f c = j, (a c + (#{i | w i = c} : ℕ)) =
          ∑ c with f c = j, a c + (#{i | v i = j} : ℕ) := by
      subst hw
      rw [sum_add_distrib, ← Nat.cast_sum, card_eq_sum_card_fiberwise (f := w)
        (t := {c | f c = j}) (fun i hi => by simpa using hi)]
      simp only [filter_filter, Function.comp_apply]
      congr 2
      refine sum_congr rfl fun c hc => congrArg card (filter_congr fun i _ => ?_)
      exact (and_iff_right_of_imp fun h => by rw [h]; exact (mem_filter.1 hc).2).symm
    -- Split the target probability at the last letter and apply `ih` on each fibre of the prefix.
    rw [polyaWordProb_snoc, sum_fiberwise, ← ih, sum_mul]
    -- Turn both filtered sums into sums over all words with an indicator.
    rw [sum_filter, sum_filter]
    -- Reindex the words of length `n + 1` as pairs (prefix, last letter), then sum over the
    -- prefix first.
    rw [← (Fin.snocEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun w _ => ?_
    simp only [Fin.snocEquiv_apply, Fin.comp_snoc, Fin.snoc_inj, polyaWordProb_snoc]
    split_ifs with hw
    · simp only [hw, true_and, ← sum_filter, ← mul_sum, ← sum_div, key w hw]
    · simp [hw]

end WordProb

section Urn

variable [MeasurableSpace ι] {Ω : Type*} [MeasurableSpace Ω]

/-- `X` is the draw sequence of a Pólya urn with positive initial weights `a` under `μ`: its
draws are measurable and, for every `n`, the probability that the first `n` draws spell a word
`w` is `polyaWordProb a w`. The case `n = 0` makes `μ` a probability measure
(`IsPolyaUrn.isProbabilityMeasure`). -/
structure IsPolyaUrn (μ : Measure Ω) (X : ℕ → Ω → ι) (a : ι → ℝ) : Prop where
  pos : ∀ c, 0 < a c
  measurable : ∀ i, Measurable (X i)
  word : ∀ (n : ℕ) (w : Fin n → ι),
    μ.real {ω | ∀ i : Fin n, X i.val ω = w i} = polyaWordProb a w

variable {μ : Measure Ω} {X : ℕ → Ω → ι} {a : ι → ℝ}

/-- The law of the draws of a Pólya urn is a probability measure: the empty prefix has
probability `1`. -/
theorem IsPolyaUrn.isProbabilityMeasure (h : IsPolyaUrn μ X a) : IsProbabilityMeasure μ := by
  have h0 := h.word 0 Fin.elim0
  simp only [IsEmpty.forall_iff, Set.ofPred_true, polyaWordProb_zero, measureReal_def] at h0
  exact ⟨ENNReal.toReal_eq_one_iff _ |>.1 h0⟩

/-- For a Pólya urn, the first `n` draws form a word in the finite set `T` with probability
`∑ w ∈ T, polyaWordProb a w`. -/
theorem IsPolyaUrn.measureReal_prefix_mem (h : IsPolyaUrn μ X a) (n : ℕ)
    (T : Finset (Fin n → ι)) [MeasurableSingletonClass ι] :
    μ.real {ω | (fun i : Fin n => X i ω) ∈ T} = ∑ w ∈ T, polyaWordProb a w := by
  have := h.isProbabilityMeasure
  have hm : Measurable fun ω (i : Fin n) => X i ω := measurable_pi_iff.2 fun i => h.measurable i
  -- The event is the preimage of `T` under the prefix map, by the definition of preimage.
  have hset : {ω | (fun i : Fin n => X i ω) ∈ T} = (fun ω (i : Fin n) => X i ω) ⁻¹' ↑T := rfl
  rw [hset, ← sum_measureReal_preimage_singleton T fun w _ => hm (measurableSet_singleton w)]
  refine sum_congr rfl fun w _ => ?_
  rw [← h.word n w]
  congr 1
  ext ω
  simp [funext_iff]

/-- The draws of a Pólya urn are exchangeable: for every `n` and every permutation `σ` of
`Fin n`, the law of `(X (σ 0), …, X (σ (n - 1)))` is the law of `(X 0, …, X (n - 1))`. -/
theorem IsPolyaUrn.exchangeable [MeasurableSingletonClass ι] (h : IsPolyaUrn μ X a) :
    Exchangeable μ X := by
  have := h.isProbabilityMeasure
  have hX (i : ℕ) : AEMeasurable (X i) μ := (h.measurable i).aemeasurable
  intro n σ
  refine Measure.ext_of_singleton fun w => ?_
  have hset : (fun ω (i : Fin n) => X (σ i) ω) ⁻¹' {w} =
      {ω | ∀ i : Fin n, X i.val ω = (w ∘ σ.symm) i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_ofPred_eq,
      Function.comp_apply]
    exact ⟨fun hω i => by simpa using hω (σ.symm i), fun hω i => by simpa using hω (σ i)⟩
  rw [prefixLaw_singleton_eq_measure (fun i => hX i),
    blockLaw_apply_of_measurable μ X _ (fun i => hX _) (measurableSet_singleton w), hset,
    ← ofReal_measureReal, h.word, ← ofReal_measureReal, h.word, polyaWordProb_comp_equiv]

/-- **The law of finitely many distinct draws.** The draws of a Pólya urn at any `n` distinct times
spell the word `w` with probability `polyaWordProb a w`, as the first `n` draws do. -/
theorem IsPolyaUrn.measureReal_setOf_forall_eq [MeasurableSingletonClass ι] (h : IsPolyaUrn μ X a)
    {n : ℕ} {k : Fin n → ℕ} (hk : Function.Injective k) (w : Fin n → ι) :
    μ.real {ω | ∀ i, X (k i) ω = w i} = polyaWordProb a w := by
  have hX (i : ℕ) : AEMeasurable (X i) μ := (h.measurable i).aemeasurable
  have hset : (fun ω i => X (k i) ω) ⁻¹' {w} = {ω | ∀ i, X (k i) ω = w i} := by
    ext ω
    simp [funext_iff]
  rw [← h.word, measureReal_def, measureReal_def, ← prefixLaw_singleton_eq_measure fun i => hX i,
    ← h.exchangeable.blockLaw_eq_prefixLaw_of_injective hX k hk,
    blockLaw_apply_of_measurable μ X k (fun i => hX _) (measurableSet_singleton w), hset]

/-- **The law of a single draw.** Every draw of a Pólya urn has colour `c` with probability
`a c / ∑ b, a b`, the initial share of that colour. -/
theorem IsPolyaUrn.measureReal_setOf_eq [MeasurableSingletonClass ι] (h : IsPolyaUrn μ X a)
    (k : ℕ) (c : ι) : μ.real {ω | X k ω = c} = a c / ∑ b, a b := by
  simpa [polyaWordProb_def] using
    h.measureReal_setOf_forall_eq (Function.injective_of_subsingleton ![k]) ![c]

/-- **The joint law of two distinct draws.** Two distinct draws of a Pólya urn with total initial
weight `A` have the colours `c` and `d` with probability `(a c / A) * (a d / (A + 1))` if `c ≠ d`,
and `(a c / A) * ((a c + 1) / (A + 1))` if `c = d`. -/
theorem IsPolyaUrn.measureReal_setOf_eq_and_eq [MeasurableSingletonClass ι]
    (h : IsPolyaUrn μ X a) {i j : ℕ} (hij : i ≠ j) (c d : ι) :
    μ.real {ω | X i ω = c ∧ X j ω = d} =
      a c / (∑ b, a b) * ((a d + if c = d then 1 else 0) / (∑ b, a b + 1)) := by
  simpa [polyaWordProb_def, Fin.forall_fin_two, Fin.prod_univ_two, card_filter, Fin.sum_univ_two,
    mul_div_mul_comm, -sum_boole] using
      h.measureReal_setOf_forall_eq (Matrix.injective_pair_iff_ne.2 hij) ![c, d]

/-- **No two draws of a Pólya urn with at least two colours are independent.** With total initial
weight `A`, two distinct draws both have colour `c` with probability
`a c * (a c + 1) / (A * (A + 1))`, which exceeds the product `(a c / A) ^ 2` of the two single
probabilities because `a c < A`. In particular the draws are not mutually independent. The case
`i = j` says that a single draw is not constant. With a single colour the draws are constant, and
hence independent. -/
theorem IsPolyaUrn.not_indepFun [MeasurableSingletonClass ι] [Nontrivial ι]
    (h : IsPolyaUrn μ X a) (i j : ℕ) : ¬ IndepFun (X i) (X j) μ := by
  intro hind
  obtain ⟨c, d, hcd⟩ := exists_pair_ne ι
  have hA : a c < ∑ b, a b :=
    single_lt_sum hcd.symm (mem_univ c) (mem_univ d) (h.pos d) fun b _ _ => (h.pos b).le
  have hmul : μ.real {ω | X i ω = c ∧ X j ω = c} =
      μ.real {ω | X i ω = c} * μ.real {ω | X j ω = c} := by
    simpa only [measureReal_def, ENNReal.toReal_mul, Set.preimage, Set.mem_singleton_iff,
      ← Set.ofPred_and] using congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul {c} {c}
        (measurableSet_singleton c) (measurableSet_singleton c))
  have hc := h.pos c
  have hA0 := hc.trans hA
  have hp := (div_pos hc hA0).ne'
  rcases eq_or_ne i j with rfl | hij
  · simp only [and_self] at hmul
    rw [h.measureReal_setOf_eq, eq_comm, mul_eq_left₀ hp, div_eq_one_iff_eq hA0.ne'] at hmul
    exact hA.ne hmul
  rw [h.measureReal_setOf_eq_and_eq hij, h.measureReal_setOf_eq, h.measureReal_setOf_eq,
    ite_eq_left rfl] at hmul
  have := mul_left_cancel₀ hp hmul
  rw [div_eq_div_iff (by positivity) hA0.ne'] at this
  linarith

/-- **Restarting an urn.** Given that the first `n` draws of a Pólya urn with initial weights `a`
spell the word `w`, the later draws are those of a Pólya urn whose initial weights are the weights
`a c + #{i | w i = c}` reached after drawing `w`. -/
theorem IsPolyaUrn.cond_prefix [MeasurableSingletonClass ι] (h : IsPolyaUrn μ X a) {n : ℕ}
    (w : Fin n → ι) :
    IsPolyaUrn (μ[|{ω | ∀ i : Fin n, X i ω = w i}]) (fun i => X (n + i))
      (fun c => a c + (#{i | w i = c} : ℕ)) where
  pos c := add_pos_of_pos_of_nonneg (h.pos c) (Nat.cast_nonneg _)
  measurable i := h.measurable (n + i)
  word m v := by
    have hE : MeasurableSet {ω | ∀ i : Fin n, X i ω = w i} :=
      measurableSet_setOf_forall_fin_eq (fun i : Fin n => h.measurable i) w
    have hset : {ω | ∀ i : Fin n, X i ω = w i} ∩ {ω | ∀ i : Fin m, X (n + i) ω = v i} =
        {ω | ∀ i : Fin (n + m), X i ω = Fin.append w v i} := by
      ext ω
      simp [Fin.forall_fin_add]
    rw [ProbabilityTheory.cond_real_apply hE.nullMeasurableSet, hset, h.word, h.word,
      polyaWordProb_append, mul_div_cancel_left₀ _ (polyaWordProb_pos h.pos w).ne']

/-- Merging the colours of a Pólya urn along a surjection `f : ι → κ` gives a Pólya urn whose
initial weight of a colour `j` is the sum of the weights of the colours sent to `j`.
Surjectivity is needed for these weights to be positive. -/
theorem IsPolyaUrn.comp_surjective [MeasurableSingletonClass ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] [MeasurableSpace κ] (h : IsPolyaUrn μ X a) {f : ι → κ}
    (hf : Function.Surjective f) :
    IsPolyaUrn μ (fun i ω => f (X i ω)) (fun j => ∑ c with f c = j, a c) where
  pos j := by
    obtain ⟨c, rfl⟩ := hf j
    exact sum_pos (fun d _ => h.pos d) ⟨c, by simp⟩
  measurable i := (measurable_of_finite f).comp (h.measurable i)
  word n v := by
    rw [← sum_polyaWordProb_comp_eq, ← h.measureReal_prefix_mem]
    congr 1
    ext ω
    simp [funext_iff]

end Urn

end TauCeti.Probability

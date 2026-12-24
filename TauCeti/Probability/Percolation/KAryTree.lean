/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import TauCeti.Probability.Distributions.SetBernoulli
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Thinning
import Mathlib.Data.Set.Finite.List
import TauCeti.MeasureTheory.MeasurableSpace.SetTrace
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower

/-!
# Bond percolation on the `b`-ary tree

The rooted `b`-ary tree `TauCeti.kAryTree b` lives on the words over `Fin b`: its root is the empty
word `[]` and the children of a word `u` are the words `u ++ [i]`. In Bernoulli bond percolation
`TauCeti.Probability.treePercolation b p` every edge is open with probability `p`, independently,
and `TauCeti.Probability.treeGeneration b n G` counts the words of length `n` in the open cluster
of the root.

The open cluster of the root grows like a branching process: a word is joined to the root
exactly when the edges along its path from the root are all open, so the open words of length
`n + 1` are the open children of the open words of length `n`. The edges from a word to its `b`
children are open independently of each other and of the edges closer to the root, so given the
first `n` generations the next one is a sum of independent `Bin(b, p)` numbers of open children.
Hence the generation sizes form a Galton–Watson process with offspring law `Bin(b, p)`. Every
generation is finite, and a word is only reached through its ancestors, so the cluster is
infinite exactly when no generation is empty. The extinction criterion
(`MeasureTheory.Measure.extinctionProb_eq_one_iff`) then locates the phase transition at
`b p = 1`, and the critical probability of the tree is `1 / b` for `b ≥ 2`.

The proof works with the set of pairs `(u, i)` whose edge from `u` to `u ++ [i]` is open: it is a
Bernoulli random set of parameter `p`, and Bernoulli random sets have independent traces on
disjoint sets (`ProbabilityTheory.indepFun_inter_setBernoulli`).

## Main definitions

* `TauCeti.kAryTree b`: the rooted `b`-ary tree on `List (Fin b)`.
* `TauCeti.IsOpenWord ω w`: every edge on the path from the root to `w` lies in `ω`.
* `TauCeti.Probability.treePercolation b p`: Bernoulli(`p`) bond percolation on `kAryTree b`, the
  image of `setBer((kAryTree b).edgeSet, p)` under `SimpleGraph.fromEdgeSet`.
* `TauCeti.Probability.treeGeneration b n G`: the number of words of length `n` joined to the root
  in `G`.

## Main results

* `TauCeti.reachable_nil_iff_isOpenWord`: in a subgraph of the tree, a word is joined to the root
  exactly when the edges on its path from the root are present.
* `TauCeti.Probability.isGaltonWatson_treeGeneration`: the generation sizes of the open cluster of
  the root form a Galton–Watson process with offspring law `Bin(b, p)`.
* `TauCeti.Probability.treePercolation_real_infinite_supp`: the open cluster of the root is
  infinite with probability `1 - q`, `q` the extinction probability of `Bin(b, p)`.
* `TauCeti.Probability.zero_lt_treePercolation_real_infinite_supp_iff`: this probability is
  positive exactly when `b p > 1`, or `b = 1` and `p = 1`.
* `TauCeti.Probability.zero_lt_treePercolation_real_infinite_supp_iff_inv_lt`: for `b ≥ 2` it is
  positive exactly when `p > 1 / b`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  §5.2 (the paragraph before Proposition 5.9) and Proposition 5.4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.MeasureTheory TauCeti.Probability unitInterval Set

namespace TauCeti

/-- The rooted `b`-ary tree on the words over `Fin b`: its root is the empty word `[]`, and the
children of a word `u` are the words `u ++ [i]`. -/
def kAryTree (b : ℕ) : SimpleGraph (List (Fin b)) :=
  SimpleGraph.fromRel fun u w ↦ ∃ i, w = u ++ [i]

variable {b : ℕ}

/-- Two words are adjacent in the `b`-ary tree exactly when one is a child of the other. -/
@[simp]
theorem kAryTree_adj {u w : List (Fin b)} :
    (kAryTree b).Adj u w ↔ (∃ i, w = u ++ [i]) ∨ ∃ i, u = w ++ [i] := by
  rw [kAryTree, SimpleGraph.fromRel_adj, and_iff_right_iff_imp]
  rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) h <;> simpa using congrArg List.length h

/-- A word `w` is *open* for a set `ω` of pairs `(u, i)` when, for every proper prefix `u` of `w`
followed in `w` by the letter `i`, the pair `(u, i)` lies in `ω`. -/
def IsOpenWord (ω : Set (List (Fin b) × Fin b)) (w : List (Fin b)) : Prop :=
  ∀ k (hk : k < w.length), (w.take k, w[k]) ∈ ω

namespace IsOpenWord

variable {ω : Set (List (Fin b) × Fin b)} {w : List (Fin b)}

/-- The root is open. -/
@[simp]
theorem nil : IsOpenWord ω [] := fun _ hk ↦ absurd hk (Nat.not_lt_zero _)

/-- The child `u ++ [i]` is open exactly when `u` is open and `(u, i) ∈ ω`. -/
@[simp]
theorem append_singleton_iff {u : List (Fin b)} {i : Fin b} :
    IsOpenWord ω (u ++ [i]) ↔ IsOpenWord ω u ∧ (u, i) ∈ ω := by
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, ?_⟩, fun ⟨hu, hi⟩ k hk ↦ ?_⟩
  · have := h k (by simp; omega)
    rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at this
  · simpa using h u.length (by simp)
  · simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [List.take_append_of_le_length hk.le, List.getElem_append_left hk]
      exact hu k hk
    · simpa using hi

/-- Every prefix of an open word is open. -/
theorem take (h : IsOpenWord ω w) (m : ℕ) : IsOpenWord ω (w.take m) := by
  intro k hk
  have hkw : k < w.length := by simp at hk; omega
  have hkm : k < m := by simp at hk; omega
  simpa [List.take_take, Nat.min_eq_left hkm.le] using h k hkw

end IsOpenWord

/-- In a subgraph of the `b`-ary tree, a word is joined to the root by a walk exactly when every
edge from a proper prefix of it to the next prefix is present. -/
theorem reachable_nil_iff_isOpenWord {G : SimpleGraph (List (Fin b))} (hG : G ≤ kAryTree b)
    {w : List (Fin b)} : G.Reachable [] w ↔ IsOpenWord {x | G.Adj x.1 (x.1 ++ [x.2])} w := by
  constructor
  · rintro ⟨q⟩
    suffices ∀ v x, G.Walk v x → IsOpenWord {x | G.Adj x.1 (x.1 ++ [x.2])} v →
        IsOpenWord {x | G.Adj x.1 (x.1 ++ [x.2])} x from this _ _ q .nil
    intro v x q
    induction q with
    | nil => exact id
    | cons hadj _ ih =>
      intro hv
      refine ih ?_
      rcases kAryTree_adj.1 (hG hadj) with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact IsOpenWord.append_singleton_iff.2 ⟨hv, hadj⟩
      · exact (IsOpenWord.append_singleton_iff.1 hv).1
  · intro h
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton u i ih =>
      obtain ⟨hu, hi⟩ := IsOpenWord.append_singleton_iff.1 h
      exact (ih hu).trans hi.reachable

/-- The set of open words is infinite exactly when there are open words of every length. -/
theorem infinite_setOf_isOpenWord_iff {ω : Set (List (Fin b) × Fin b)} :
    {w | IsOpenWord ω w}.Infinite ↔ ∀ n, {w | w.length = n ∧ IsOpenWord ω w}.Nonempty := by
  constructor
  · intro h n
    by_contra hn
    refine h ((List.finite_length_lt (Fin b) n).subset fun w hw ↦ ?_)
    by_contra hlen
    exact hn ⟨w.take n, by simp at hlen ⊢; omega, hw.take n⟩
  · intro h hfin
    obtain ⟨N, hN⟩ := (hfin.image List.length).bddAbove
    obtain ⟨w, hw, hwo⟩ := h (N + 1)
    have := hN ⟨w, hwo, rfl⟩
    omega

/-! ### Open words of a Bernoulli random set of pairs -/

/-- The number of open words of length `n`. -/
private def gen (ω : Set (List (Fin b) × Fin b)) (n : ℕ) : ℕ :=
  {w : List (Fin b) | w.length = n ∧ IsOpenWord ω w}.ncard

/-- There are finitely many open words of each length. -/
private theorem finite_level (ω : Set (List (Fin b) × Fin b)) (n : ℕ) :
    {w : List (Fin b) | w.length = n ∧ IsOpenWord ω w}.Finite :=
  (List.finite_length_eq (Fin b) n).subset fun _ hw ↦ hw.1

/-- The only open word of length `0` is the root. -/
private theorem gen_zero (ω : Set (List (Fin b) × Fin b)) : gen ω 0 = 1 := by
  have : {w : List (Fin b) | w.length = 0 ∧ IsOpenWord ω w} = {[]} := by
    ext w
    simp only [List.length_eq_zero_iff, mem_ofPred_eq, mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    exact IsOpenWord.nil
  rw [gen, this, ncard_singleton]

/-- The open words of length `n + 1` are the open children `u ++ [i]`, `(u, i) ∈ ω`, of the open
words `u` of length `n`. -/
private theorem gen_succ (ω : Set (List (Fin b) × Fin b)) (n : ℕ) :
    gen ω (n + 1) = (ω ∩ {w | w.length = n ∧ IsOpenWord ω w} ×ˢ univ).ncard := by
  have himage : {w : List (Fin b) | w.length = n + 1 ∧ IsOpenWord ω w} =
      (fun x : List (Fin b) × Fin b ↦ x.1 ++ [x.2]) ''
        (ω ∩ {w | w.length = n ∧ IsOpenWord ω w} ×ˢ univ) := by
    ext w
    constructor
    · rintro ⟨hlen, hw⟩
      rcases w.eq_nil_or_concat' with rfl | ⟨u, i, rfl⟩
      · simp at hlen
      · obtain ⟨hu, hi⟩ := IsOpenWord.append_singleton_iff.1 hw
        exact ⟨(u, i), ⟨hi, ⟨by simpa using hlen, hu⟩, trivial⟩, rfl⟩
    · rintro ⟨⟨u, i⟩, ⟨hi, ⟨hlen, hu⟩, -⟩, rfl⟩
      exact ⟨by simpa using hlen, IsOpenWord.append_singleton_iff.2 ⟨hu, hi⟩⟩
  rw [gen, himage, ncard_image_of_injective]
  rintro ⟨u, i⟩ ⟨u', i'⟩ h
  obtain ⟨rfl, h⟩ := List.append_inj' h rfl
  simpa using h

/-- The pairs `(u, i)` with `u` of length less than `n`. -/
private def below (b n : ℕ) : Set (List (Fin b) × Fin b) :=
  {x | x.1.length < n}

/-- There are finitely many pairs `(u, i)` with `u` of length less than `n`. -/
private theorem finite_below (b n : ℕ) : (below b n).Finite :=
  ((List.finite_length_lt (Fin b) n).prod (finite_univ (α := Fin b))).subset
    fun _ hx ↦ ⟨hx, trivial⟩

/-- Whether a word of length at most `m` is open only depends on the pairs `(u, i)` with `u` of
length less than `m`. -/
private theorem isOpenWord_inter_below {ω : Set (List (Fin b) × Fin b)} {w : List (Fin b)}
    {m : ℕ} (hw : w.length ≤ m) : IsOpenWord (ω ∩ below b m) w ↔ IsOpenWord ω w :=
  ⟨fun h k hk ↦ (h k hk).1, fun h k hk ↦ ⟨h k hk, by simp [below]; omega⟩⟩

/-- The number of open words of length `n ≤ m` only depends on the pairs `(u, i)` with `u` of
length less than `m`. -/
private theorem gen_inter_below {ω : Set (List (Fin b) × Fin b)} {n m : ℕ} (h : n ≤ m) :
    gen (ω ∩ below b m) n = gen ω n :=
  congrArg ncard <| ext fun _ ↦ and_congr_right fun hw ↦ isOpenWord_inter_below (hw ▸ h)

/-- The number of open words of length `n` is a measurable function of `ω`. -/
private theorem measurable_gen (n : ℕ) :
    Measurable fun ω : Set (List (Fin b) × Fin b) ↦ gen ω n :=
  measurable_of_inter_eq (finite_below b n) fun _ ↦ gen_inter_below le_rfl

variable (p : I)

/-- The open words of length `n` only depend on the pairs `(u, i)` with `u` of length less
than `n`. -/
private theorem level_inter_below (ω : Set (List (Fin b) × Fin b)) (n : ℕ) :
    {w | w.length = n ∧ IsOpenWord (ω ∩ below b n) w} = {w | w.length = n ∧ IsOpenWord ω w} :=
  ext fun _ ↦ and_congr_right fun hw ↦ isOpenWord_inter_below hw.le

/-- **One generation step.** Let `E` be an event that only depends on the pairs `(u, i)` with `u`
of length less than `n`, and `A` a finite set of words of length `n`. On `E`, if the open words of
length `n` are those of `A`, the number of open words of length `n + 1` has law `Bin(#A * b, p)`,
independently of `E`. -/
private theorem setBernoulli_level_eq_gen_succ {n : ℕ}
    {E : Set (Set (List (Fin b) × Fin b))} (hEn : ∀ ω, ω ∩ below b n ∈ E ↔ ω ∈ E)
    {A : Finset (List (Fin b))} (hA : ∀ w ∈ A, w.length = n) (k : ℕ) :
    setBer(univ, p) {ω | (ω ∈ E ∧ {w | w.length = n ∧ IsOpenWord ω w} = ↑A) ∧
        gen ω (n + 1) = k} =
      setBer(univ, p) {ω | ω ∈ E ∧ {w | w.length = n ∧ IsOpenWord ω w} = ↑A} *
        binomial (A.card * b) p {k} := by
  set F : Set (List (Fin b) × Fin b) := ↑A ×ˢ univ
  have hF : F.Finite := A.finite_toSet.prod finite_univ
  set E' := {ω | ω ∈ E ∧ {w | w.length = n ∧ IsOpenWord ω w} = ↑A}
  have hE'n : ∀ ω, ω ∩ below b n ∈ E' ↔ ω ∈ E' := fun ω ↦ by
    simp only [E', mem_ofPred_eq, hEn, level_inter_below]
  have hdisj : Disjoint (below b n) F := disjoint_left.2 fun x hx hx' ↦ by
    have := hA _ hx'.1
    simp only [below, mem_ofPred_eq] at hx
    omega
  -- On `E'`, the open words of length `n + 1` are counted by the trace of `ω` on `F`.
  have hev : {ω | (ω ∈ E ∧ {w | w.length = n ∧ IsOpenWord ω w} = ↑A) ∧ gen ω (n + 1) = k} =
      (· ∩ below b n) ⁻¹' E' ∩ (· ∩ F) ⁻¹' (Set.ncard ⁻¹' {k}) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, hE'n]
    refine and_congr_right fun hω ↦ ?_
    rw [gen_succ, show _ = _ from hω.2]
    exact mem_singleton_iff.symm
  have hFcard : F.ncard = A.card * b := by
    rw [ncard_prod, ncard_coe_finset, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hev, (indepFun_inter_setBernoulli hdisj p).measure_inter_preimage_eq_mul _ _
      (measurableSet_of_inter_mem_iff (finite_below b n) hE'n)
      (measurable_ncard (measurableSet_singleton k)), ← hFcard, ← univ_inter F,
    ← setBernoulli_setOf_ncard_inter hF p k, univ_inter]
  congr 1
  exact congrArg _ (ext fun ω ↦ hE'n ω)

/-- The words of length `n`. -/
private def wordsOfLength (b n : ℕ) : Finset (List (Fin b)) :=
  (List.finite_length_eq (Fin b) n).toFinset

/-- **Splitting by the open words of length `n`.** The probability of a measurable event is the sum,
over the sets `A` of words of length `n`, of the probabilities of the event together with the event
that the open words of length `n` are those of `A`. -/
private theorem setBernoulli_eq_sum_level {S : Set (Set (List (Fin b) × Fin b))}
    (hS : MeasurableSet S) (n : ℕ) :
    setBer(univ, p) S = ∑ A ∈ (wordsOfLength b n).powerset,
      setBer(univ, p) {ω | ω ∈ S ∧ {w | w.length = n ∧ IsOpenWord ω w} = ↑A} := by
  classical
  have hsplit :
      S = ⋃ A ∈ (wordsOfLength b n).powerset,
        {ω | ω ∈ S ∧ {w | w.length = n ∧ IsOpenWord ω w} = ↑A} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun h ↦ ⟨(finite_level ω n).toFinset, Finset.mem_powerset.2 fun x hx ↦ ?_, h,
      by simp⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
    simp only [Finite.mem_toFinset, mem_ofPred_eq] at hx
    simpa [wordsOfLength] using hx.1
  conv_lhs => rw [hsplit]
  refine measure_biUnion_finset (fun A _ A' _ hAA' ↦ disjoint_left.2 fun ω hω hω' ↦
    hAA' (Finset.coe_injective (hω.2.symm.trans hω'.2))) fun A _ ↦ ?_
  rw [ofPred_and, ofPred_mem_eq]
  exact hS.inter <| measurableSet_of_inter_mem_iff (finite_below b n) fun ω ↦ by
    simp only [mem_ofPred_eq, level_inter_below]

/-- The transition of the generation sizes: given the sizes of the generations up to `n`, the
size of generation `n + 1` has law `Bin(w_n * b, p)`, where `w_n` is the size of generation `n`. -/
private theorem setBernoulli_gen_succ (n : ℕ) (w : Fin (n + 1) → ℕ) (k : ℕ) :
    setBer(univ, p) {ω : Set (List (Fin b) × Fin b) |
        (∀ i : Fin (n + 1), gen ω i = w i) ∧ gen ω (n + 1) = k} =
      setBer(univ, p) {ω : Set (List (Fin b) × Fin b) | ∀ i : Fin (n + 1), gen ω i = w i} *
        binomial (w (Fin.last n) * b) p {k} := by
  set H := {ω : Set (List (Fin b) × Fin b) | ∀ i : Fin (n + 1), gen ω i = w i}
  have hHn : ∀ ω, ω ∩ below b n ∈ H ↔ ω ∈ H := fun ω ↦
    forall_congr' fun i ↦ by rw [gen_inter_below (Fin.is_le i)]
  have hHmeas : MeasurableSet H := measurableSet_of_inter_mem_iff (finite_below b n) hHn
  have hHk : MeasurableSet {ω : Set (List (Fin b) × Fin b) |
      (∀ i : Fin (n + 1), gen ω i = w i) ∧ gen ω (n + 1) = k} := by
    rw [ofPred_and]
    exact hHmeas.inter (measurable_gen (n + 1) (measurableSet_singleton k))
  rw [setBernoulli_eq_sum_level p hHk n, setBernoulli_eq_sum_level p hHmeas n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  by_cases hcard : A.card = w (Fin.last n)
  · have hAn : ∀ x ∈ A, x.length = n := fun x hx ↦ by
      simpa [wordsOfLength] using Finset.mem_powerset.1 hA hx
    rw [← hcard, ← setBernoulli_level_eq_gen_succ p hHn hAn k]
    exact congrArg _ (ext fun ω ↦ by simp only [H, mem_ofPred_eq]; tauto)
  · -- On `H`, generation `n` has `w_n` open words, so the set of them cannot be `A`.
    have hempty : {ω | ω ∈ H ∧ {w | w.length = n ∧ IsOpenWord ω w} = ↑A} = ∅ :=
      eq_empty_of_forall_notMem fun ω ⟨hω, hA⟩ ↦ hcard <| by
        have := hω (Fin.last n)
        rwa [Fin.val_last, gen, hA, ncard_coe_finset] at this
    rw [hempty, measure_empty, zero_mul]
    exact measure_mono_null (fun ω hω ↦ hempty ▸ ⟨hω.1.1, hω.2⟩) measure_empty

/-- The cylinder formula for the generation sizes: their first `n + 1` values are `w` with the
probability that the Galton–Watson chain with offspring law `Bin(b, p)` follows `w`. -/
private theorem setBernoulli_gen_prefix (n : ℕ) (w : Fin (n + 1) → ℕ) :
    setBer(univ, p) {ω : Set (List (Fin b) × Fin b) | ∀ i : Fin (n + 1), gen ω i = w i} =
      Measure.dirac 1 {w 0} * ∏ i : Fin n, (binomial b p).gwKernel (w i.castSucc) {w i.succ} := by
  induction n with
  | zero =>
    by_cases h : w 0 = 1
    · simp [Fin.forall_fin_one, gen_zero, h]
    · simp [Fin.forall_fin_one, gen_zero, Ne.symm h]
  | succ n ih =>
    have hset : {ω : Set (List (Fin b) × Fin b) | ∀ i : Fin (n + 2), gen ω i = w i} =
        {ω | (∀ i : Fin (n + 1), gen ω i = Fin.init w i) ∧
          gen ω (n + 1) = w (Fin.last (n + 1))} := by
      ext ω
      simp [Fin.forall_fin_succ', Fin.init]
    rw [hset, setBernoulli_gen_succ, ih, Fin.prod_univ_castSucc, Measure.gwKernel_apply,
      binomial_convolutionPower, mul_assoc]
    simp [Fin.init]

/-- The numbers of open words of the successive lengths, for a Bernoulli random set of pairs
`(u, i)` with parameter `p`, form a Galton–Watson process with offspring law `Bin(b, p)`. -/
private theorem isGaltonWatson_gen :
    Measure.IsGaltonWatson (binomial b p) (fun n (ω : Set (List (Fin b) × Fin b)) ↦ gen ω n)
      setBer(univ, p) := by
  rw [Measure.isGaltonWatson_iff,
    hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _ fun n ↦ (measurable_gen n).aemeasurable]
  intro n w
  rw [prefixLaw_singleton_eq_measure (fun i ↦ (measurable_gen _).aemeasurable),
    setBernoulli_gen_prefix]

/-- The set of open words of length `n` is nonempty exactly when there is at least one. -/
private theorem gen_ne_zero_iff {ω : Set (List (Fin b) × Fin b)} {n : ℕ} :
    gen ω n ≠ 0 ↔ {w | w.length = n ∧ IsOpenWord ω w}.Nonempty := by
  rw [gen, ← Nat.pos_iff_ne_zero, ncard_pos (finite_level ω n)]

/-! ### Bond percolation on the `b`-ary tree -/

/-- The edge from a word `u` to its child `u ++ [i]`. -/
private def childEdge (b : ℕ) : List (Fin b) × Fin b ↪ Sym2 (List (Fin b)) where
  toFun x := s(x.1, x.1 ++ [x.2])
  inj' := by
    rintro ⟨u, i⟩ ⟨u', i'⟩ h
    rcases Sym2.eq_iff.1 h with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · simpa using h
    · simpa using congrArg List.length h

/-- The edge from a word to one of its children is an edge of the tree. -/
private theorem childEdge_mem_edgeSet (x : List (Fin b) × Fin b) :
    childEdge b x ∈ (kAryTree b).edgeSet :=
  kAryTree_adj.2 (.inl ⟨x.2, rfl⟩)

/-- The pairs `(u, i)` whose edge from `u` to `u ++ [i]` is present in `G`. -/
private def openSlots (G : SimpleGraph (List (Fin b))) : Set (List (Fin b) × Fin b) :=
  {x | G.Adj x.1 (x.1 ++ [x.2])}

/-- The set of open pairs is a measurable function of the graph. -/
private theorem measurable_openSlots : Measurable (openSlots (b := b)) :=
  measurable_set_iff.2 fun x ↦ by
    simp only [openSlots, mem_ofPred_eq]
    fun_prop

end TauCeti

namespace TauCeti.Probability

open TauCeti

variable {b : ℕ}

/-- **Bernoulli bond percolation on the `b`-ary tree.** The law of the graph of open edges when
each edge of `kAryTree b` is open with probability `p`, independently of the others. -/
def treePercolation (b : ℕ) (p : I) : Measure (SimpleGraph (List (Fin b))) :=
  setBer((kAryTree b).edgeSet, p).map SimpleGraph.fromEdgeSet

/-- Unfolds `treePercolation`. -/
theorem treePercolation_def (b : ℕ) (p : I) :
    treePercolation b p = setBer((kAryTree b).edgeSet, p).map SimpleGraph.fromEdgeSet :=
  (rfl)

instance (b : ℕ) (p : I) : IsProbabilityMeasure (treePercolation b p) :=
  inferInstanceAs (IsProbabilityMeasure (setBer((kAryTree b).edgeSet, p).map _))

/-- The number of words of length `n` joined to the root `[]` by a walk of open edges: the size
of generation `n` of the open cluster of the root. -/
def treeGeneration (b n : ℕ) (G : SimpleGraph (List (Fin b))) : ℕ :=
  {w : List (Fin b) | w.length = n ∧ G.Reachable [] w}.ncard

/-- Unfolds `treeGeneration`. -/
theorem treeGeneration_def (b n : ℕ) (G : SimpleGraph (List (Fin b))) :
    treeGeneration b n G = {w : List (Fin b) | w.length = n ∧ G.Reachable [] w}.ncard :=
  (rfl)

/-- Almost every percolation configuration is a subgraph of the tree. -/
theorem treePercolation_ae_le_kAryTree (p : I) : ∀ᵐ G ∂treePercolation b p, G ≤ kAryTree b := by
  have hmeas : MeasurableSet {G : SimpleGraph (List (Fin b)) | G ≤ kAryTree b} := by
    have : {G : SimpleGraph (List (Fin b)) | G ≤ kAryTree b} =
        ⋂ u, ⋂ v, {G | G.Adj u v → (kAryTree b).Adj u v} := by
      ext G
      simp only [mem_ofPred_eq, mem_iInter, SimpleGraph.le_iff_adj]
    rw [this]
    exact .iInter fun u ↦ .iInter fun v ↦ measurableSet_setOfPred.2 (by fun_prop)
  rw [treePercolation, ae_map_iff SimpleGraph.measurable_fromEdgeSet.aemeasurable hmeas]
  filter_upwards [setBernoulli_ae_subset] with S hS
  rw [← SimpleGraph.fromEdgeSet_edgeSet (kAryTree b)]
  exact SimpleGraph.fromEdgeSet_mono hS

/-- The edges from the words to their children are open independently, with probability `p`. -/
private theorem map_openSlots_treePercolation (p : I) :
    (treePercolation b p).map openSlots = setBer(univ, p) := by
  have hcomp : openSlots ∘ SimpleGraph.fromEdgeSet = fun S ↦ childEdge b ⁻¹' S := by
    funext S
    ext x
    simp only [Function.comp_apply, openSlots, mem_ofPred_eq, SimpleGraph.fromEdgeSet_adj,
      mem_preimage, ne_eq]
    exact and_iff_left fun h ↦ by simpa using congrArg List.length h
  rw [treePercolation, Measure.map_map measurable_openSlots SimpleGraph.measurable_fromEdgeSet,
    hcomp, map_preimage_setBernoulli,
    show childEdge b ⁻¹' (kAryTree b).edgeSet = univ from eq_univ_of_forall childEdge_mem_edgeSet]

/-- On a subgraph of the tree, the size of generation `n` of the open cluster of the root is the
number of open words of length `n`. -/
private theorem treeGeneration_eq_gen {G : SimpleGraph (List (Fin b))} (hG : G ≤ kAryTree b)
    (n : ℕ) : treeGeneration b n G = gen (openSlots G) n :=
  congrArg ncard <| ext fun _ ↦ and_congr_right fun _ ↦ reachable_nil_iff_isOpenWord hG

/-- **The generations of the open cluster of the root form a Galton–Watson process.** Under
Bernoulli(`p`) bond percolation on the `b`-ary tree, the sizes of the successive generations of
the open cluster of the root form a Galton–Watson process with offspring law `Bin(b, p)`. -/
theorem isGaltonWatson_treeGeneration (b : ℕ) (p : I) :
    Measure.IsGaltonWatson (binomial b p) (fun n G ↦ treeGeneration b n G)
      (treePercolation b p) := by
  have hslots : HasLaw openSlots setBer(univ, p) (treePercolation b p) :=
    ⟨measurable_openSlots.aemeasurable, map_openSlots_treePercolation p⟩
  rw [Measure.isGaltonWatson_iff]
  refine ((Measure.isGaltonWatson_iff.1 (isGaltonWatson_gen p)).comp hslots).congr ?_
  filter_upwards [treePercolation_ae_le_kAryTree p] with G hG
  funext n
  exact treeGeneration_eq_gen hG n

/-- In a subgraph of the tree, the open cluster of the root is infinite exactly when every
generation of it is nonempty. -/
theorem infinite_supp_connectedComponentMk_nil_iff {G : SimpleGraph (List (Fin b))}
    (hG : G ≤ kAryTree b) :
    (G.connectedComponentMk []).supp.Infinite ↔ ∀ n, treeGeneration b n G ≠ 0 := by
  have hsupp : (G.connectedComponentMk []).supp = {w | IsOpenWord (openSlots G) w} := by
    ext w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      mem_ofPred_eq]
    exact SimpleGraph.reachable_comm.trans (reachable_nil_iff_isOpenWord hG)
  simp only [hsupp, treeGeneration_eq_gen hG, gen_ne_zero_iff]
  exact infinite_setOf_isOpenWord_iff

/-- The open cluster of the root is infinite with probability `1 - q`, where `q` is the extinction
probability of the Galton–Watson process with offspring law `Bin(b, p)`. -/
theorem treePercolation_real_infinite_supp (b : ℕ) (p : I) :
    (treePercolation b p).real {G | (G.connectedComponentMk []).supp.Infinite} =
      1 - (binomial b p).extinctionProb := by
  have hae : {G : SimpleGraph (List (Fin b)) | (G.connectedComponentMk []).supp.Infinite} =ᵐ[
      treePercolation b p] openSlots ⁻¹' {ω | ∃ n, gen ω n = 0}ᶜ := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [treePercolation_ae_le_kAryTree p] with G hG
    simp [infinite_supp_connectedComponentMk_nil_iff hG, treeGeneration_eq_gen hG]
  have hmeas : MeasurableSet {ω : Set (List (Fin b) × Fin b) | ∃ n, gen ω n = 0} := by
    rw [ofPred_exists]
    exact .iUnion fun n ↦ measurable_gen n (measurableSet_singleton 0)
  rw [measureReal_congr hae, ← map_measureReal_apply measurable_openSlots hmeas.compl,
    map_openSlots_treePercolation, probReal_compl_eq_one_sub hmeas,
    (isGaltonWatson_gen p).measureReal_exists_eq_zero]

/-- **The percolation criterion on the `b`-ary tree.** The open cluster of the root is infinite
with positive probability exactly when `b p > 1`, or `b = 1` and `p = 1`. -/
theorem zero_lt_treePercolation_real_infinite_supp_iff (b : ℕ) (p : I) :
    0 < (treePercolation b p).real {G | (G.connectedComponentMk []).supp.Infinite} ↔
      1 < (b : ℝ) * p ∨ (b = 1 ∧ p = 1) := by
  rw [treePercolation_real_infinite_supp, sub_pos,
    (Measure.extinctionProb_le_one (ν := binomial b p)).lt_iff_ne, ne_eq,
    Measure.extinctionProb_eq_one_iff, not_and_or, not_le, not_not,
    binomial_singleton_one_eq_one_iff, offspringMean_binomial, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg b), ENNReal.one_lt_ofReal]

/-- **The critical probability of the `b`-ary tree is `1 / b`.** For `b ≥ 2`, the open cluster
of the root is infinite with positive probability exactly when `p > 1 / b`. -/
theorem zero_lt_treePercolation_real_infinite_supp_iff_inv_lt {b : ℕ} (hb : 2 ≤ b) (p : I) :
    0 < (treePercolation b p).real {G | (G.connectedComponentMk []).supp.Infinite} ↔
      (b : ℝ)⁻¹ < p := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [zero_lt_treePercolation_real_infinite_supp_iff, inv_lt_iff_one_lt_mul₀' hb0]
  exact or_iff_left fun h ↦ by omega

/-! ### Checks -/

section Checks

/-- With `b = 0` the tree is the single vertex `[]`, so the open cluster of the root is finite
almost surely. -/
example (p : I) :
    (treePercolation 0 p).real {G | (G.connectedComponentMk []).supp.Infinite} = 0 := by
  simp_rw [treePercolation_real_infinite_supp, binomial_zero, Measure.extinctionProb_dirac_zero,
    sub_self]

/-- With `b = 1` and `p = 1` every edge of the ray is open, so the open cluster of the root is
infinite almost surely. -/
example : (treePercolation 1 1).real {G | (G.connectedComponentMk []).supp.Infinite} = 1 := by
  simp_rw [treePercolation_real_infinite_supp, binomial_one_right,
    Measure.extinctionProb_dirac_one, sub_zero]

/-- With `b = 1` and `p < 1` the open cluster of the ray is finite almost surely. -/
example (p : I) (hp : p < 1) :
    (treePercolation 1 p).real {G | (G.connectedComponentMk []).supp.Infinite} = 0 := by
  refine le_antisymm (not_lt.1 fun h ↦ ?_) measureReal_nonneg
  rcases (zero_lt_treePercolation_real_infinite_supp_iff 1 p).1 h with h | ⟨-, rfl⟩
  · exact absurd (one_mul (p : ℝ) ▸ Nat.cast_one (R := ℝ) ▸ h) (not_lt.2 p.property.2)
  · exact lt_irrefl _ hp

end Checks

end TauCeti.Probability

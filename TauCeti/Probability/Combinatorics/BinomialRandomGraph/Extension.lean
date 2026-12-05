/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty.Finite
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic

/-!
# Extension witnesses in binomial random graphs

Fix disjoint finite vertex sets `s, t` with `|s| = r` and `|t| = k - r`, and write
`q = p ^ r * (1 - p) ^ (k - r)`. A vertex `z` outside `s ∪ t` witnesses the request `(s, t)` when
the pairs joining `z` to `s` are edges and those joining `z` to `t` are not. These pairs are
non-diagonal, the pairs of distinct candidates are disjoint, and so in `G(V, p)`:

* each candidate is a witness with probability `q`;
* the witness events of all vertices are mutually independent;
* no vertex of a finite candidate set `C` disjoint from `s ∪ t` is a witness with probability
  `(1 - q) ^ |C|`.

On a finite vertex type with `n` vertices the request has the `n - k` candidates outside `s ∪ t`.
A union bound over the requests of size at most `d`, of which there are `C(n, k) C(k, r)` with
`k` vertices and `r` positive ones, bounds the probability that `G(V, p)` fails the bounded
extension property by

    B_d(n, p) = ∑_{k ≤ d} ∑_{r ≤ k} C(n, k) C(k, r) (1 - p ^ r (1 - p) ^ (k - r)) ^ (n - k).

This bound is the probabilistic input to the first-order zero–one law for `G(n, p)`. Its
deterministic counterpart is that a graph with the bounded extension property up to `d` agrees with
the Rado graph on every sentence of quantifier rank at most `d + 1`; for fixed `0 < p < 1` the
bound `B_d(n, p)` tends to `0` as `n → ∞`.

## Main definitions

* `TauCeti.extensionError` — the failure bound `B_d(n, p)`.

## Main results

* `SimpleGraph.binomialRandom_setOf_isExtensionWitness` — a candidate is a witness with
  probability `p ^ |s| * (1 - p) ^ |t|`;
* `SimpleGraph.iIndepSet_setOf_isExtensionWitness_binomialRandom` — the witness events are
  independent;
* `SimpleGraph.binomialRandom_setOf_forall_not_isExtensionWitness` — the no-witness probability
  `(1 - q) ^ |C|`;
* `SimpleGraph.binomialRandom_real_setOf_not_hasExtensionPropertyUpTo_le` — `G(V, p)` fails the
  bounded extension property up to `d` with probability at most `B_d(|V|, p)`.

## References

* R. Fagin, *Probabilities on finite models*, J. Symbolic Logic 41 (1976), 50–58.
* P. J. Cameron, *The random graph*, in *The Mathematics of Paul Erdős II*, Springer, 1997; the
  proof of its Theorem 6 bounds the failure of the extension axioms by a union bound over requests.
* J. Spencer, *The Strange Logic of Random Graphs*, Springer, 2001, Chapter 2.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval TauCeti.Probability
open scoped ENNReal Finset

namespace TauCeti

/-- The failure bound `B_d(n, p)` for the bounded extension property up to `d` of `G(n, p)`:
the sum over the request sizes `k ≤ d` and the numbers `r ≤ k` of positive vertices of
`C(n, k) C(k, r) (1 - p ^ r (1 - p) ^ (k - r)) ^ (n - k)`. A request size `k > n` contributes `0`,
since then `C(n, k) = 0`. -/
noncomputable def extensionError (d n : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (k + 1),
    (n.choose k * k.choose r : ℝ) * (1 - p ^ r * (1 - p) ^ (k - r)) ^ (n - k)

theorem extensionError_def (d n : ℕ) (p : ℝ) :
    extensionError d n p = ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (k + 1),
      (n.choose k * k.choose r : ℝ) * (1 - p ^ r * (1 - p) ^ (k - r)) ^ (n - k) :=
  (rfl)

/-- Each term of `B_d(n, p)` is nonnegative for `0 ≤ p ≤ 1`. -/
private theorem extensionError_term_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n k r : ℕ) :
    0 ≤ (n.choose k * k.choose r : ℝ) * (1 - p ^ r * (1 - p) ^ (k - r)) ^ (n - k) := by
  have hq : p ^ r * (1 - p) ^ (k - r) ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hp₀ hp₁) (pow_le_one₀ (by linarith) (by linarith))
      (pow_nonneg (by linarith) _) zero_le_one).trans_eq (one_mul 1)
  exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)

/-- `B_d(n, p)` is nonnegative for `0 ≤ p ≤ 1`. -/
theorem extensionError_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (d n : ℕ) :
    0 ≤ extensionError d n p :=
  Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ =>
    extensionError_term_nonneg hp₀ hp₁ n k r

/-- `B_d(n, p)` is monotone in the budget `d` for `0 ≤ p ≤ 1`. -/
theorem extensionError_monotone {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    Monotone fun d => extensionError d n p := by
  intro d d' hd
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun k _ _ => Finset.sum_nonneg fun r _ => extensionError_term_nonneg hp₀ hp₁ n k r

/-- `B_d(n, p)` is symmetric under `p ↦ 1 - p`: exchanging the roles of the positive and the
negative vertices of a request matches the terms. -/
theorem extensionError_one_sub (d n : ℕ) (p : ℝ) :
    extensionError d n (1 - p) = extensionError d n p := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  rw [Nat.add_sub_cancel, Nat.choose_symm hr, Nat.sub_sub_self hr, sub_sub_cancel,
    mul_comm ((1 - p) ^ (k - r))]

end TauCeti

namespace SimpleGraph

variable {V : Type*} (p : I)

/-- No vertex of the request witnesses it. -/
private theorem setOf_isExtensionWitness_eq_empty {s t : Finset V} {z : V} (hz : z ∈ s ∨ z ∈ t) :
    {G : SimpleGraph V | G.IsExtensionWitness s t z} = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h =>
    hz.elim (h.notMem_left ·) (h.notMem_right ·)

/-- Away from the negative set, the witness event of `z` is an intersection of finitely many
adjacency events of `z` and their complements. -/
private theorem setOf_isExtensionWitness_eq_biInter {s t : Finset V} {z : V} (hzt : z ∉ t) :
    {G : SimpleGraph V | G.IsExtensionWitness s t z} =
      (⋂ u ∈ s, {G | G.Adj z u}) ∩ ⋂ w ∈ t, {G | G.Adj z w}ᶜ := by
  ext G
  simp [isExtensionWitness_iff, hzt]

/-- The witness event of `z` is measurable for every σ-algebra in which the adjacencies of `z` to
the vertices of the request are measurable. -/
private theorem measurableSet_setOf_isExtensionWitness_of {m : MeasurableSpace (SimpleGraph V)}
    {s t : Finset V} {z : V} (h : ∀ u, u ∈ s ∨ u ∈ t → MeasurableSet[m] {G | G.Adj z u}) :
    MeasurableSet[m] {G : SimpleGraph V | G.IsExtensionWitness s t z} := by
  by_cases hzt : z ∈ t
  · rw [setOf_isExtensionWitness_eq_empty (.inr hzt)]
    -- `m` is not the instance on `SimpleGraph V`, so it is passed explicitly.
    exact @MeasurableSet.empty _ m
  · rw [setOf_isExtensionWitness_eq_biInter hzt]
    exact (Finset.measurableSet_biInter _ fun u hu => h u (.inl hu)).inter
      (Finset.measurableSet_biInter _ fun w hw => (h w (.inr hw)).compl)

/-- Whether `z` witnesses a request is measurable: it reads finitely many adjacencies of `z`. -/
theorem measurableSet_setOf_isExtensionWitness (s t : Finset V) (z : V) :
    MeasurableSet {G : SimpleGraph V | G.IsExtensionWitness s t z} :=
  measurableSet_setOf_isExtensionWitness_of fun u _ =>
    measurableSet_setOfPred.2 (measurable_iff_adj.1 measurable_id z u)

section Countable

variable [Countable V]

/-- **Witness events are independent.** In `G(V, p)` the events that the vertices witness a fixed
request are mutually independent: the witness event of a vertex outside the request reads the pairs
joining it to the request, which are disjoint for distinct such vertices, and the witness event of a
vertex of the request is empty. -/
theorem iIndepSet_setOf_isExtensionWitness_binomialRandom (s t : Finset V) :
    iIndepSet (fun z => {G : SimpleGraph V | G.IsExtensionWitness s t z}) G(V, p) := by
  -- The block of `z` is the set of pairs joining `z` to the request, or empty if `z` lies in it.
  let B : V → Set (Sym2 V) := fun z => {e | z ∉ s ∧ z ∉ t ∧ ∃ u, (u ∈ s ∨ u ∈ t) ∧ e = s(z, u)}
  have hB : Pairwise (Function.onFun Disjoint B) := by
    intro z z' hzz'
    rw [Function.onFun, Set.disjoint_left]
    rintro e ⟨hzs, hzt, u, -, rfl⟩ ⟨-, -, u', hu', he⟩
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨rfl, -⟩
    · exact hzz' h
    · exact hu'.elim hzs hzt
  have hind := (iIndepFun_mem_edgeSet_binomialRandom p).iIndep_blockSigma
    (fun _ e _ => measurable_mem_edgeSet_apply e) hB
  rw [iIndepSet_iff_iIndep]
  refine iIndep_of_iIndep_of_le hind fun z => MeasurableSpace.generateFrom_le ?_
  rintro _ rfl
  by_cases hz : z ∈ s ∨ z ∈ t
  · rw [setOf_isExtensionWitness_eq_empty hz]
    -- The block σ-algebra is not the instance on `SimpleGraph V`, so it is passed explicitly.
    exact @MeasurableSet.empty _ (blockSigma _ (B z))
  · push Not at hz
    refine measurableSet_setOf_isExtensionWitness_of fun u hu => ?_
    have hmem : s(z, u) ∈ B z := ⟨hz.1, hz.2, u, hu, rfl⟩
    simp only [← mem_edgeSet]
    exact (@measurableSet_setOfPred _ (blockSigma _ (B z)) _).2
      (measurable_blockSigma_of_mem (Z := fun (e : Sym2 V) (G : SimpleGraph V) => e ∈ G.edgeSet)
        (S := B z) (i := s(z, u)) hmem)

/-- The probability that no vertex of `C` witnesses a request is the product of the probabilities
that each fails to, by independence of the witness events. -/
private theorem binomialRandom_setOf_forall_not_isExtensionWitness_eq_prod (s t C : Finset V) :
    G(V, p) {G | ∀ z ∈ C, ¬ G.IsExtensionWitness s t z} =
      ∏ z ∈ C, G(V, p) {G | G.IsExtensionWitness s t z}ᶜ := by
  have h := (iIndepSet_iff_iIndep _ _).1 (iIndepSet_setOf_isExtensionWitness_binomialRandom p s t)
  rw [← h.meas_biInter fun z _ =>
    (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl]
  congr 1
  ext G
  simp

/-- **Witness probability.** For disjoint finite sets `s, t` and a vertex `z` outside both,
`z` witnesses the request `(s, t)` in `G(V, p)` with probability `p ^ |s| * (1 - p) ^ |t|`. -/
theorem binomialRandom_setOf_isExtensionWitness {s t : Finset V} (hst : Disjoint s t) {z : V}
    (hzs : z ∉ s) (hzt : z ∉ t) :
    G(V, p) {G | G.IsExtensionWitness s t z} =
      (toNNReal p : ℝ≥0∞) ^ #s * (toNNReal (σ p) : ℝ≥0∞) ^ #t := by
  classical
  have hinj : Function.Injective fun u => s(z, u) := fun _ _ h => Sym2.congr_right.1 h
  have hdiag : ∀ u : Finset V, z ∉ u →
      ((u.image fun u => s(z, u) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ Sym2.diagSetᶜ := by
    intro u hzu
    simp only [Finset.coe_image, Set.image_subset_iff]
    intro w hw
    simp only [Set.mem_preimage, Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
    rintro rfl
    exact hzu hw
  have heq : {G : SimpleGraph V | G.IsExtensionWitness s t z} =
      {G | ((s.image fun u => s(z, u) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet ∧
        Disjoint ((t.image fun u => s(z, u) : Finset (Sym2 V)) : Set (Sym2 V)) G.edgeSet} := by
    ext G
    simp [isExtensionWitness_iff, hzt, Set.subset_def, Set.disjoint_left]
  rw [heq, binomialRandom_setOf_subset_and_disjoint_edgeSet p (hdiag s hzs) (hdiag t hzt)
    ((Finset.disjoint_image hinj).2 hst), Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ hinj]

/-- **Witness probability.** For disjoint finite sets `s, t` and a vertex `z` outside both,
`z` witnesses the request `(s, t)` in `G(V, p)` with probability `p ^ |s| * (1 - p) ^ |t|`. -/
theorem binomialRandom_real_setOf_isExtensionWitness {s t : Finset V} (hst : Disjoint s t) {z : V}
    (hzs : z ∉ s) (hzt : z ∉ t) :
    G(V, p).real {G | G.IsExtensionWitness s t z} = (p : ℝ) ^ #s * (1 - p : ℝ) ^ #t := by
  simp [measureReal_def, binomialRandom_setOf_isExtensionWitness p hst hzs hzt]

/-- **No witness.** For disjoint finite sets `s, t` and a finite candidate set `C` disjoint from
both, no vertex of `C` witnesses the request `(s, t)` in `G(V, p)` with probability
`(1 - p ^ |s| * (1 - p) ^ |t|) ^ |C|`. -/
theorem binomialRandom_setOf_forall_not_isExtensionWitness {s t C : Finset V}
    (hst : Disjoint s t) (hCs : Disjoint C s) (hCt : Disjoint C t) :
    G(V, p) {G | ∀ z ∈ C, ¬ G.IsExtensionWitness s t z} =
      (1 - (toNNReal p : ℝ≥0∞) ^ #s * (toNNReal (σ p) : ℝ≥0∞) ^ #t) ^ #C := by
  rw [binomialRandom_setOf_forall_not_isExtensionWitness_eq_prod, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun z hz => ?_
  rw [prob_compl_eq_one_sub (measurableSet_setOf_isExtensionWitness s t z),
    binomialRandom_setOf_isExtensionWitness p hst (Finset.disjoint_left.1 hCs hz)
      (Finset.disjoint_left.1 hCt hz)]

/-- **No witness.** For disjoint finite sets `s, t` and a finite candidate set `C` disjoint from
both, no vertex of `C` witnesses the request `(s, t)` in `G(V, p)` with probability
`(1 - p ^ |s| * (1 - p) ^ |t|) ^ |C|`. -/
theorem binomialRandom_real_setOf_forall_not_isExtensionWitness {s t C : Finset V}
    (hst : Disjoint s t) (hCs : Disjoint C s) (hCt : Disjoint C t) :
    G(V, p).real {G | ∀ z ∈ C, ¬ G.IsExtensionWitness s t z} =
      (1 - (p : ℝ) ^ #s * (1 - p : ℝ) ^ #t) ^ #C := by
  have hle : (toNNReal p : ℝ≥0∞) ^ #s * (toNNReal (σ p) : ℝ≥0∞) ^ #t ≤ 1 :=
    mul_le_one' (pow_le_one' (ENNReal.coe_le_one_iff.2
        (le_self_add.trans_eq (toNNReal_add_toNNReal_symm p))) _)
      (pow_le_one' (ENNReal.coe_le_one_iff.2
        (le_add_self.trans_eq (toNNReal_add_toNNReal_symm p))) _)
  simp [measureReal_def, binomialRandom_setOf_forall_not_isExtensionWitness p hst hCs hCt,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top]

end Countable

/-- **Unserved request.** On a finite vertex type, a disjoint request `(s, t)` has no witness in
`G(V, p)` with probability at most `(1 - p ^ |s| * (1 - p) ^ |t|) ^ (|V| - |s| - |t|)`: the
vertices outside `s ∪ t` are candidates that all fail. -/
theorem binomialRandom_real_setOf_not_exists_isExtensionWitness_le [Fintype V] {s t : Finset V}
    (hst : Disjoint s t) :
    G(V, p).real {G | ¬ ∃ z, G.IsExtensionWitness s t z} ≤
      (1 - (p : ℝ) ^ #s * (1 - p : ℝ) ^ #t) ^ (Fintype.card V - #s - #t) := by
  classical
  have hcard : #(s ∪ t)ᶜ = Fintype.card V - #s - #t := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hst, Nat.sub_sub]
  rw [← hcard, ← binomialRandom_real_setOf_forall_not_isExtensionWitness p hst
    (disjoint_compl_left.mono_right Finset.subset_union_left)
    (disjoint_compl_left.mono_right Finset.subset_union_right)]
  exact measureReal_mono (fun G hG z _ hz => hG ⟨z, hz⟩) (measure_ne_top _ _)

/-- Every request witnessing the failure of bounded extension up to `d` is a pair `(s, u \ s)`
with `u` a set of `k ≤ d` vertices and `s ⊆ u` a set of `r ≤ k` of them. -/
private theorem setOf_not_hasExtensionPropertyUpTo_subset [Fintype V] [DecidableEq V] (d : ℕ) :
    {G : SimpleGraph V | ¬ G.HasExtensionPropertyUpTo d} ⊆
      ⋃ k ∈ Finset.range (d + 1), ⋃ r ∈ Finset.range (k + 1),
        ⋃ u ∈ Finset.powersetCard k (Finset.univ : Finset V), ⋃ s ∈ Finset.powersetCard r u,
          {G | ¬ ∃ z, G.IsExtensionWitness s (u \ s) z} := by
  intro G hG
  simp only [Set.mem_ofPred_eq, hasExtensionPropertyUpTo_iff_exists_isExtensionWitness] at hG
  push Not at hG
  obtain ⟨s, t, hst, hcard, hno⟩ := hG
  simp only [Set.mem_iUnion, Finset.mem_range, Finset.mem_powersetCard, Set.mem_ofPred_eq,
    exists_prop]
  refine ⟨#s + #t, by omega, #s, by omega, s ∪ t,
    ⟨Finset.subset_univ _, Finset.card_union_of_disjoint hst⟩, s,
    ⟨Finset.subset_union_left, rfl⟩, ?_⟩
  rw [Finset.union_sdiff_cancel_left hst]
  exact fun ⟨z, hz⟩ => hno z hz

/-- **Extension-failure bound.** On a finite vertex type with `n` vertices, `G(V, p)` fails the
bounded extension property up to `d` with probability at most `B_d(n, p)`
(`TauCeti.extensionError`). No relation between `n` and `d` is needed: requests larger than `n`
do not exist and their terms in `B_d(n, p)` vanish. -/
theorem binomialRandom_real_setOf_not_hasExtensionPropertyUpTo_le [Fintype V] (d : ℕ) :
    G(V, p).real {G | ¬ G.HasExtensionPropertyUpTo d} ≤
      TauCeti.extensionError d (Fintype.card V) p := by
  classical
  calc G(V, p).real {G | ¬ G.HasExtensionPropertyUpTo d}
      ≤ ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (k + 1),
          ∑ u ∈ Finset.powersetCard k (Finset.univ : Finset V), ∑ s ∈ Finset.powersetCard r u,
            G(V, p).real {G | ¬ ∃ z, G.IsExtensionWitness s (u \ s) z} := by
        refine (measureReal_mono (setOf_not_hasExtensionPropertyUpTo_subset d)
          (measure_ne_top _ _)).trans ?_
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        exact (measureReal_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun u _ => measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ Finset.range (d + 1), ∑ r ∈ Finset.range (k + 1),
          ∑ u ∈ Finset.powersetCard k (Finset.univ : Finset V), ∑ s ∈ Finset.powersetCard r u,
            (1 - (p : ℝ) ^ r * (1 - p : ℝ) ^ (k - r)) ^ (Fintype.card V - k) := by
        gcongr with k _ r _ u hu s hs
        rw [Finset.mem_powersetCard] at hu hs
        have hsd : #(u \ s) = k - r := by rw [Finset.card_sdiff_of_subset hs.1, hu.2, hs.2]
        have hrk : r ≤ k := hs.2 ▸ hu.2 ▸ Finset.card_le_card hs.1
        refine (binomialRandom_real_setOf_not_exists_isExtensionWitness_le p
          Finset.disjoint_sdiff).trans_eq ?_
        rw [hsd, hs.2, show Fintype.card V - r - (k - r) = Fintype.card V - k by omega]
    _ = TauCeti.extensionError d (Fintype.card V) p := by
        rw [TauCeti.extensionError_def]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
        -- Each `k`-set `u` has `C(k, r)` subsets `s` of size `r`, and there are `C(n, k)` sets `u`.
        calc _ = ∑ _u ∈ Finset.powersetCard k (Finset.univ : Finset V),
              (k.choose r : ℝ) * (1 - (p : ℝ) ^ r * (1 - p : ℝ) ^ (k - r)) ^ (Fintype.card V - k) :=
              Finset.sum_congr rfl fun u hu => by simp [(Finset.mem_powersetCard.1 hu).2]
          _ = _ := by simp [mul_assoc]

end SimpleGraph

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Graph.BoundedExtension
public import TauCeti.ModelTheory.Graph.Random
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Extension

/-!
# The first-order zero–one law for binomial random graphs

For a sentence `φ` of the first-order language of graphs, `TauCeti.sentenceProbability n p φ` is
the probability `Pr(G(n, p) ⊨ φ)` that the binomial random graph on `Fin n` with edge probability
`p` satisfies `φ`. This file proves the zero–one law of Glebskii–Kogan–Liogon'kii–Talanov and
Fagin for these graphs: for fixed `0 < p < 1`,

    Pr(G(n, p) ⊨ φ) → 1 if the Rado graph satisfies φ, and → 0 otherwise.

The proof combines two inputs. If a graph `H` has the extension property up to `d`, then every
graph with that property agrees with `H` on the sentences of quantifier rank at most `d + 1`
(`SimpleGraph.realize_sentence_iff_of_hasExtensionPropertyUpTo`), and `G(n, p)` fails the property
with probability at most `B_d(n, p)`
(`SimpleGraph.binomialRandom_real_setOf_not_hasExtensionPropertyUpTo_le`).
So `Pr(G(n, p) ⊨ φ)` is within `B_d(n, p)` of the truth value of `φ` in `H`, uniformly over the
sentences of rank at most `d + 1`. The Rado graph has the extension property up to every `d`, and
`B_d(n, p) → 0` for fixed `0 < p < 1`, which gives the limit.

The limits identify the almost-sure theory of `G(n, p)`, the sentences whose probability tends to
`1`, with the complete theory of the Rado graph; in particular it does not depend on `p`. Positive
probabilities also produce finite models: every sentence true in the Rado graph, and every finite
set of axioms of the random-graph theory, has a model on `Fin n` for all sufficiently large `n`,
although the whole theory has only infinite models.

## Main definitions

* `TauCeti.sentenceProbability n p φ`: the probability that `G(n, p)` satisfies `φ`.

## Main results

* `TauCeti.one_sub_extensionError_le_sentenceProbability` and
  `TauCeti.sentenceProbability_le_extensionError`: if a graph with the extension property up to
  `d` satisfies (respectively, does not satisfy) a sentence of rank at most `d + 1`, then
  `G(n, p)` satisfies it with probability at least `1 - B_d(n, p)` (respectively, at most
  `B_d(n, p)`).
* `TauCeti.tendsto_sentenceProbability_one_iff` and `TauCeti.tendsto_sentenceProbability_zero_iff`:
  for `0 < p < 1`, `Pr(G(n, p) ⊨ φ)` tends to `1` exactly when the Rado graph satisfies `φ`, and
  to `0` exactly when it does not.
* `TauCeti.tendsto_sentenceProbability_zero_or_one`: the zero–one law.
* `TauCeti.setOf_tendsto_sentenceProbability_one_eq_completeTheory`: the almost-sure theory of
  `G(n, p)` is the complete theory of the Rado graph.
* `TauCeti.eventually_exists_simpleGraph_model` and
  `TauCeti.eventually_exists_simpleGraph_model_of_subset_randomGraph`: a finite set of sentences
  true in the Rado graph, in particular a finite set of random-graph axioms, has a model on
  `Fin n` for all sufficiently large `n`.

## References

* Y. V. Glebskii, D. I. Kogan, M. I. Liogon'kii, V. A. Talanov, *Range and degree of realizability
  of formulas in the restricted predicate calculus*, Kibernetika 2 (1969), 17–28.
* R. Fagin, *Probabilities on finite models*, J. Symbolic Logic 41 (1976), 50–58, Theorem 2 and
  Corollaries 3 and 5.
* P. J. Cameron, *The random graph*, in *The Mathematics of Paul Erdős II*, Springer, 1997,
  Theorem 6.
* J. Spencer, *The Strange Logic of Random Graphs*, Springer, 2001, Theorem 0.1.2 and Chapter 2.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory ProbabilityTheory unitInterval SimpleGraph
  Filter Topology

namespace TauCeti

variable {n d : ℕ} {p : I} {φ ψ : Language.graph.Sentence}

/-- The probability `Pr(G(n, p) ⊨ φ)` that the binomial random graph on `Fin n` with edge
probability `p` satisfies the graph sentence `φ`. -/
noncomputable def sentenceProbability (n : ℕ) (p : I) (φ : Language.graph.Sentence) : ℝ :=
  G(Fin n, p).real {G | @Sentence.Realize Language.graph (Fin n) G.structure φ}

theorem sentenceProbability_def (n : ℕ) (p : I) (φ : Language.graph.Sentence) :
    sentenceProbability n p φ =
      G(Fin n, p).real {G | @Sentence.Realize Language.graph (Fin n) G.structure φ} :=
  (rfl)

/-- The `ℝ≥0∞`-valued form of `TauCeti.sentenceProbability`. -/
theorem ofReal_sentenceProbability (n : ℕ) (p : I) (φ : Language.graph.Sentence) :
    ENNReal.ofReal (sentenceProbability n p φ) =
      G(Fin n, p) {G | @Sentence.Realize Language.graph (Fin n) G.structure φ} :=
  ofReal_measureReal

theorem sentenceProbability_nonneg : 0 ≤ sentenceProbability n p φ :=
  measureReal_nonneg

theorem sentenceProbability_le_one : sentenceProbability n p φ ≤ 1 :=
  measureReal_le_one

/-- The negation of a sentence holds with the complementary probability. -/
@[simp]
theorem sentenceProbability_not :
    sentenceProbability n p φ.not = 1 - sentenceProbability n p φ := by
  simp only [sentenceProbability_def, Sentence.realize_not, ← Set.compl_ofPred]
  exact probReal_compl_eq_one_sub (Set.toFinite _).measurableSet

@[simp]
theorem sentenceProbability_top : sentenceProbability n p ⊤ = 1 := by
  simp [sentenceProbability_def]

@[simp]
theorem sentenceProbability_bot : sentenceProbability n p ⊥ = 0 := by
  simp [sentenceProbability_def]

/-- Inclusion–exclusion for the satisfaction probabilities of a disjunction and a conjunction. -/
theorem sentenceProbability_sup_add_inf :
    sentenceProbability n p (φ ⊔ ψ) + sentenceProbability n p (φ ⊓ ψ) =
      sentenceProbability n p φ + sentenceProbability n p ψ := by
  simp only [sentenceProbability_def, Sentence.realize_sup, Sentence.realize_inf, Set.ofPred_or,
    Set.ofPred_and]
  exact measureReal_union_add_inter (Set.toFinite _).measurableSet

/-- **Rank bound, true sentences.** If a graph `H` with the extension property up to `d`
satisfies a sentence `φ` of quantifier rank at most `d + 1`, then `G(n, p)` satisfies `φ` with
probability at least `1 - B_d(n, p)`. -/
theorem one_sub_extensionError_le_sentenceProbability {W : Type*} {H : SimpleGraph W}
    (hH : H.HasExtensionPropertyUpTo d) (hφ : φ.foRank ≤ d + 1)
    (hHφ : @Sentence.Realize Language.graph W H.structure φ) :
    1 - extensionError d n p ≤ sentenceProbability n p φ := by
  have hfail := binomialRandom_real_setOf_not_hasExtensionPropertyUpTo_le (V := Fin n) p d
  rw [Fintype.card_fin, ← Set.compl_ofPred,
    probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at hfail
  -- Every graph with the extension property up to `d` agrees with `H` on `φ`.
  have hsub : {G : SimpleGraph (Fin n) | G.HasExtensionPropertyUpTo d} ⊆
      {G | @Sentence.Realize Language.graph (Fin n) G.structure φ} := fun G hG =>
    (realize_sentence_iff_of_hasExtensionPropertyUpTo hG hH φ hφ).mpr hHφ
  exact (sub_le_comm.mp hfail).trans (measureReal_mono hsub)

/-- **Rank bound, false sentences.** If a graph `H` with the extension property up to `d` does
not satisfy a sentence `φ` of quantifier rank at most `d + 1`, then `G(n, p)` satisfies `φ` with
probability at most `B_d(n, p)`. -/
theorem sentenceProbability_le_extensionError {W : Type*} {H : SimpleGraph W}
    (hH : H.HasExtensionPropertyUpTo d) (hφ : φ.foRank ≤ d + 1)
    (hHφ : ¬ @Sentence.Realize Language.graph W H.structure φ) :
    sentenceProbability n p φ ≤ extensionError d n p := by
  have h := one_sub_extensionError_le_sentenceProbability (n := n) (p := p) (φ := φ.not) hH
    (by rwa [BoundedFormula.foRank_not]) hHφ
  rw [sentenceProbability_not] at h
  linarith

/-- **Zero–one law, true sentences.** For `0 < p < 1`, a sentence satisfied by the Rado graph
holds in `G(n, p)` with probability tending to `1`. -/
theorem tendsto_sentenceProbability_one (hp₀ : 0 < p) (hp₁ : p < 1)
    (hφ : @Sentence.Realize Language.graph ℕ radoGraph.structure φ) :
    Tendsto (fun n => sentenceProbability n p φ) atTop (𝓝 1) := by
  have hR := hasExtensionProperty_radoGraph.hasExtensionPropertyUpTo φ.foRank
  have hlow := ((summable_extensionError (coe_pos.mpr hp₀) (coe_lt_one.mpr hp₁)
    φ.foRank).tendsto_atTop_zero.const_sub 1)
  rw [sub_zero] at hlow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun _ => one_sub_extensionError_le_sentenceProbability hR (by omega) hφ)
    (fun _ => sentenceProbability_le_one)

/-- **Zero–one law, false sentences.** For `0 < p < 1`, a sentence not satisfied by the Rado
graph holds in `G(n, p)` with probability tending to `0`. -/
theorem tendsto_sentenceProbability_zero (hp₀ : 0 < p) (hp₁ : p < 1)
    (hφ : ¬ @Sentence.Realize Language.graph ℕ radoGraph.structure φ) :
    Tendsto (fun n => sentenceProbability n p φ) atTop (𝓝 0) := by
  have hR := hasExtensionProperty_radoGraph.hasExtensionPropertyUpTo φ.foRank
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (summable_extensionError (coe_pos.mpr hp₀) (coe_lt_one.mpr hp₁) φ.foRank).tendsto_atTop_zero
    (fun _ => sentenceProbability_nonneg)
    (fun _ => sentenceProbability_le_extensionError hR (by omega) hφ)

/-- For `0 < p < 1`, the probability that `G(n, p)` satisfies `φ` tends to `1` exactly when the
Rado graph satisfies `φ`. -/
theorem tendsto_sentenceProbability_one_iff (hp₀ : 0 < p) (hp₁ : p < 1) :
    Tendsto (fun n => sentenceProbability n p φ) atTop (𝓝 1) ↔
      @Sentence.Realize Language.graph ℕ radoGraph.structure φ := by
  refine ⟨fun h => by_contra fun hφ => ?_, tendsto_sentenceProbability_one hp₀ hp₁⟩
  exact zero_ne_one (tendsto_nhds_unique (tendsto_sentenceProbability_zero hp₀ hp₁ hφ) h)

/-- For `0 < p < 1`, the probability that `G(n, p)` satisfies `φ` tends to `0` exactly when the
Rado graph does not satisfy `φ`. -/
theorem tendsto_sentenceProbability_zero_iff (hp₀ : 0 < p) (hp₁ : p < 1) :
    Tendsto (fun n => sentenceProbability n p φ) atTop (𝓝 0) ↔
      ¬ @Sentence.Realize Language.graph ℕ radoGraph.structure φ := by
  refine ⟨fun h hφ => ?_, tendsto_sentenceProbability_zero hp₀ hp₁⟩
  exact zero_ne_one (tendsto_nhds_unique h (tendsto_sentenceProbability_one hp₀ hp₁ hφ))

/-- **The first-order zero–one law for binomial random graphs.** For `0 < p < 1`, the probability
that `G(n, p)` satisfies a first-order graph sentence tends to `0` or to `1`. -/
theorem tendsto_sentenceProbability_zero_or_one (hp₀ : 0 < p) (hp₁ : p < 1)
    (φ : Language.graph.Sentence) :
    Tendsto (fun n => sentenceProbability n p φ) atTop (𝓝 0) ∨
      Tendsto (fun n => sentenceProbability n p φ) atTop (𝓝 1) := by
  by_cases hφ : @Sentence.Realize Language.graph ℕ radoGraph.structure φ
  · exact .inr (tendsto_sentenceProbability_one hp₀ hp₁ hφ)
  · exact .inl (tendsto_sentenceProbability_zero hp₀ hp₁ hφ)

/-- **The almost-sure theory of `G(n, p)`.** For `0 < p < 1`, the sentences that `G(n, p)`
satisfies with probability tending to `1` are exactly those of the complete theory of the Rado
graph. In particular this set does not depend on `p`. -/
theorem setOf_tendsto_sentenceProbability_one_eq_completeTheory (hp₀ : 0 < p) (hp₁ : p < 1) :
    {φ | Tendsto (fun n => sentenceProbability n p φ) atTop (𝓝 1)} =
      @completeTheory Language.graph ℕ radoGraph.structure := by
  ext φ
  exact tendsto_sentenceProbability_one_iff hp₀ hp₁

/-- **Finite models.** A finite set of sentences that all hold in the Rado graph has a model
`G : SimpleGraph (Fin n)` for every sufficiently large `n`. -/
theorem eventually_exists_simpleGraph_model {T : Language.graph.Theory} (hT : T.Finite)
    (hR : @Theory.Model Language.graph ℕ radoGraph.structure T) :
    ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n),
      @Theory.Model Language.graph (Fin n) G.structure T := by
  have := hT.to_subtype
  -- The conjunction of the sentences of `T` holds in the Rado graph, so with probability tending
  -- to `1` in `G(n, 1/2)`; once that probability is positive, some graph on `Fin n` satisfies it.
  let φ : Language.graph.Sentence := BoundedFormula.iInf fun ψ : T => ψ.val
  have hφ {V : Type} (S : Language.graph.Structure V) :
      @Sentence.Realize Language.graph V S φ ↔ @Theory.Model Language.graph V S T := by
    simp [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iInf, Theory.model_iff]
  have hlim := tendsto_sentenceProbability_one (p := ⟨1 / 2, by norm_num, by norm_num⟩)
    (by simp [← coe_pos]) (by simp [← coe_lt_one]; norm_num) ((hφ _).mpr hR)
  filter_upwards [hlim.eventually_const_lt zero_lt_one] with n hn
  obtain ⟨G, hG⟩ := nonempty_of_measureReal_ne_zero hn.ne'
  exact ⟨G, (hφ _).mp hG⟩

/-- **Finite models of the random-graph axioms.** Every finite set of axioms of the random-graph
theory has a model `G : SimpleGraph (Fin n)` for every sufficiently large `n`, although the whole
theory has only infinite models. -/
theorem eventually_exists_simpleGraph_model_of_subset_randomGraph {T : Language.graph.Theory}
    (hT : T.Finite) (hTR : T ⊆ Theory.randomGraph) :
    ∀ᶠ n in atTop, ∃ G : SimpleGraph (Fin n),
      @Theory.Model Language.graph (Fin n) G.structure T := by
  let _ := radoGraph.structure
  exact eventually_exists_simpleGraph_model hT
    (((randomGraph_model_iff radoGraph).mpr hasExtensionProperty_radoGraph).mono hTR)

end TauCeti

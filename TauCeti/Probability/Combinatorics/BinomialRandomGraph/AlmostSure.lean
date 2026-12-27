/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Graph.BoundedExtension
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Extension
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.HasLaw

/-!
# Joint almost-sure stabilization of binomial random graphs

Let `X n` be random graphs on `Fin n`, all defined on one probability space `(Ω, μ)`, where `X n`
has the law `G(n, p)` of the binomial random graph. Nothing is assumed about the joint law of the
`X n`: they may be independent, nested windows of one infinite graph, or coupled in any other way.
This file proves that almost surely, for every budget `d`, the graph `X n ω` has the bounded
extension property up to `d` for all sufficiently large `n`. Consequently, almost surely, for
every rank bound `d`, eventually every first-order sentence of quantifier rank at most `d + 1` has
the same truth value in `X n ω` as in the Rado graph.

The threshold beyond which `X n ω` agrees with the Rado graph depends on the sample `ω` and on the
rank bound `d`; there is no threshold that works for all sentences at once. Taking `d` to be the
rank of a given sentence shows that, almost surely, every sentence of the complete theory of the
Rado graph eventually holds in `X n ω` and every other sentence eventually fails.

The proof is the first Borel–Cantelli lemma, which needs no independence: the probabilities that
`G(n, p)` fails the bounded extension property up to `d` are bounded by `B_d(n, p)`
(`TauCeti.extensionError`), which is summable in `n`. This holds for fixed `0 < p < 1`
(`TauCeti.summable_extensionError`), and for parameters `p n` varying with `n` such that
`n ^ a min (p n) (1 - p n) → ∞` for every `a > 0` (`TauCeti.summable_extensionError_of_tendsto`);
the results are stated for any parameters whose failure bounds are summable. A graph with the
bounded extension property up to `d` agrees with the Rado graph on the sentences of rank at most
`d + 1` (`SimpleGraph.realize_sentence_iff_of_hasExtensionPropertyUpTo`).

The initial windows `G.restrictFin n` of the binomial random graph `G(ℕ, p)` on the natural numbers
are one such coupling, by `SimpleGraph.binomialRandom_map_restrictFin`.

## Main results

* `SimpleGraph.ae_eventually_hasExtensionPropertyUpTo_of_tsum_ne_top`: random graphs whose
  extension-failure probabilities have finite sums almost surely have, for every `d`, the bounded
  extension property up to `d` eventually.
* `SimpleGraph.ae_eventually_hasExtensionPropertyUpTo_of_summable` and
  `SimpleGraph.ae_eventually_hasExtensionPropertyUpTo`: the same for random graphs with the laws
  `G(n, p n)` with summable failure bounds, and with the laws `G(n, p)` for `0 < p < 1`.
* `SimpleGraph.tsum_measure_setOf_not_hasExtensionPropertyUpTo_ne_top`: for the laws
  `G(n, p n)` with summable failure bounds, the extension-failure probabilities have finite sums.
* `TauCeti.ae_eventually_realize_sentence_iff_radoGraph_of_tsum_ne_top`: random graphs whose
  extension-failure probabilities have finite sums almost surely satisfy, for every `d`,
  eventually the same sentences of rank at most `d + 1` as the Rado graph.
* `TauCeti.ae_eventually_realize_sentence_iff_radoGraph`: for the laws `G(n, p)`, `0 < p < 1`,
  almost surely, for every `d`, eventually every sentence of rank at most `d + 1` holds in `X n ω`
  exactly when it holds in the Rado graph.
* `TauCeti.ae_eventually_realize_sentence_iff_radoGraph_of_summable` and
  `TauCeti.ae_eventually_realize_sentence_iff_radoGraph_of_tendsto`: the same for the laws
  `G(n, p n)` with summable failure bounds, in particular when `n ^ a min (p n) (1 - p n) → ∞` for
  every `a > 0`.
* `TauCeti.ae_forall_eventually_realize_sentence_iff_radoGraph_of_tsum_ne_top` and
  `TauCeti.ae_forall_eventually_realize_sentence_iff_radoGraph`: when the extension-failure
  probabilities have finite sums, in particular for the laws `G(n, p)` with `0 < p < 1`, almost
  surely every sentence eventually holds in `X n ω` exactly when it holds in the Rado graph.
* `TauCeti.ae_eventually_realize_sentence_iff_radoGraph_restrictFin`: the same for the initial
  windows of `G(ℕ, p)`.

## References

* J. Spencer, *The Strange Logic of Random Graphs*, Springer, 2001, Chapter 2.
* R. Fagin, *Probabilities on finite models*, J. Symbolic Logic 41 (1976), 50–58.
-/

public section

open FirstOrder FirstOrder.Language MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal

namespace SimpleGraph

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Borel–Cantelli for bounded extension.** If, for every budget `d`, the probabilities that the
random graphs `X n` fail the bounded extension property up to `d` have a finite sum, then almost
surely, for every `d`, the graph `X n ω` has the bounded extension property up to `d` for all
sufficiently large `n`. No independence between the `X n` is assumed. -/
theorem ae_eventually_hasExtensionPropertyUpTo_of_tsum_ne_top {V : ℕ → Type*}
    {X : (n : ℕ) → Ω → SimpleGraph (V n)}
    (hX : ∀ d, ∑' n, μ {ω | ¬ (X n ω).HasExtensionPropertyUpTo d} ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ d, ∀ᶠ n in atTop, (X n ω).HasExtensionPropertyUpTo d := by
  refine ae_all_iff.2 fun d => (ae_eventually_notMem (hX d)).mono fun ω hω => ?_
  simpa using hω

/-- **Summable failure probabilities.** Let `X n` be random graphs with the laws `G(n, p n)`. If the
failure bounds `B_d(n, p n)` are summable in `n`, then the probabilities that `X n` fails the
bounded extension property up to `d` have a finite sum. -/
theorem tsum_measure_setOf_not_hasExtensionPropertyUpTo_ne_top {p : ℕ → I} {d : ℕ}
    {X : (n : ℕ) → Ω → SimpleGraph (Fin n)} (hX : ∀ n, HasLaw (X n) G(Fin n, p n) μ)
    (hp : Summable fun n => TauCeti.extensionError d n (p n)) :
    ∑' n, μ {ω | ¬ (X n ω).HasExtensionPropertyUpTo d} ≠ ∞ := by
  have hB : ∀ n, 0 ≤ TauCeti.extensionError d n (p n) := fun n =>
    TauCeti.extensionError_nonneg (nonneg (p n)) (le_one (p n)) d n
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_le_of_eq (tsum_le_tsum
    fun n => ?_) (ENNReal.ofReal_tsum_of_nonneg hB hp).symm)
  -- The failure event of `X n` has the probability of the failure event of `G(n, p n)`.
  rw [(hX n).measure_eq (p := fun G => ¬ G.HasExtensionPropertyUpTo d)
    (Set.toFinite _).measurableSet, ← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    ((binomialRandom_real_setOf_not_hasExtensionPropertyUpTo_le (p n) d).trans_eq
      (by rw [Fintype.card_fin]))

/-- **Joint eventual bounded extension, varying parameters.** Let `X n` be random graphs on one
probability space with the laws `G(n, p n)`. If the failure bounds `B_d(n, p n)` are summable in
`n` for every budget `d`, then almost surely, for every `d`, the graph `X n ω` has the bounded
extension property up to `d` for all sufficiently large `n`. -/
theorem ae_eventually_hasExtensionPropertyUpTo_of_summable {p : ℕ → I}
    {X : (n : ℕ) → Ω → SimpleGraph (Fin n)} (hX : ∀ n, HasLaw (X n) G(Fin n, p n) μ)
    (hp : ∀ d, Summable fun n => TauCeti.extensionError d n (p n)) :
    ∀ᵐ ω ∂μ, ∀ d, ∀ᶠ n in atTop, (X n ω).HasExtensionPropertyUpTo d :=
  ae_eventually_hasExtensionPropertyUpTo_of_tsum_ne_top fun d =>
    tsum_measure_setOf_not_hasExtensionPropertyUpTo_ne_top hX (hp d)

/-- **Joint eventual bounded extension.** Let `X n` be random graphs on one probability space with
the laws `G(n, p)`, where `0 < p < 1`. Almost surely, for every budget `d`, the graph `X n ω` has
the bounded extension property up to `d` for all sufficiently large `n`. No independence between
the `X n` is assumed. -/
theorem ae_eventually_hasExtensionPropertyUpTo {p : I} (hp₀ : 0 < p) (hp₁ : p < 1)
    {X : (n : ℕ) → Ω → SimpleGraph (Fin n)} (hX : ∀ n, HasLaw (X n) G(Fin n, p) μ) :
    ∀ᵐ ω ∂μ, ∀ d, ∀ᶠ n in atTop, (X n ω).HasExtensionPropertyUpTo d :=
  ae_eventually_hasExtensionPropertyUpTo_of_summable hX fun d =>
    TauCeti.summable_extensionError (coe_pos.2 hp₀) (coe_lt_one.2 hp₁) d

end SimpleGraph

namespace TauCeti

open SimpleGraph

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Joint stabilization under summable failure probabilities.** Let `X n` be random graphs on one
probability space. If, for every budget `d`, the probabilities that `X n` fails the bounded
extension property up to `d` have a finite sum, then almost surely, for every `d`, for all
sufficiently large `n`, every sentence of quantifier rank at most `d + 1` holds in `X n ω` exactly
when it holds in the Rado graph. -/
theorem ae_eventually_realize_sentence_iff_radoGraph_of_tsum_ne_top {V : ℕ → Type*}
    {X : (n : ℕ) → Ω → SimpleGraph (V n)}
    (hX : ∀ d, ∑' n, μ {ω | ¬ (X n ω).HasExtensionPropertyUpTo d} ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ d, ∀ᶠ n in atTop, ∀ φ : Language.graph.Sentence, φ.foRank ≤ d + 1 →
      (@Sentence.Realize Language.graph (V n) (X n ω).structure φ ↔
        @Sentence.Realize Language.graph ℕ radoGraph.structure φ) := by
  filter_upwards [ae_eventually_hasExtensionPropertyUpTo_of_tsum_ne_top hX] with ω hω d
  filter_upwards [hω d] with n hn φ hφ
  exact realize_sentence_iff_of_hasExtensionPropertyUpTo hn
    (hasExtensionProperty_radoGraph.hasExtensionPropertyUpTo d) φ hφ

/-- **Joint stabilization, varying parameters.** Let `X n` be random graphs on one probability
space with the laws `G(n, p n)`, whose failure bounds `B_d(n, p n)` are summable in `n` for every
budget `d`. Almost surely, for every `d`, for all sufficiently large `n`, every sentence of
quantifier rank at most `d + 1` holds in `X n ω` exactly when it holds in the Rado graph. -/
theorem ae_eventually_realize_sentence_iff_radoGraph_of_summable {p : ℕ → I}
    {X : (n : ℕ) → Ω → SimpleGraph (Fin n)} (hX : ∀ n, HasLaw (X n) G(Fin n, p n) μ)
    (hp : ∀ d, Summable fun n => extensionError d n (p n)) :
    ∀ᵐ ω ∂μ, ∀ d, ∀ᶠ n in atTop, ∀ φ : Language.graph.Sentence, φ.foRank ≤ d + 1 →
      (@Sentence.Realize Language.graph (Fin n) (X n ω).structure φ ↔
        @Sentence.Realize Language.graph ℕ radoGraph.structure φ) :=
  ae_eventually_realize_sentence_iff_radoGraph_of_tsum_ne_top fun d =>
    tsum_measure_setOf_not_hasExtensionPropertyUpTo_ne_top hX (hp d)

/-- **Joint stabilization, varying parameters.** Let `X n` be random graphs on one probability
space with the laws `G(n, p n)`, where `n ^ a min (p n) (1 - p n) → ∞` for every `a > 0`; the
parameters need not converge. Almost surely, for every `d`, for all sufficiently large `n`, every
sentence of quantifier rank at most `d + 1` holds in `X n ω` exactly when it holds in the Rado
graph. -/
theorem ae_eventually_realize_sentence_iff_radoGraph_of_tendsto {p : ℕ → I}
    (hp : ∀ a : ℝ, 0 < a →
      Tendsto (fun n : ℕ => (n : ℝ) ^ a * min (p n : ℝ) (1 - p n)) atTop atTop)
    {X : (n : ℕ) → Ω → SimpleGraph (Fin n)} (hX : ∀ n, HasLaw (X n) G(Fin n, p n) μ) :
    ∀ᵐ ω ∂μ, ∀ d, ∀ᶠ n in atTop, ∀ φ : Language.graph.Sentence, φ.foRank ≤ d + 1 →
      (@Sentence.Realize Language.graph (Fin n) (X n ω).structure φ ↔
        @Sentence.Realize Language.graph ℕ radoGraph.structure φ) :=
  ae_eventually_realize_sentence_iff_radoGraph_of_summable hX
    (summable_extensionError_of_tendsto hp)

/-- **Joint stabilization.** Let `X n` be random graphs on one probability space with the laws
`G(n, p)`, where `0 < p < 1`, with no assumption on their joint law. Almost surely, for every
rank bound `d`, for all sufficiently large `n`, every sentence of quantifier rank at most `d + 1`
holds in `X n ω` exactly when it holds in the Rado graph. The threshold depends on `ω` and `d`. -/
theorem ae_eventually_realize_sentence_iff_radoGraph {p : I} (hp₀ : 0 < p) (hp₁ : p < 1)
    {X : (n : ℕ) → Ω → SimpleGraph (Fin n)} (hX : ∀ n, HasLaw (X n) G(Fin n, p) μ) :
    ∀ᵐ ω ∂μ, ∀ d, ∀ᶠ n in atTop, ∀ φ : Language.graph.Sentence, φ.foRank ≤ d + 1 →
      (@Sentence.Realize Language.graph (Fin n) (X n ω).structure φ ↔
        @Sentence.Realize Language.graph ℕ radoGraph.structure φ) :=
  ae_eventually_realize_sentence_iff_radoGraph_of_summable hX fun d =>
    summable_extensionError (coe_pos.2 hp₀) (coe_lt_one.2 hp₁) d

/-- **The almost-sure limit theory under summable failure probabilities.** Let `X n` be random
graphs on one probability space. If, for every budget `d`, the probabilities that `X n` fails the
bounded extension property up to `d` have a finite sum, then almost surely, every first-order
sentence eventually holds in `X n ω` exactly when it holds in the Rado graph. -/
theorem ae_forall_eventually_realize_sentence_iff_radoGraph_of_tsum_ne_top {V : ℕ → Type*}
    {X : (n : ℕ) → Ω → SimpleGraph (V n)}
    (hX : ∀ d, ∑' n, μ {ω | ¬ (X n ω).HasExtensionPropertyUpTo d} ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ φ : Language.graph.Sentence, ∀ᶠ n in atTop,
      (@Sentence.Realize Language.graph (V n) (X n ω).structure φ ↔
        @Sentence.Realize Language.graph ℕ radoGraph.structure φ) := by
  filter_upwards [ae_eventually_realize_sentence_iff_radoGraph_of_tsum_ne_top hX] with ω hω φ
  exact (hω φ.foRank).mono fun n hn => hn φ le_self_add

/-- **The almost-sure limit theory.** Let `X n` be random graphs on one probability space with the
laws `G(n, p)`, where `0 < p < 1`, with no assumption on their joint law. Almost surely, every
first-order sentence eventually holds in `X n ω` exactly when it holds in the Rado graph: the
sentences that eventually hold along the sample path are those of the complete theory of the Rado
graph. -/
theorem ae_forall_eventually_realize_sentence_iff_radoGraph {p : I} (hp₀ : 0 < p) (hp₁ : p < 1)
    {X : (n : ℕ) → Ω → SimpleGraph (Fin n)} (hX : ∀ n, HasLaw (X n) G(Fin n, p) μ) :
    ∀ᵐ ω ∂μ, ∀ φ : Language.graph.Sentence, ∀ᶠ n in atTop,
      (@Sentence.Realize Language.graph (Fin n) (X n ω).structure φ ↔
        @Sentence.Realize Language.graph ℕ radoGraph.structure φ) :=
  ae_forall_eventually_realize_sentence_iff_radoGraph_of_tsum_ne_top fun d =>
    tsum_measure_setOf_not_hasExtensionPropertyUpTo_ne_top hX
      (summable_extensionError (coe_pos.2 hp₀) (coe_lt_one.2 hp₁) d)

/-- **Joint stabilization along initial windows.** For `0 < p < 1`, almost surely the binomial
random graph `G` on `ℕ` has the following property: for every rank bound `d`, for all sufficiently
large `n`, every sentence of quantifier rank at most `d + 1` holds in the window of `G` on the first
`n` labels exactly when it holds in the Rado graph. -/
theorem ae_eventually_realize_sentence_iff_radoGraph_restrictFin {p : I} (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    ∀ᵐ G ∂G(ℕ, p), ∀ d, ∀ᶠ n in atTop, ∀ φ : Language.graph.Sentence, φ.foRank ≤ d + 1 →
      (@Sentence.Realize Language.graph (Fin n) (G.restrictFin n).structure φ ↔
        @Sentence.Realize Language.graph ℕ radoGraph.structure φ) :=
  ae_eventually_realize_sentence_iff_radoGraph hp₀ hp₁ fun n =>
    ⟨(measurable_restrictFin n).aemeasurable, binomialRandom_map_restrictFin p n⟩

end TauCeti

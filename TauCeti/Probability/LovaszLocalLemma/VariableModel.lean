/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Independence.InfinitePi
public import TauCeti.Probability.LovaszLocalLemma.DependencyDigraph

/-!
# The dependency digraph of the variable model

In the *variable model* of the Lovász local lemma, `X : ∀ v, Ω → β v` is a family of mutually
independent random variables, indexed by a type `V` that need not be finite, and every event
`A i` is determined by the variables `X v` with `v` in a finite set `vbl i`, that is, `A i` is
measurable for the σ-algebra `TauCeti.Probability.blockSigma X (vbl i)` that these variables
generate. Two events are then
*adjacent* when they share a variable. The resulting variable-sharing digraph is a dependency
digraph for the events, so the general and symmetric Lovász local lemmas of
`TauCeti.Probability.LovaszLocalLemma.DependencyDigraph` apply to it. This is the setting of the
classical applications of the local lemma to two-colourings of hypergraphs, satisfiability of
formulas in conjunctive normal form, and lower bounds for Ramsey numbers, where the variables are
independent fair coins.

The digraph need not be the least dependency digraph: two events sharing a variable may still be
independent.

## Main definitions

* `TauCeti.Probability.dependencyNbhd vbl i`: the indices `j ≠ i` whose variable set `vbl j`
  meets `vbl i`.

## Main results

* `TauCeti.Probability.mem_dependencyNbhd_comm`: the variable-sharing digraph is symmetric.
* `TauCeti.Probability.card_dependencyNbhd_eq_card_filter`: for events indexed by a finset, the
  dependency neighbourhood counts the other members whose variable sets meet.
* `TauCeti.Probability.isDependencyDigraph_dependencyNbhd`: for mutually independent measurable
  random variables, `dependencyNbhd vbl` is a dependency digraph for events determined by the
  variables in `vbl`.
* `TauCeti.Probability.isDependencyDigraph_dependencyNbhd_pi`: the same for the coordinates of a
  finite product of probability measures, such as independent fair coins.
* `TauCeti.Probability.isDependencyDigraph_dependencyNbhd_infinitePi`: the same for the
  coordinates of a product of probability measures over an arbitrary index type.

## References

* Yufei Zhao, *Probabilistic Methods in Combinatorics*, MIT 18.226 lecture notes (2022),
  Setup 6.1.5.
* R. A. Moser and G. Tardos, *A constructive proof of the general Lovász local lemma*, J. ACM 57
  (2010), §1.
-/

public section

open MeasureTheory MeasurableSpace ProbabilityTheory Finset

namespace TauCeti.Probability

section dependencyNbhd

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V] {vbl : ι → Finset V} {i j : ι}

/-- The *dependency neighbourhood* of `i` in the variable model with variable sets `vbl`: the
indices `j ≠ i` whose variable set `vbl j` meets `vbl i`. -/
def dependencyNbhd (vbl : ι → Finset V) (i : ι) : Finset ι :=
  {j | j ≠ i ∧ ¬Disjoint (vbl i) (vbl j)}

/-- Membership in the dependency neighbourhood: `j ≠ i` and the variable sets of `i` and `j`
meet. -/
@[simp]
theorem mem_dependencyNbhd : j ∈ dependencyNbhd vbl i ↔ j ≠ i ∧ ¬Disjoint (vbl i) (vbl j) := by
  simp [dependencyNbhd]

/-- An index is not in its own dependency neighbourhood. -/
theorem notMem_dependencyNbhd_self : i ∉ dependencyNbhd vbl i := by
  simp

/-- The variable-sharing digraph is symmetric: `j` is a neighbour of `i` exactly when `i` is a
neighbour of `j`. -/
theorem mem_dependencyNbhd_comm : j ∈ dependencyNbhd vbl i ↔ i ∈ dependencyNbhd vbl j := by
  simp [ne_comm, disjoint_comm]

/-- An index `j ≠ i` outside the dependency neighbourhood of `i` has a variable set disjoint from
that of `i`. -/
theorem disjoint_of_notMem_dependencyNbhd (hji : j ≠ i) (hj : j ∉ dependencyNbhd vbl i) :
    Disjoint (vbl i) (vbl j) := by
  simpa [hji] using hj

/-- For events indexed by the elements of a finset `s`, with variable sets `f a`, the dependency
neighbourhood of `a` has as many elements as there are `b ∈ s`, `b ≠ a`, with `f b` meeting
`f a`. -/
theorem card_dependencyNbhd_eq_card_filter {α : Type*} [DecidableEq α] {s : Finset α}
    (f : α → Finset V) (a : s) :
    #(dependencyNbhd (fun b : s ↦ f b) a) =
      #{b ∈ s | b ≠ (a : α) ∧ ¬Disjoint (f a) (f b)} := by
  refine card_nbij Subtype.val (fun b hb ↦ ?_) Subtype.val_injective.injOn fun b hb ↦ ?_
  · rw [mem_coe, mem_dependencyNbhd] at hb
    exact mem_coe.2 <| mem_filter.2 ⟨b.property, Subtype.coe_injective.ne hb.1, hb.2⟩
  · obtain ⟨hbs, hba, hab⟩ := mem_filter.1 (mem_coe.1 hb)
    exact ⟨⟨b, hbs⟩, mem_coe.2 (mem_dependencyNbhd.2 ⟨fun h ↦ hba (congrArg Subtype.val h), hab⟩),
      rfl⟩

end dependencyNbhd

variable {Ω ι V : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] [DecidableEq V]
  {β : V → Type*} [∀ v, MeasurableSpace (β v)]

/-- **The dependency digraph of the variable model.** Let the random variables `X v` be
measurable and mutually independent, and let every event `A i` be measurable for the σ-algebra
generated by the variables `X v` with `v ∈ vbl i`. Then the digraph joining `i` to every other
index whose variables meet those of `i` is a dependency digraph for the events `A`. -/
theorem isDependencyDigraph_dependencyNbhd {μ : Measure Ω} {X : ∀ v, Ω → β v}
    (hX : ∀ v, Measurable (X v)) (hind : iIndepFun X μ) {vbl : ι → Finset V} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet[blockSigma X (vbl i)] (A i)) :
    IsDependencyDigraph μ A (dependencyNbhd vbl) := isDependencyDigraph_iff.2 fun i => by
  -- The variables of the events `A j` that `A i` must be independent of.
  let T : Set V := {v | ∃ j, j ≠ i ∧ j ∉ dependencyNbhd vbl i ∧ v ∈ vbl j}
  have hT : Disjoint (vbl i : Set V) T := Set.disjoint_left.2 fun v hvi ⟨j, hji, hj, hvj⟩ =>
    Finset.disjoint_left.1 (disjoint_of_notMem_dependencyNbhd hji hj) hvi hvj
  refine indep_of_indep_of_le (indep_blockSigma_of_disjoint hind hX hT)
    (generateFrom_le ?_) (generateFrom_le ?_)
  · rintro _ rfl
    exact hA i
  · rintro _ ⟨j, ⟨hji, hj⟩, rfl⟩
    exact blockSigma_mono (T := T) (fun v hv => ⟨j, hji, hj, hv⟩) _ (hA j)

/-- **The dependency digraph of a product space.** Under a finite product of probability
measures the coordinates are independent, so for events `A i` determined by the coordinates in
`vbl i`, the variable-sharing digraph `dependencyNbhd vbl` is a dependency digraph. -/
theorem isDependencyDigraph_dependencyNbhd_pi [Fintype V] {μ : ∀ v, Measure (β v)}
    [∀ v, IsProbabilityMeasure (μ v)] {vbl : ι → Finset V} {A : ι → Set (∀ v, β v)}
    (hA : ∀ i, MeasurableSet[blockSigma (fun v (ω : ∀ v, β v) => ω v) (vbl i)] (A i)) :
    IsDependencyDigraph (Measure.pi μ) A (dependencyNbhd vbl) :=
  isDependencyDigraph_dependencyNbhd measurable_pi_apply
    (iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id) hA

/-- **The dependency digraph of an infinite product space.** Under a product of probability
measures over an arbitrary index type the coordinates are independent, so for events `A i`
determined by the coordinates in `vbl i`, the variable-sharing digraph `dependencyNbhd vbl` is a
dependency digraph. -/
theorem isDependencyDigraph_dependencyNbhd_infinitePi {μ : ∀ v, Measure (β v)}
    [∀ v, IsProbabilityMeasure (μ v)] {vbl : ι → Finset V} {A : ι → Set (∀ v, β v)}
    (hA : ∀ i, MeasurableSet[blockSigma (fun v (ω : ∀ v, β v) => ω v) (vbl i)] (A i)) :
    IsDependencyDigraph (Measure.infinitePi μ) A (dependencyNbhd vbl) :=
  isDependencyDigraph_dependencyNbhd measurable_pi_apply (iIndepFun_eval_infinitePi μ) hA

end TauCeti.Probability

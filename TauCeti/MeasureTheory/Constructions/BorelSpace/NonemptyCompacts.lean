/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Sets.VietorisTopology

/-!
# The Borel structure of the nonempty compact sets, and sets of translates hitting a closed set

The nonempty compact subsets of a topological space carry Mathlib's Vietoris topology, which for
a metric space is the topology of the Hausdorff metric. Mathlib gives them no measurable
structure; this file names the Borel σ-algebra of that topology and proves that the pairs
`(g, K)` for which the translate `g • K` hits a closed set `F` form a closed, hence measurable,
set. Fubini's theorem then gives the measure of this set for a product measure. This is the
measure-theoretic input of the hitting numbers of germ-grain models: the grains hitting `F` are
counted by a random measure evaluated at that set.

## Main definitions

* `TauCeti.compactsMeasurableSpace X`: the Borel σ-algebra of `TopologicalSpace.NonemptyCompacts X`,
  an abbreviation meant to be used as a local instance.

## Main results

* `TauCeti.compactsMeasurableSpace_def`, `TauCeti.borelSpace_nonemptyCompacts`: the σ-algebra is
  the Borel σ-algebra.
* `TopologicalSpace.NonemptyCompacts.isClosed_setOf_smul_inter_nonempty` and its additive form
  `isClosed_setOf_vadd_inter_nonempty`: for a continuous action and a closed set `F`, the set of
  pairs `(g, K)` with `g • K` hitting `F` is closed.
* `TopologicalSpace.NonemptyCompacts.measurableSet_setOf_smul_inter_nonempty` and
  `measurableSet_setOf_vadd_inter_nonempty`: this set is measurable for the product σ-algebra
  when the space acted on is second countable.
* `MeasureTheory.Measure.prod_setOf_smul_inter_nonempty` and
  `MeasureTheory.Measure.prod_setOf_vadd_inter_nonempty`: in a group, the `μ ⊗ Q`-measure of
  the set is `∫⁻ K, μ (F / K) ∂Q`, additively `∫⁻ K, μ (F - K) ∂Q`.

The measure formula follows R. Schneider and W. Weil, *Stochastic and Integral Geometry*,
Springer, 2008, proof of Theorem 9.1.1, p. 380. The statements are adapted from B. Braams,
`lean-MSSS`, `MSSS/StochasticGeometry/RandomClosedSets.lean`
(<https://github.com/bjbraams/lean-MSSS>), where the grains are closed sets with the Fell
σ-algebra.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Pointwise

namespace TauCeti

/-- The Borel σ-algebra of the nonempty compact subsets of a topological space, for the Vietoris
topology; on a metric space this is the topology of the Hausdorff metric. It is an
abbreviation, to be used as a local instance. -/
abbrev compactsMeasurableSpace (X : Type*) [TopologicalSpace X] :
    MeasurableSpace (NonemptyCompacts X) :=
  borel (NonemptyCompacts X)

/-- The σ-algebra `TauCeti.compactsMeasurableSpace X` is the Borel σ-algebra of the nonempty
compact sets. -/
theorem compactsMeasurableSpace_def (X : Type*) [TopologicalSpace X] :
    compactsMeasurableSpace X = borel (NonemptyCompacts X) :=
  (rfl)

attribute [local instance] compactsMeasurableSpace

/-- With the σ-algebra `TauCeti.compactsMeasurableSpace`, the nonempty compact sets form a Borel
space. -/
theorem borelSpace_nonemptyCompacts (X : Type*) [TopologicalSpace X] :
    BorelSpace (NonemptyCompacts X) :=
  ⟨compactsMeasurableSpace_def X⟩

end TauCeti

attribute [local instance] TauCeti.compactsMeasurableSpace

namespace TopologicalSpace.NonemptyCompacts

variable {M α : Type*} [TopologicalSpace M] [TopologicalSpace α]

/-- For a continuous action of `M` on `α` and a closed set `F` of `α`, the pairs `(g, K)` of an
element of `M` and a nonempty compact set of `α` for which `g • K` hits `F` form a closed set. -/
@[to_additive /-- For a continuous additive action of `M` on `α` and a closed set `F` of `α`, the
pairs `(g, K)` of an element of `M` and a nonempty compact set of `α` for which the translate
`g +ᵥ K` hits `F` form a closed set. -/]
theorem isClosed_setOf_smul_inter_nonempty [SMul M α] [ContinuousSMul M α] {F : Set α}
    (hF : IsClosed F) :
    IsClosed {p : M × NonemptyCompacts α | ((p.1 • (p.2 : Set α)) ∩ F).Nonempty} := by
  have hc : Continuous fun p : M × NonemptyCompacts α ↦
      p.2.map (fun a ↦ p.1 • a) (continuous_const_smul p.1) :=
    Continuous.nonemptyCompacts_map' (f := Prod.snd) (g := fun p a ↦ p.1 • a) continuous_snd
      (by fun_prop)
  -- The set is the preimage of the compact sets hitting `F` under `(g, K) ↦ g • K`,
  -- since the carrier of `K.map (g • ·)` is by definition the image `g • K`.
  exact (isClosed_inter_nonempty_of_isClosed hF).preimage hc

/-- For a continuous action of `M` on a second countable space `α` and a closed set `F` of `α`,
the pairs `(g, K)` for which `g • K` hits `F` form a measurable set, for the Borel σ-algebra of
the nonempty compact sets. -/
@[to_additive /-- For a continuous additive action of `M` on a second countable space `α` and a
closed set `F` of `α`, the pairs `(g, K)` for which the translate `g +ᵥ K` hits `F` form a
measurable set, for the Borel σ-algebra of the nonempty compact sets. -/]
theorem measurableSet_setOf_smul_inter_nonempty [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopology α] [SMul M α] [ContinuousSMul M α] {F : Set α} (hF : IsClosed F) :
    MeasurableSet {p : M × NonemptyCompacts α | ((p.1 • (p.2 : Set α)) ∩ F).Nonempty} := by
  have : BorelSpace (NonemptyCompacts α) := TauCeti.borelSpace_nonemptyCompacts α
  exact (isClosed_setOf_smul_inter_nonempty hF).measurableSet

end TopologicalSpace.NonemptyCompacts

/-- In a second countable topological group `E` with s-finite measures `μ` on `E` and `Q` on its
nonempty compact sets, the pairs `(x, K)` for which `x • K` hits a closed set `F` have
`μ ⊗ Q`-measure `∫⁻ K, μ (F / K) ∂Q`: the translates of `K` hitting `F` are those by the
elements of `F / K`. -/
@[to_additive MeasureTheory.Measure.prod_setOf_vadd_inter_nonempty
/-- In a second countable additive topological group `E` with s-finite measures `μ`
on `E` and `Q` on its nonempty compact sets, the pairs `(x, K)` for which the translate `x +ᵥ K`
hits a closed set `F` have `μ ⊗ Q`-measure `∫⁻ K, μ (F - K) ∂Q`: the translates of `K` hitting
`F` are those by the elements of `F - K`. -/]
theorem MeasureTheory.Measure.prod_setOf_smul_inter_nonempty {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] [Group E]
    [ContinuousMul E] (μ : Measure E) [SFinite μ] (Q : Measure (NonemptyCompacts E)) [SFinite Q]
    {F : Set E} (hF : IsClosed F) :
    μ.prod Q {p : E × NonemptyCompacts E | ((p.1 • (p.2 : Set E)) ∩ F).Nonempty} =
      ∫⁻ K, μ (F / (K : Set E)) ∂Q := by
  rw [Measure.prod_apply_symm (NonemptyCompacts.measurableSet_setOf_smul_inter_nonempty hF)]
  refine lintegral_congr fun K ↦ congrArg μ ?_
  ext x
  simp only [mem_preimage, mem_ofPred_eq, Set.mem_div]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, hF⟩
    exact ⟨_, hF, k, hk, by simp⟩
  · rintro ⟨c, hc, k, hk, rfl⟩
    exact ⟨c, ⟨k, hk, by simp⟩, hc⟩

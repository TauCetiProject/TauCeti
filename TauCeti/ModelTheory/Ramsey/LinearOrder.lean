/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.WithTopology
public import TauCeti.GroupTheory.ExtremelyAmenable.Basic
public import TauCeti.ModelTheory.AutGroup
public import TauCeti.ModelTheory.Order
public import TauCeti.ModelTheory.Ramsey.Basic
import TauCeti.Combinatorics.Ramsey.OrderEmbedding
import TauCeti.ModelTheory.Ramsey.ExtremelyAmenable

/-!
# Finite linear orders form a Ramsey class, and Pestov's theorem

The finite linear orders, as structures in the language of orders, have the embedding Ramsey
property (`TauCeti.embeddingRamsey_finite_linear_order`). Embeddings in the language of orders
between linear orders are the order embeddings, so this is the finite Ramsey theorem for order
embeddings, `TauCeti.exists_forall_orderEmbedding_trans_eq`. The age of an infinite linear order
is the class of all finite linear orders, so it has the embedding Ramsey property too
(`TauCeti.embeddingRamsey_order_age`).

By the Kechris–Pestov–Todorčević correspondence
(`TauCeti.EmbeddingRamsey.extremelyAmenable_autGroup`), the automorphism group of an
ultrahomogeneous linear order, with the topology of pointwise convergence on its discrete
universe, is extremely amenable: each of its continuous actions on a nonempty compact Hausdorff
space has a fixed point
(`FirstOrder.Language.IsUltrahomogeneous.extremelyAmenable_autGroup_order`). Finite linear orders
are covered separately: they have no automorphism but the identity
(`FirstOrder.Language.Equiv.subsingleton_of_subsingleton_orderIso`).

A countable nonempty dense linear order without endpoints is a Fraïssé limit
(`FirstOrder.Language.isFraisseLimit_of_countable_nonempty_dlo`), hence ultrahomogeneous. For the
rational numbers this gives Pestov's theorem: `Aut(ℚ, <)` is extremely amenable
(`TauCeti.extremelyAmenable_autGroup_rat`). It is stated for the copy `WithDiscreteTopology ℚ` of
`ℚ`, since the topology of the automorphism group is the one given by the discrete topology on the
universe; with the order topology of `ℚ` the stabilizer of a point is not open.

## Main results

* `TauCeti.embeddingRamsey_finite_linear_order`: the finite linear orders form a Ramsey class.
* `TauCeti.embeddingRamsey_order_age`: the age of an infinite linear order has the embedding
  Ramsey property.
* `FirstOrder.Language.IsUltrahomogeneous.extremelyAmenable_autGroup_order`: the automorphism
  group of an ultrahomogeneous linear order is extremely amenable.
* `TauCeti.extremelyAmenable_autGroup_rat`: **Pestov's theorem**, the automorphism group of
  `(ℚ, <)` is extremely amenable.

## References

* V. G. Pestov, *On free actions, minimal flows, and a problem by Ellis*, Trans. Amer. Math. Soc.
  350 (1998), 4149–4165.
* A. S. Kechris, V. G. Pestov and S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), Theorem 6.5.
-/

public section

universe w x

open FirstOrder Language CategoryTheory

namespace TauCeti

/-- **Finite linear orders form a Ramsey class.** The finite linear orders, as structures in the
language of orders, have the embedding Ramsey property: for finite linear orders `A` and `B` and
`k` colours there is a finite linear order `C` such that every colouring of the embeddings of `A`
in `C` is constant on the embeddings of `A` through some embedding of `B` in `C`. -/
theorem embeddingRamsey_finite_linear_order :
    EmbeddingRamsey {M : Bundled.{w} Language.order.Structure |
      Finite M ∧ M ⊨ Language.order.linearOrderTheory} := by
  classical
  rw [embeddingRamsey_iff_forall]
  rintro A ⟨-, hA⟩ B ⟨hBfin, hB⟩ k
  let := Language.order.linearOrderOfModels A
  let := Language.order.linearOrderOfModels B
  obtain ⟨N, hN⟩ := exists_forall_orderEmbedding_trans_eq A B (Fin k)
  -- `C` is the linear order `Fin N`, lifted to the universe `w`
  let := Language.orderStructure (ULift.{w} (Fin N))
  let u : Fin N ↪o ULift.{w} (Fin N) := ULift.orderIso.symm.toOrderEmbedding
  refine ⟨.of (ULift.{w} (Fin N)), ⟨inferInstanceAs (Finite (ULift (Fin N))),
    inferInstanceAs (ULift.{w} (Fin N) ⊨ Language.order.linearOrderTheory)⟩, fun c => ?_⟩
  obtain ⟨j, hj⟩ := hN fun g => c (StrongHomClass.toEmbedding (g.trans u))
  -- an embedding `e` of `A` in `B` followed by `j` is the order embedding of `e` followed by `j`
  have hcomp (e : A ↪[Language.order] B) : (StrongHomClass.toEmbedding (j.trans u)).comp e =
      StrongHomClass.toEmbedding
        (((OrderEmbedding.ofStrictMono e (HomClass.strictMono e)).trans j).trans u) := by
    ext; simp
  exact ⟨StrongHomClass.toEmbedding (j.trans u), fun e₁ e₂ => by rw [hcomp, hcomp]; exact hj _ _⟩

/-- The age of an infinite linear order has the embedding Ramsey property. -/
theorem embeddingRamsey_order_age (M : Type w) [Language.order.Structure M]
    [M ⊨ Language.order.linearOrderTheory] [Infinite M] :
    EmbeddingRamsey (Language.order.age M) := by
  rw [order_age_eq_of_infinite]
  exact embeddingRamsey_finite_linear_order

end TauCeti

namespace FirstOrder.Language

variable {M : Type w} [Language.order.Structure M] [M ⊨ Language.order.linearOrderTheory]

/-- The automorphism group of an ultrahomogeneous linear order, with the discrete topology on its
universe, is extremely amenable. For `ℚ` this is Pestov's theorem,
`TauCeti.extremelyAmenable_autGroup_rat`. -/
theorem IsUltrahomogeneous.extremelyAmenable_autGroup_order [TopologicalSpace M]
    [DiscreteTopology M] (hM : Language.order.IsUltrahomogeneous M) :
    TauCeti.ExtremelyAmenable.{w, x} (Language.order.autGroup M) := by
  rcases finite_or_infinite M with _ | _
  · classical
    let := Language.order.linearOrderOfModels M
    -- a finite linear order is rigid
    have := (autGroupEquiv Language.order M).subsingleton
    exact .of_subsingleton
  · exact (TauCeti.embeddingRamsey_order_age M).extremelyAmenable_autGroup hM

end FirstOrder.Language

namespace TauCeti

/-- **Pestov's theorem.** The automorphism group of the rational numbers with their order, on a
copy of `ℚ` with the discrete topology, is extremely amenable. -/
theorem extremelyAmenable_autGroup_rat :
    letI := Language.orderStructure (WithDiscreteTopology ℚ)
    ExtremelyAmenable.{0, x} (Language.order.autGroup (WithDiscreteTopology ℚ)) := by
  let := Language.orderStructure (WithDiscreteTopology ℚ)
  let := Language.orderStructure ℚ
  -- the copy of `ℚ` is a countable dense linear order without endpoints; the order of
  -- `WithTopology ℚ ⊥` is defined as the order of `ℚ` through `WithTopology.ofTopology`
  let e : ℚ ≃o WithDiscreteTopology ℚ := ⟨(WithTopology.equiv ℚ ⊥).symm, Iff.rfl⟩
  have : WithDiscreteTopology ℚ ⊨ Language.order.dlo := StrongHomClass.theory_model e
  have : Countable (WithDiscreteTopology ℚ) := Countable.of_equiv _ e.toEquiv
  exact (isFraisseLimit_of_countable_nonempty_dlo
    (WithDiscreteTopology ℚ)).ultrahomogeneous.extremelyAmenable_autGroup_order

end TauCeti

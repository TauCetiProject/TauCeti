/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.CompleteLattice.PiLex
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Topology.Bases
import TauCeti.Topology.Compactification.OnePoint.OrderTopology
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.Order.Interval.Disjoint
import TauCeti.Topology.Order.Interval.LocallyCompact

/-!
# Examples: the complements of two-point sets in the circle and in other spaces

A separable compact preconnected space with more than one point, in which the complement of any two
distinct points is not preconnected, is homeomorphic to the circle
(`TauCeti.nonempty_homeomorph_circle_of_forall_not_isPreconnected_compl_pair`).

* The converse holds: a space homeomorphic to the circle has all these properties.
* In a one-point space the condition on pairs is vacuous, and the space is not a circle.
* The unit interval does not satisfy the condition: the complement of its two ends is connected.
* Separability cannot be dropped. Take the square `[0, 1] × [0, 1]` with the topology of the
  lexicographic order, and identify its least and its greatest element. The result is described here
  as the one-point compactification of the square without these two points. It is a compact
  connected Hausdorff space in which the complement of any two distinct points is not preconnected,
  but it is not separable, so it is not homeomorphic to the circle.
-/

open Set TopologicalSpace unitInterval
open scoped OnePoint

example {X : Type*} [TopologicalSpace X] (e : X ≃ₜ Circle) :
    SeparableSpace X ∧ CompactSpace X ∧ ConnectedSpace X ∧ Nontrivial X ∧
      ∀ x y : X, x ≠ y → ¬ IsPreconnected {x, y}ᶜ := by
  refine ⟨e.isEmbedding.separableSpace, e.symm.compactSpace, e.connectedSpace_iff.2 inferInstance,
    e.toEquiv.nontrivial, fun x y hxy ↦ ?_⟩
  rw [← e.isPreconnected_image, e.image_compl, image_pair]
  exact Circle.not_isPreconnected_compl_pair (e.injective.ne hxy)

example : (∀ x y : Unit, x ≠ y → ¬ IsPreconnected {x, y}ᶜ) ∧ IsEmpty (Unit ≃ₜ Circle) :=
  ⟨Subsingleton.pairwise, ⟨fun e ↦ not_subsingleton Circle e.symm.injective.subsingleton⟩⟩

example : IsPreconnected ({0, 1}ᶜ : Set I) := by
  rw [compl_eq_univ_sdiff, univ_eq_Icc, Icc_sdiff_both]
  exact isPreconnected_Ioo

-- The lexicographic square without its ends, as a space of functions from `Fin 2` to the unit
-- interval.
example : ∃ _ : TopologicalSpace (Πₗ _ : Fin 2, I), OrderTopology (Πₗ _ : Fin 2, I) ∧
    CompactSpace (OnePoint (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤)) ∧
    ConnectedSpace (OnePoint (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤)) ∧
    T2Space (OnePoint (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤)) ∧
    (∀ x y : OnePoint (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤), x ≠ y → ¬ IsPreconnected {x, y}ᶜ) ∧
    ¬ SeparableSpace (OnePoint (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤)) ∧
    IsEmpty (OnePoint (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤) ≃ₜ Circle) := by
  let _ : TopologicalSpace (Πₗ _ : Fin 2, I) := Preorder.topology _
  have : OrderTopology (Πₗ _ : Fin 2, I) := ⟨rfl⟩
  have hsep : ¬ SeparableSpace (OnePoint (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤)) := by
    intro _
    have := OnePoint.isOpenEmbedding_coe (X := Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤).separableSpace
    -- Adding the two ends gives the whole square, which would be separable.
    have h : Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤ ∪ {⊥, ⊤} = univ := by
      rw [Ioo_union_both bot_le, Icc_bot_top]
    have : SeparableSpace (Πₗ _ : Fin 2, I) := isSeparable_univ_iff.1 (h ▸ .of_subtype _)
    exact zero_lt_one.not_ge <| Cardinal.Real.Icc_countable_iff.1 <| countable_coe_iff.1
      (TauCeti.countable_of_separableSpace_piLex_fin_two (L := fun _ ↦ I)
        (nonempty_Ioo.2 zero_lt_one))
  have : PreconnectedSpace (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have : NoncompactSpace (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤) := by
    rw [← not_compactSpace_iff, ← isCompact_iff_compactSpace, isCompact_Ioo_iff]
    exact bot_lt_top.not_ge
  exact ⟨_, ‹_›, inferInstance, inferInstance, inferInstance,
    OnePoint.not_isPreconnected_compl_pair, hsep,
    ⟨fun e ↦ hsep e.isEmbedding.separableSpace⟩⟩

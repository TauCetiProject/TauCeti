/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Examples.Topology.Connected.UnitInterval
import TauCeti.Topology.Bases
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.Order.IntermediateValue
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

public section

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

/-- Let `L` be a dense linear order with neither a least nor a greatest element, and with the order
topology, in which closed bounded intervals are compact. In the one-point compactification of `L`,
the complement of any two distinct points is not preconnected. For `L = ℝ` the compactification is
a circle. -/
theorem OnePoint.not_isPreconnected_compl_pair {L : Type*} [LinearOrder L] [DenselyOrdered L]
    [NoMinOrder L] [NoMaxOrder L] [TopologicalSpace L] [OrderTopology L] [CompactIccSpace L]
    (x y : OnePoint L) (hxy : x ≠ y) : ¬ IsPreconnected {x, y}ᶜ := by
  have hinf (a : L) : ¬ IsPreconnected ({∞, (a : OnePoint L)}ᶜ : Set (OnePoint L)) := by
    have h : ({∞, (a : OnePoint L)}ᶜ : Set (OnePoint L)) = (↑) '' ({a}ᶜ : Set L) := by
      ext z
      induction z <;> simp
    rw [h, OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
    exact fun ha ↦ ha.isMin_or_isMax.elim (not_isMin a) (not_isMax a)
  have hlt {a b : L} (hab : a < b) :
      ¬ IsPreconnected ({(a : OnePoint L), (b : OnePoint L)}ᶜ : Set (OnePoint L)) := by
    refine (toFinite _).isClosed.isOpen_compl.not_isPreconnected_iff.2
      ⟨(↑) '' Ioo a b, ((↑) '' Icc a b)ᶜ, OnePoint.isOpen_image_coe.2 isOpen_Ioo,
        OnePoint.isOpen_compl_image_coe.2 ⟨isClosed_Icc, isCompact_Icc⟩,
        (nonempty_Ioo.2 hab).image _, ⟨∞, OnePoint.infty_notMem_image_coe⟩,
        disjoint_compl_right_iff_subset.2 (image_mono Ioo_subset_Icc_self), ?_⟩
    ext z
    induction z
    · simp
    · simp
      grind
  induction x with
  | infty =>
    induction y with
    | infty => exact absurd rfl hxy
    | coe b => exact hinf b
  | coe a =>
    induction y with
    | infty => exact pair_comm (∞ : OnePoint L) a ▸ hinf a
    | coe b =>
      obtain hab | hab := (OnePoint.coe_injective.ne_iff.1 hxy).lt_or_gt
      · exact hlt hab
      · exact pair_comm (b : OnePoint L) a ▸ hlt hab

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
      TauCeti.countable_of_separableSpace_piLex_fin_two
  have : PreconnectedSpace (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have : NoncompactSpace (Ioo (⊥ : Πₗ _ : Fin 2, I) ⊤) := by
    rw [← not_compactSpace_iff, ← isCompact_iff_compactSpace, isCompact_Ioo_iff]
    exact bot_lt_top.not_ge
  exact ⟨_, ‹_›, inferInstance, inferInstance, inferInstance,
    OnePoint.not_isPreconnected_compl_pair, hsep,
    ⟨fun e ↦ hsep e.isEmbedding.separableSpace⟩⟩

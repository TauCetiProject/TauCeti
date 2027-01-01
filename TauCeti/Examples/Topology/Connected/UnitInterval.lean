/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Order.OrderClosed
import TauCeti.Topology.Order.IntermediateValue

/-!
# Examples: the non-cut points of the unit interval and of the lexicographic square

A separable compact connected T₁ space without non-cut points other than two distinct points `a` and
`b` has a homeomorphism onto the unit interval that sends `a` to `0` and `b` to `1`
(`Ne.exists_homeomorph_unitInterval_of_forall_isPreconnected_compl_singleton`).

* The converse holds: a space with such a homeomorphism is separable, compact, connected and T₁, and
  its non-cut points are exactly `a` and `b`, which are distinct.
* Separability cannot be dropped from the theorem. The square `[0, 1] × [0, 1]` with the topology of
  the lexicographic order is a compact connected T₁ space with exactly two non-cut points, its least
  and its greatest element. It is not separable, because the uncountably many open intervals from
  `(x, 0)` to `(x, 1)` are nonempty and pairwise disjoint. So it is not homeomorphic to the
  unit interval.
-/

public section

open Set TopologicalSpace unitInterval

example {X : Type*} [TopologicalSpace X] {a b : X} (e : X ≃ₜ I) (ha : e a = 0) (hb : e b = 1) :
    SeparableSpace X ∧ CompactSpace X ∧ ConnectedSpace X ∧ T1Space X ∧ a ≠ b ∧
      ∀ x : X, IsPreconnected {x}ᶜ ↔ x = a ∨ x = b := by
  refine ⟨e.isEmbedding.separableSpace, e.symm.compactSpace,
    e.connectedSpace_iff.2 inferInstance, e.symm.t1Space,
    ne_of_apply_ne e (by simp [ha, hb]), fun x ↦ ?_⟩
  rw [← e.isPreconnected_image, image_compl_eq e.bijective, image_singleton,
    ← e.injective.eq_iff' ha, ← e.injective.eq_iff' hb]
  simp [bot_eq_zero, top_le_iff.1 (le_one' (t := (⊤ : I)))]

/-- Let `L` be a linear order. Consider on its square, here the space of functions from `Fin 2` to
`L`, the lexicographic order and a topology for which this order is closed, for instance the order
topology. If the square is separable, then `L` is countable. -/
theorem TauCeti.countable_of_separableSpace_piLex_fin_two {L : Type*} [LinearOrder L]
    [TopologicalSpace (Πₗ _ : Fin 2, L)] [OrderClosedTopology (Πₗ _ : Fin 2, L)]
    [SeparableSpace (Πₗ _ : Fin 2, L)] : Countable L := by
  by_cases h : ∀ ⦃a b c : L⦄, a < b → b < c → False
  · exact (Finite.of_forall_not_lt_lt h).to_countable
  -- Take `a < b < c` in `L`. The open intervals from `(x, a)` to `(x, c)` contain `(x, b)`, and the
  -- first coordinate is constant on each of them.
  push Not at h
  obtain ⟨a, b, c, hab, hbc, -⟩ := h
  let g (x y : L) : Πₗ _ : Fin 2, L := toLex (Function.update ![x, b] 1 y)
  have hg {x : L} {z : Πₗ _ : Fin 2, L} (hz : z ∈ Ioo (g x a) (g x c)) : z 0 = x :=
    le_antisymm (Pi.apply_le_of_toLex (i := 0) hz.2.le (by simp))
      (Pi.apply_le_of_toLex (i := 0) hz.1.le (by simp))
  exact Pairwise.countable_of_isOpen_disjoint
    (fun x y hxy ↦ disjoint_left.2 fun z hx hy ↦ hxy ((hg hx).symm.trans (hg hy)))
    (fun _ ↦ isOpen_Ioo) fun x ↦ ⟨toLex ![x, b], Pi.toLex_update_lt_self_iff.2 hab,
      Pi.lt_toLex_update_self_iff.2 hbc⟩

-- The lexicographic square, as the space of functions from `Fin 2` to the unit interval.
example : ∃ _ : TopologicalSpace (Πₗ _ : Fin 2, I), OrderTopology (Πₗ _ : Fin 2, I) ∧
    CompactSpace (Πₗ _ : Fin 2, I) ∧ ConnectedSpace (Πₗ _ : Fin 2, I) ∧
    T1Space (Πₗ _ : Fin 2, I) ∧ (⊥ : Πₗ _ : Fin 2, I) ≠ ⊤ ∧
    (∀ x : Πₗ _ : Fin 2, I, IsPreconnected {x}ᶜ ↔ x = ⊥ ∨ x = ⊤) ∧
    ¬ SeparableSpace (Πₗ _ : Fin 2, I) ∧ IsEmpty ((Πₗ _ : Fin 2, I) ≃ₜ I) := by
  let _ : TopologicalSpace (Πₗ _ : Fin 2, I) := Preorder.topology _
  have : OrderTopology (Πₗ _ : Fin 2, I) := ⟨rfl⟩
  have hsep : ¬ SeparableSpace (Πₗ _ : Fin 2, I) := fun _ ↦
    zero_lt_one.not_ge <| Cardinal.Real.Icc_countable_iff.1 <| countable_coe_iff.1
      TauCeti.countable_of_separableSpace_piLex_fin_two
  exact ⟨_, this, inferInstance, ⟨inferInstance⟩, inferInstance, bot_ne_top, fun x ↦ by simp, hsep,
    ⟨fun e ↦ hsep e.isEmbedding.separableSpace⟩⟩

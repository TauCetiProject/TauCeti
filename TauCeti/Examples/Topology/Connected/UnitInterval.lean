/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.CompleteLattice.PiLex
import TauCeti.Topology.Order.IntermediateValue
import TauCeti.Topology.Order.Interval.Disjoint

/-!
# Examples: the non-cut points of the unit interval and of the lexicographic square

A separable compact connected T₁ space without non-cut points other than two distinct points `a` and
`b` has a homeomorphism onto the unit interval that sends `a` to `0` and `b` to `1`
(`Ne.exists_homeomorph_unitInterval_of_forall_isPreconnected_compl_singleton`).

* The converse holds: a space with such a homeomorphism is separable, compact, connected and T₁, and
  its non-cut points are exactly `a` and `b`, which are distinct.
* Separability cannot be dropped from the theorem. The square `[0, 1] × [0, 1]` with the topology of
  the lexicographic order is a compact connected T₁ space with exactly two non-cut points, its least
  and its greatest element. It is not separable, because the uncountably many closed intervals from
  `(x, 0)` to `(x, 1)` are nondegenerate and pairwise disjoint. So it is not homeomorphic to the
  unit interval.
-/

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

-- The lexicographic square, as the space of functions from `Fin 2` to the unit interval.
example : ∃ _ : TopologicalSpace (Πₗ _ : Fin 2, I), OrderTopology (Πₗ _ : Fin 2, I) ∧
    CompactSpace (Πₗ _ : Fin 2, I) ∧ ConnectedSpace (Πₗ _ : Fin 2, I) ∧
    T1Space (Πₗ _ : Fin 2, I) ∧ (⊥ : Πₗ _ : Fin 2, I) ≠ ⊤ ∧
    (∀ x : Πₗ _ : Fin 2, I, IsPreconnected {x}ᶜ ↔ x = ⊥ ∨ x = ⊤) ∧
    ¬ SeparableSpace (Πₗ _ : Fin 2, I) ∧ IsEmpty ((Πₗ _ : Fin 2, I) ≃ₜ I) := by
  let _ : TopologicalSpace (Πₗ _ : Fin 2, I) := Preorder.topology _
  have : OrderTopology (Πₗ _ : Fin 2, I) := ⟨rfl⟩
  have hsep : ¬ SeparableSpace (Πₗ _ : Fin 2, I) := by
    intro _
    -- The first coordinate is constant on the interval from `(x, 0)` to `(x, 1)`.
    have hs {x : I} {z : Πₗ _ : Fin 2, I}
        (hz : z ∈ Icc (toLex ![x, 0]) (toLex (Function.update ![x, 0] 1 1))) : z 0 = x :=
      le_antisymm (Pi.apply_le_of_toLex (i := 0) hz.2 (by simp))
        (Pi.apply_le_of_toLex (i := 0) hz.1 (by simp))
    have hI : Countable I := Pairwise.countable_of_disjoint_Icc
      (fun x y hxy ↦ disjoint_left.2 fun z hx hy ↦ hxy ((hs hx).symm.trans (hs hy)))
      fun x ↦ Pi.lt_toLex_update_self_iff.2 (by simp)
    exact zero_lt_one.not_ge (Cardinal.Real.Icc_countable_iff.1 (countable_coe_iff.1 hI))
  exact ⟨_, this, inferInstance, ⟨inferInstance⟩, inferInstance, bot_ne_top, fun x ↦ by simp, hsep,
    ⟨fun e ↦ hsep e.isEmbedding.separableSpace⟩⟩

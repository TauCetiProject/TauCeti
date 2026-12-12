/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-!
# The hypotheses of Kakutani's fixed-point theorem are needed

Kakutani's fixed-point theorem (`TauCeti.kakutani_fixedPoint`) says: if `K` is a nonempty compact
convex subset of a real normed space `E` and `φ` assigns to each point of `K` a nonempty convex
subset of `K`, with closed graph `{p | p.1 ∈ K ∧ p.2 ∈ φ p.1}` over `K`, then `x ∈ φ x` for some
`x ∈ K`. This file shows that none of the four hypotheses on the convexity of the values, on the
graph, and on the convexity and compactness of `K` can be dropped, in any nontrivial real normed
space. Each theorem states that Kakutani's theorem with that one hypothesis removed fails. Fix
`v ≠ 0` in `E`.

* *Convex values.* On the segment `K = [0, v]`, the correspondence with `φ x = {v}` for
  `‖x‖ < ‖v‖ / 2`, `φ x = {0, v}` for `‖x‖ = ‖v‖ / 2` and `φ x = {0}` for `‖x‖ > ‖v‖ / 2` has a
  closed graph and no fixed point (`not_forall_exists_mem_self_of_isClosed_graph`).
* *Closed graph.* On `K = [0, v]`, the correspondence with `φ x = {v}` for `‖x‖ ≤ ‖v‖ / 2` and
  `φ x = {0}` for `‖x‖ > ‖v‖ / 2` has convex values and no fixed point
  (`not_forall_exists_mem_self_of_forall_convex`).
* *Convexity of `K`.* The antipodal correspondence `x ↦ {-x}` of the compact set `{v, -v}` has a
  closed graph and no fixed point (`not_forall_exists_mem_self_of_isCompact`).
* *Compactness of `K`.* The translation `x ↦ {x + v}` of the whole space has a closed graph and no
  fixed point (`not_forall_exists_mem_self_of_convex`).

For `E = ℝ` and `v = 1`, the first two are the correspondences on `[0, 1]` that jump from `{1}`
to `{0}` at `1 / 2`, and in the third the unit circle of `ℝ²` would serve as well as `{v, -v}`.
The two remaining hypotheses are needed for trivial reasons: a correspondence with empty values
has no fixed point, and neither has any correspondence on `K = ∅`. The space must be nontrivial:
in the zero space a nonempty `K` is `{0}` and a nonempty value in `K` is `{0}`, so the conclusion
of Kakutani's theorem holds without any hypothesis on convexity, compactness or the graph.

## References

* S. Kakutani, *A generalization of Brouwer's fixed point theorem*, Duke Math. J. 8 (1941),
  457–459.
-/

public section

open Set

namespace TauCeti.Examples.KakutaniFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- **Convex values are needed in Kakutani's theorem.** In a nontrivial real normed space, for
`v ≠ 0` the correspondence on the segment `K = [0, v]` with value `{v}` at points of norm below
`‖v‖ / 2`, `{0, v}` at points of norm `‖v‖ / 2` and `{0}` at points of norm above `‖v‖ / 2` has
nonempty values in `K` and a closed graph over `K`, but no fixed point. -/
theorem not_forall_exists_mem_self_of_isClosed_graph :
    ¬ ∀ (K : Set E) (φ : E → Set E), IsCompact K → Convex ℝ K → K.Nonempty →
      (∀ x ∈ K, (φ x).Nonempty) → (∀ x ∈ K, φ x ⊆ K) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1} → ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hK : IsCompact (segment ℝ 0 v) := isCompact_segment ℝ 0 v
  obtain ⟨x, -, hx⟩ := h (segment ℝ 0 v)
    (fun x ↦ {y | y = v ∧ ‖x‖ ≤ ‖v‖ / 2 ∨ y = 0 ∧ ‖v‖ / 2 ≤ ‖x‖})
    hK (convex_segment 0 v) ⟨0, left_mem_segment ℝ 0 v⟩
    (fun x _ ↦ (le_total ‖x‖ (‖v‖ / 2)).elim (fun hx ↦ ⟨v, .inl ⟨rfl, hx⟩⟩)
      fun hx ↦ ⟨0, .inr ⟨rfl, hx⟩⟩)
    (fun _ _ y hy ↦ by
      rcases hy with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [right_mem_segment ℝ 0 y, left_mem_segment ℝ 0 v])
    ((hK.isClosed.preimage continuous_fst).inter
      (((isClosed_eq continuous_snd continuous_const).inter
        (isClosed_le continuous_fst.norm continuous_const)).union
        ((isClosed_eq continuous_snd continuous_const).inter
          (isClosed_le continuous_const continuous_fst.norm))))
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rcases hx with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · linarith
  · rw [norm_zero] at hx
    linarith

/-- **A closed graph is needed in Kakutani's theorem.** In a nontrivial real normed space, for
`v ≠ 0` the correspondence on the segment `K = [0, v]` with value `{v}` at points of norm at most
`‖v‖ / 2` and `{0}` at the other points has nonempty convex values in `K`, but no fixed point. -/
theorem not_forall_exists_mem_self_of_forall_convex :
    ¬ ∀ (K : Set E) (φ : E → Set E), IsCompact K → Convex ℝ K → K.Nonempty →
      (∀ x ∈ K, (φ x).Nonempty) → (∀ x ∈ K, φ x ⊆ K) → (∀ x ∈ K, Convex ℝ (φ x)) →
      ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨x, -, hx⟩ := h (segment ℝ 0 v) (fun x ↦ {if ‖x‖ ≤ ‖v‖ / 2 then v else 0})
    (isCompact_segment ℝ 0 v) (convex_segment 0 v)
    ⟨0, left_mem_segment ℝ 0 v⟩ (fun _ _ ↦ singleton_nonempty _)
    (fun x _ ↦ singleton_subset_iff.2 <| by
      split_ifs
      exacts [right_mem_segment ℝ 0 v, left_mem_segment ℝ 0 v])
    (fun _ _ ↦ convex_singleton _)
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [mem_singleton_iff] at hx
  split_ifs at hx with hxv
  · rw [hx] at hxv
    linarith
  · rw [hx, norm_zero] at hxv
    linarith

/-- **Convexity of the domain is needed in Kakutani's theorem.** In a nontrivial real normed
space, for `v ≠ 0` the antipodal correspondence `x ↦ {-x}` maps the compact set `K = {v, -v}` to
itself, has nonempty convex values and a closed graph over `K`, but no fixed point. -/
theorem not_forall_exists_mem_self_of_isCompact :
    ¬ ∀ (K : Set E) (φ : E → Set E), IsCompact K → K.Nonempty →
      (∀ x ∈ K, (φ x).Nonempty) → (∀ x ∈ K, φ x ⊆ K) → (∀ x ∈ K, Convex ℝ (φ x)) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1} → ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hfin : ({v, -v} : Set E).Finite := toFinite _
  obtain ⟨x, hxK, hx⟩ := h {v, -v} (fun x ↦ {-x}) hfin.isCompact (insert_nonempty _ _)
    (fun _ _ ↦ singleton_nonempty _)
    (fun x hx ↦ by rcases hx with rfl | rfl <;> simp)
    (fun _ _ ↦ convex_singleton _)
    ((hfin.isClosed.preimage continuous_fst).inter (isClosed_eq continuous_snd continuous_fst.neg))
  have hx0 : x = 0 := by
    rw [mem_singleton_iff, eq_neg_iff_add_eq_zero, ← two_smul ℝ x] at hx
    exact (smul_eq_zero.1 hx).resolve_left two_ne_zero
  rcases hxK with rfl | rfl
  · exact hv hx0
  · exact hv (neg_eq_zero.1 hx0)

/-- **Compactness of the domain is needed in Kakutani's theorem.** In a nontrivial real normed
space, for `v ≠ 0` the translation `x ↦ {x + v}` of the whole space has nonempty convex values and
a closed graph, but no fixed point. -/
theorem not_forall_exists_mem_self_of_convex :
    ¬ ∀ (K : Set E) (φ : E → Set E), Convex ℝ K → K.Nonempty →
      (∀ x ∈ K, (φ x).Nonempty) → (∀ x ∈ K, φ x ⊆ K) → (∀ x ∈ K, Convex ℝ (φ x)) →
      IsClosed {p : E × E | p.1 ∈ K ∧ p.2 ∈ φ p.1} → ∃ x ∈ K, x ∈ φ x := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨x, -, hx⟩ := h univ (fun x ↦ {x + v}) convex_univ univ_nonempty
    (fun _ _ ↦ singleton_nonempty _) (fun _ _ ↦ subset_univ _) (fun _ _ ↦ convex_singleton _)
    ((isClosed_univ.preimage continuous_fst).inter
      (isClosed_eq continuous_snd (continuous_fst.add continuous_const)))
  exact hv (left_eq_add.1 (mem_singleton_iff.1 hx))

end TauCeti.Examples.KakutaniFixedPoint

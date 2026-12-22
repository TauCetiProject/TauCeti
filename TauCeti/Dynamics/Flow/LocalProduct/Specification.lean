/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LocalProduct
public import TauCeti.Dynamics.Specification.Basic
import TauCeti.Dynamics.Flow.LocalProduct.Shadowing
import TauCeti.Dynamics.Specification.ShortSegment

/-!
# Weak specification of transitive flows with hyperbolic local product structure

A flow on a nonempty compact space with hyperbolic local product structure which is topologically
transitive in forward time has weak specification
(`TauCeti.HasFlowHyperbolicLocalProductStructure.hasWeakSpecification`). Together with weak
specification implying forward transitivity, this gives an equivalence
(`TauCeti.HasFlowHyperbolicLocalProductStructure.hasWeakSpecification_iff`).

Given finitely many long orbit segments, forward transitivity and compactness provide connecting
orbit segments from the end of each one to the start of the next, of lengths between two bounds
that depend only on the scale
(`Flow.exists_forall_exists_dist_lt_of_isTopologicallyTransitive_restrictNonneg`). The given and the
connecting segments form a pseudo-orbit, which the shadowing lemma follows by a true orbit. The
errors of time at the junctions are absorbed into the gluing gaps. Short segments are reduced to
long ones by `Flow.HasWeakSpecificationAt.zero`.

## References

* R. Bowen, *Periodic points and measures for Axiom A diffeomorphisms*, Trans. Amer. Math. Soc.
  154 (1971), 377–397: the case of homeomorphisms.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803: weak specification.
-/

public section

open Set

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}

/-- For a flow on a compact space that is topologically transitive in forward time, any two points
are joined up to `α` by an orbit segment whose length lies between a given bound `R` and a bound
`M` that does not depend on the points. -/
theorem exists_forall_exists_dist_lt_of_isTopologicallyTransitive_restrictNonneg [CompactSpace X]
    (h : g.restrictNonneg.IsTopologicallyTransitive) {α : ℝ} (hα : 0 < α) (R : ℝ) :
    ∃ M : ℝ, ∀ a b : X, ∃ (c : X) (m : ℝ), R ≤ m ∧ m ≤ M ∧ dist a c < α ∧ dist (g m c) b < α := by
  obtain ⟨F, -, hF, hcover⟩ :=
    finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hα)
  have hjoin (p q : X) : ∃ (c : X) (m : ℝ), R ≤ m ∧ dist c p < α / 2 ∧ dist (g m c) q < α / 2 := by
    obtain ⟨m, hm, _, ⟨c, hc, rfl⟩, hq⟩ :=
      exists_ge_and_image_inter_nonempty_of_isTopologicallyTransitive_restrictNonneg h R
        (Metric.isOpen_ball (x := p)) (Metric.nonempty_ball.2 (half_pos hα))
        (Metric.isOpen_ball (x := q)) (Metric.nonempty_ball.2 (half_pos hα))
    exact ⟨c, m, hm, hc, hq⟩
  choose c m hm hc hq using hjoin
  obtain ⟨M, hM⟩ := ((hF.prod hF).image fun p ↦ m p.1 p.2).bddAbove
  refine ⟨M, fun a b ↦ ?_⟩
  obtain ⟨p, hp, hap⟩ := mem_iUnion₂.1 (hcover (mem_univ a))
  obtain ⟨q, hq', hbq⟩ := mem_iUnion₂.1 (hcover (mem_univ b))
  rw [Metric.mem_ball] at hap hbq
  refine ⟨c p q, m p q, hm p q, hM ⟨(p, q), ⟨hp, hq'⟩, rfl⟩, ?_, ?_⟩
  · linarith [dist_triangle_right a (c p q) p, hc p q]
  · linarith [dist_triangle_right (g (m p q) (c p q)) b q, hq p q]

end Flow

namespace TauCeti.HasFlowHyperbolicLocalProductStructure

open Flow

variable {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}

/-- **Weak specification.** A flow on a nonempty compact space with hyperbolic local product
structure which is topologically transitive in forward time has weak specification. -/
theorem hasWeakSpecification [CompactSpace X] [Nonempty X]
    (h : HasFlowHyperbolicLocalProductStructure g)
    (htr : g.restrictNonneg.IsTopologicallyTransitive) : g.HasWeakSpecification := by
  refine hasWeakSpecification_iff_forall_hasWeakSpecificationAt_zero.2 fun ε hε ↦ ?_
  obtain ⟨α, hα, R, hR, hshadow⟩ := h.exists_forall_dist_apply_le
    (show 0 < min (ε / 2) (1 / 2) by positivity)
  obtain ⟨M, hM⟩ :=
    exists_forall_exists_dist_lt_of_isTopologicallyTransitive_restrictNonneg htr hα (max R 1)
  have hM₀ : 1 ≤ M := by
    obtain ⟨a⟩ := ‹Nonempty X›
    obtain ⟨c, m, hm, hmM, -⟩ := hM a a
    exact (le_max_right _ _).trans (hm.trans hmM)
  refine ⟨M + 1 + R, by linarith, HasWeakSpecificationAt.zero ?_ hR.le⟩
  refine hasWeakSpecificationAt_def.2 fun k x length hlength ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Classical.arbitrary X, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  -- continue the list of segments to a sequence, and connect each segment to the next
  let f (i : ℕ) : Fin k := if hi : i < k then ⟨i, hi⟩ else ⟨0, hk⟩
  have hf (i : Fin k) : f i = i := by simp [f]
  choose c m hm hmM hc hcm using fun i : ℕ ↦ hM (g (length (f i)) (x (f i))) (x (f (i + 1)))
  -- the pseudo-orbit alternates the given segments and the connecting ones
  let P (j : ℕ) : X := if j % 2 = 0 then x (f (j / 2)) else c (j / 2)
  let T (j : ℕ) : ℝ := if j % 2 = 0 then length (f (j / 2)) else m (j / 2)
  have hP₀ (i : ℕ) : P (2 * i) = x (f i) := by simp [P]
  have hP₁ (i : ℕ) : P (2 * i + 1) = c i := by simp [P, Nat.mul_add_div]
  have hT₀ (i : ℕ) : T (2 * i) = length (f i) := by simp [T]
  have hT₁ (i : ℕ) : T (2 * i + 1) = m i := by simp [T, Nat.mul_add_div]
  obtain ⟨y, s, hs₀, hstep, hclose⟩ := hshadow P T (2 * k)
    (fun j _ ↦ by
      obtain ⟨i, rfl | rfl⟩ := j.even_or_odd'
      · rw [hT₀]
        exact hlength _
      · rw [hT₁]
        exact (le_max_left _ _).trans (hm i))
    (fun j _ ↦ by
      obtain ⟨i, rfl | rfl⟩ := j.even_or_odd'
      · rw [hT₀, hP₀, hP₁]
        exact hc i
      · rw [hT₁, hP₁, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hP₀]
        exact hcm i)
  refine ⟨y, fun i ↦ s (2 * i), fun i hi ↦ by simp [hi, hs₀], fun i j hij ↦ ?_, fun i t ht ↦ ?_⟩
  · have h₁ := abs_le.1 ((hstep (2 * i) (by omega)).trans (min_le_right _ _))
    have h₂ := abs_le.1 ((hstep (2 * i + 1) (by omega)).trans (min_le_right _ _))
    rw [hT₀, hf] at h₁
    rw [hT₁, show 2 * (i : ℕ) + 1 + 1 = 2 * (j : ℕ) by omega] at h₂
    have h₃ := (le_max_right R 1).trans (hm i)
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2, hmM i]⟩
  · have h₁ := hclose (2 * i) (by omega) t (by rwa [hT₀, hf])
    rw [hP₀, hf] at h₁
    exact h₁.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- For a flow on a compact space with hyperbolic local product structure, weak specification is
topological transitivity in forward time together with the space being nonempty. -/
theorem hasWeakSpecification_iff [CompactSpace X]
    (h : HasFlowHyperbolicLocalProductStructure g) :
    g.HasWeakSpecification ↔ Nonempty X ∧ g.restrictNonneg.IsTopologicallyTransitive :=
  ⟨fun hw ↦ ⟨hw.nonempty, hw.isTopologicallyTransitive_restrictNonneg⟩,
    fun ⟨_, htr⟩ ↦ h.hasWeakSpecification htr⟩

end TauCeti.HasFlowHyperbolicLocalProductStructure

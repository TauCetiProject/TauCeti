/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Bounded representatives modulo converging lattices

A real basis `b` of a normed space `E` generates a lattice, and every vector of `E` has
a representative of norm at most `∑ i, ‖b i‖` modulo it. If families `p a` converge to `b`, then one
bound serves for all the subgroups that they generate, eventually along the filter
(`ZSpan.exists_eventually_forall_exists_mem_closure_norm_add_le`). So functions that are periodic
under converging lattices are controlled, uniformly, by their values on one ball.
-/

public section

open Filter Module Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- **Bounded representatives modulo converging lattices.** If the families `p a` converge to a real
basis `b`, then eventually every vector is moved into a fixed ball by an integral combination of the
`p a i`. -/
theorem ZSpan.exists_eventually_forall_exists_mem_closure_norm_add_le {α : Type*} [Finite ι]
    {b : Basis ι ℝ E} {l : Filter α} {p : α → ι → E} (hp : Tendsto p l (𝓝 b)) :
    ∃ R : ℝ, ∀ᶠ a in l, ∀ x : E, ∃ c ∈ AddSubgroup.closure (range (p a)), ‖x + c‖ ≤ R := by
  have := Fintype.ofFinite ι
  have := b.finiteDimensional_of_finite
  have hli : ∀ᶠ a in l, LinearIndependent ℝ (p a) :=
    hp.eventually (isOpen_setOfPred_linearIndependent.mem_nhds b.linearIndependent)
  have hnorm : Tendsto (fun a ↦ ∑ i, ‖p a i‖) l (𝓝 (∑ i, ‖b i‖)) :=
    tendsto_finsetSum _ fun i _ ↦ ((tendsto_pi_nhds.1 hp) i).norm
  refine ⟨∑ i, ‖b i‖ + 1, ?_⟩
  filter_upwards [hli, hnorm.eventually_le_const (lt_add_one _)] with a ha hR x
  let b' := Basis.mk ha (ha.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm).ge
  have hb' : ⇑b' = p a := Basis.coe_mk _ _
  refine ⟨-(ZSpan.floor b' x : E), neg_mem ?_, ?_⟩
  · rw [← hb', ← Submodule.span_int_eq_addSubgroupClosure]
    exact (ZSpan.floor b' x).property
  · rw [← sub_eq_add_neg, ← ZSpan.fract_apply]
    refine (ZSpan.norm_fract_le b' x).trans ?_
    simpa [hb'] using hR

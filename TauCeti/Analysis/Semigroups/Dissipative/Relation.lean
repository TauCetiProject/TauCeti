/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.Dissipative.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dissipative linear relations

A multivalued linear operator is a submodule of `X × X`. Dissipativity is the estimate
`λ * ‖x‖ ≤ ‖λ • x - y‖` for its pairs `(x, y)` and every `λ > 0`. It passes to the closure
of the relation. A dissipative relation with dense domain is single-valued; applying this
to a graph closure gives the closability criterion for densely defined dissipative operators.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*,
  Chapter 1, Lemma 2.11 and Section 4.
-/

public section

namespace TauCeti.Semigroups

open Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A linear relation is dissipative if each positive scalar shift is bounded below by that
scalar on the first coordinate. The relation need not be single-valued. -/
def IsDissipativeRel (A : Submodule ℝ (X × X)) : Prop :=
  ∀ p ∈ A, ∀ lambda : ℝ, 0 < lambda → lambda * ‖p.1‖ ≤ ‖lambda • p.1 - p.2‖

/-- The defining norm estimate for a dissipative linear relation. -/
theorem isDissipativeRel_iff {A : Submodule ℝ (X × X)} :
    IsDissipativeRel A ↔
      ∀ p ∈ A, ∀ lambda : ℝ, 0 < lambda → lambda * ‖p.1‖ ≤ ‖lambda • p.1 - p.2‖ :=
  Iff.rfl

/-- Dissipativity of a partial linear map is precisely dissipativity of its graph. -/
@[simp]
theorem isDissipativeRel_graph_iff {A : X →ₗ.[ℝ] X} :
    IsDissipativeRel A.graph ↔ IsDissipative A := by
  constructor
  · intro h lambda hlambda x
    exact h _ (A.mem_graph x) lambda hlambda
  · intro h p hp lambda hlambda
    obtain ⟨x, hx, hAx⟩ := (A.mem_graph_iff).mp hp
    rw [← hx, ← hAx]
    exact h lambda hlambda x

namespace IsDissipativeRel

variable {A : Submodule ℝ (X × X)}

/-- A subrelation of a dissipative linear relation is dissipative. -/
theorem of_le {B : Submodule ℝ (X × X)} (hB : IsDissipativeRel B) (hAB : A ≤ B) :
    IsDissipativeRel A :=
  fun p hp lambda hlambda => hB p (hAB hp) lambda hlambda

/-- A positive scalar shift of a dissipative relation determines the entire pair uniquely,
even when the relation is multivalued. -/
theorem eq_of_smul_sub_eq (hA : IsDissipativeRel A) {p q : X × X}
    (hp : p ∈ A) (hq : q ∈ A) {lambda : ℝ} (hlambda : 0 < lambda)
    (hpq : lambda • p.1 - p.2 = lambda • q.1 - q.2) : p = q := by
  have hzero : lambda • (p - q).1 - (p - q).2 = 0 := by
    simp only [Prod.fst_sub, Prod.snd_sub, smul_sub]
    rw [sub_sub_sub_comm, hpq, sub_self]
  have hbound := hA (p - q) (A.sub_mem hp hq) lambda hlambda
  rw [hzero, norm_zero] at hbound
  simp only [Prod.fst_sub] at hbound
  have hfst : p.1 = q.1 := by
    have : ‖p.1 - q.1‖ = 0 := by
      nlinarith [norm_nonneg (p.1 - q.1)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  exact Prod.ext hfst (by simpa only [hfst, sub_right_inj] using hpq)

/-- A dissipative relation with a surjective positive scalar shift has no proper
dissipative linear extension. Completeness and single-valuedness are not required. -/
theorem eq_of_le_of_surjective {B : Submodule ℝ (X × X)}
    (hB : IsDissipativeRel B) (hAB : A ≤ B) {lambda : ℝ} (hlambda : 0 < lambda)
    (hrange : Function.Surjective fun p : A => lambda • p.val.1 - p.val.2) : B = A := by
  apply le_antisymm ?_ hAB
  intro p hp
  obtain ⟨q, hq⟩ := hrange (lambda • p.1 - p.2)
  have heq := hB.eq_of_smul_sub_eq (hAB q.property) hp hlambda hq
  exact heq ▸ q.property

/-- The closure of a dissipative linear relation is dissipative. -/
theorem topologicalClosure (hA : IsDissipativeRel A) :
    IsDissipativeRel A.topologicalClosure := by
  intro p hp lambda hlambda
  have hclosed : IsClosed {q : X × X | lambda * ‖q.1‖ ≤ ‖lambda • q.1 - q.2‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact (closure_minimal (fun q hq => hA q hq lambda hlambda) hclosed) hp

/-- If `(0, y)` belongs to a dissipative relation, every first coordinate `x` satisfies
`‖x‖ ≤ ‖x - y‖`. -/
theorem norm_le_norm_sub_of_mk_zero_mem (hA : IsDissipativeRel A) {y : X}
    (hy : (0, y) ∈ A) {x z : X} (hxz : (x, z) ∈ A) : ‖x‖ ≤ ‖x - y‖ := by
  have hbound (n : ℕ) : ‖x‖ ≤ ‖x - ((1 / ((n : ℝ) + 1)) • z + y)‖ := by
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hmem := A.add_mem (A.smul_mem (1 / ((n : ℝ) + 1)) hxz) hy
    have h := hA _ hmem ((n : ℝ) + 1) hn
    simpa [Prod.smul_mk, norm_smul, abs_of_pos hn,
      smul_smul, mul_assoc, hn.ne'] using h
  have hlim : Tendsto (fun n : ℕ => ‖x - ((1 / ((n : ℝ) + 1)) • z + y)‖)
      atTop (𝓝 ‖x - y‖) := by
    simpa using ((tendsto_const_nhds (x := x)).sub
      (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const z).add_const y)).norm
  exact ge_of_tendsto hlim (Eventually.of_forall hbound)

/-- A vertical pair in a dissipative linear relation vanishes if its second coordinate lies
in the closure of the domain. In particular, a relation with dense domain has trivial vertical
fibre at zero and hence is the graph of a partial linear map. No completeness is required. -/
theorem snd_eq_zero_of_fst_eq_zero (hA : IsDissipativeRel A)
    {p : X × X} (hp2 : p.2 ∈ closure (A.map (LinearMap.fst ℝ X X) : Set X))
    (hp : p ∈ A) (hp0 : p.1 = 0) : p.2 = 0 := by
  have hy : ((0 : X), p.2) ∈ A := by
    simpa only [← hp0, Prod.mk.eta] using hp
  have hclosed : IsClosed {x : X | ‖x‖ ≤ ‖x - p.2‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hbound : ‖p.2‖ ≤ ‖p.2 - p.2‖ := by
    apply closure_minimal (t := {x : X | ‖x‖ ≤ ‖x - p.2‖}) ?_ hclosed hp2
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    exact hA.norm_le_norm_sub_of_mk_zero_mem hy huv
  simpa using hbound

end IsDissipativeRel

/-- A linear relation is dissipative exactly when its closure is dissipative. -/
@[simp]
theorem isDissipativeRel_topologicalClosure_iff {A : Submodule ℝ (X × X)} :
    IsDissipativeRel A.topologicalClosure ↔ IsDissipativeRel A :=
  ⟨fun hA => hA.of_le A.le_topologicalClosure, IsDissipativeRel.topologicalClosure⟩

end TauCeti.Semigroups

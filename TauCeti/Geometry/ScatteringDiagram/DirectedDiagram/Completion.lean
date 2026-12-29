/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Assembly
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Stage

/-!
# Existence of outgoing completions

Every directed diagram whose walls are full affine hyperplanes has an outgoing completion: a
consistent extension by outgoing walls. Full hyperplanes are automatically incoming, and only
finitely many input walls are active at each order, so this is the existence half of the
consistent completion of an input of full affine hyperplanes;
`DirectedDiagram.outgoingCompletion_unique` is the uniqueness half.

The completion is built order by order. Stage `k` consists of the input together with finite
correction batches `0, …, k - 1`, batch `b` having outgoing walls with pure birth logarithms of
order `b + 1`, and it is consistent at order `k`: it is a correction stage of index `k + 1`
(`DirectedDiagram.IsCorrectionStage`). The central step
`DirectedDiagram.IsCorrectionStage.exists_succ` supplies batch `k`, making stage `k + 1` consistent
at order `k + 1`. Since batch `b` is invisible below order `b + 1`, the union of all batches
(`DirectedDiagram.ofStages`) is order-finite, and its consistency at order `k` is that of stage `k`
(`DirectedDiagram.outgoingCompletion_of_pureBirthStages`).

## Main results

* `DirectedDiagram.exists_outgoingCompletion`: a directed diagram of full affine hyperplanes has
  an outgoing completion with countably many added walls, all having pure birth logarithms.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Theorem 2.6.
* M. Gross, P. Hacking, S. Keel, M. Kontsevich, *Canonical bases for cluster algebras*,
  [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), Theorem 1.21 and Construction C.1.
* M. Kontsevich, Y. Soibelman, *Wall-crossing structures in Donaldson–Thomas invariants,
  integrable systems and Mirror Symmetry*,
  [arXiv:1303.3253v4](https://arxiv.org/abs/1303.3253v4), Proposition 3.3.2.
-/

public section

open Set TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

noncomputable section

variable {Γ Λ R V L ι : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  [Module.Free ℤ Γ] {D : DirectedDiagram (d := d) h H ι}
  (hfull : ∀ j, ∃ b, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})

variable (D) in
/-- A correction stage of index `k + 1`, with an explicit index type for its added walls. -/
private abbrev Stage (k : ℕ) :=
  Σ κ : Type, {F : DirectedDiagram (d := d) h H (ι ⊕ κ) // D.IsCorrectionStage (k + 1) F}

/-- Stage `k` of the completion. It is consistent at order `k`, and stage `k + 1` adjoins the walls
supplied by the central step. -/
private def stage : ∀ k, D.Stage k
  | 0 => ⟨Empty, D.sum (ofFinite Empty.elim), D.isCorrectionStage_one _⟩
  | k + 1 =>
    ⟨(stage k).1 ⊕ Fin ((stage k).2.property.exists_succ hfull).choose,
      ((stage k).2.property.exists_succ hfull).choose_spec.choose,
      ((stage k).2.property.exists_succ hfull).choose_spec.choose_spec.1⟩

/-- The number of walls of batch `b`. -/
private abbrev batchSize (b : ℕ) : ℕ := ((stage hfull b).2.property.exists_succ hfull).choose

/-- The walls of batch `b`: those which stage `b + 1` adds to stage `b`. -/
private def batch (b : ℕ) : DirectedDiagram (d := d) h H (Fin (batchSize hfull b)) :=
  ofFinite fun j => (stage hfull (b + 1)).2.val.wall (.inr (Sum.inr j))

/-- The walls of batch `b`, read off from stage `b + 1`. -/
private theorem batch_wall (b : ℕ) (j : Fin (batchSize hfull b)) :
    (batch hfull b).wall j = (stage hfull (b + 1)).2.val.wall (.inr (Sum.inr j)) :=
  ofFinite_wall _ j

/-- Every wall of every batch is outgoing. -/
private theorem batch_outgoing (b : ℕ) (j) : ((batch hfull b).wall j).Outgoing :=
  (batch_wall hfull b j).symm ▸ (stage hfull (b + 1)).2.property.outgoing (Sum.inr j)

/-- The walls of batch `b` have pure birth logarithms of order `b + 1`. -/
private theorem batch_hasPureBirthLog (b : ℕ) (j) :
    ((batch hfull b).wall j).HasPureBirthLog (b + 1) :=
  (batch_wall hfull b j).symm ▸
    ((stage hfull b).2.property.exists_succ hfull).choose_spec.choose_spec.2.2 j

/-- The position of each correction of stage `k` among all batches. -/
private def stageIndex : ∀ k, (stage hfull k).1 → Σ b, Fin (batchSize hfull b)
  | 0 => Empty.elim
  | k + 1 => Sum.elim (stageIndex k) fun j => ⟨k, j⟩

/-- Each correction of stage `k` is a wall of its batch. -/
private theorem stage_wall_eq :
    ∀ k j, (stage hfull k).2.val.wall (.inr j) =
      (batch hfull (stageIndex hfull k j).1).wall (stageIndex hfull k j).2
  | 0, j => j.elim
  | k + 1, .inl j =>
    (((stage hfull k).2.property.exists_succ hfull).choose_spec.choose_spec.2.1 j).trans
      (stage_wall_eq k j)
  | k + 1, .inr j => (batch_wall hfull k j).symm

/-- The corrections of stage `k` come from the batches before `k`. -/
private theorem stageIndex_fst_lt : ∀ k j, (stageIndex hfull k j).1 < k
  | 0, j => j.elim
  | k + 1, .inl j => (stageIndex_fst_lt k j).trans k.lt_succ_self
  | k + 1, .inr _ => k.lt_succ_self

/-- Distinct corrections of a stage sit at distinct positions among the batches. -/
private theorem stageIndex_injective : ∀ k, Function.Injective (stageIndex hfull k)
  | 0 => fun j => j.elim
  | k + 1 =>
    (stageIndex_injective k).sumElim (sigma_mk_injective (β := fun b => Fin (batchSize hfull b)))
      fun j _ hjj' => (stageIndex_fst_lt hfull k j).ne (congrArg Sigma.fst hjj')

/-- Every wall of a batch before `k` is a correction of stage `k`. -/
private theorem mem_range_stageIndex :
    ∀ k (a : Σ b, Fin (batchSize hfull b)), a.1 < k → a ∈ range (stageIndex hfull k)
  | 0, _, ha => absurd ha (Nat.not_lt_zero _)
  | k + 1, ⟨b, j⟩, ha => by
    rcases (Nat.lt_succ_iff.mp ha).lt_or_eq with hb | rfl
    · obtain ⟨j', hj'⟩ := mem_range_stageIndex k ⟨b, j⟩ hb
      exact ⟨.inl j', hj'⟩
    · exact ⟨.inr j, rfl⟩

/-- **Existence of outgoing completions.** A directed diagram whose walls are full affine
hyperplanes extends to a consistent diagram by adjoining countably many outgoing walls. Each added
wall has a pure birth logarithm. -/
theorem exists_outgoingCompletion (hD : D.HasFullHyperplaneWalls) :
    ∃ (κ : Type) (_ : Countable κ) (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
      D.IsOutgoingCompletion F ∧ ∀ j, ∃ b, (F.wall (.inr j)).HasPureBirthLog b := by
  have hfull := D.hasFullHyperplaneWalls_iff.mp hD
  have hcompletion := D.outgoingCompletion_of_pureBirthStages (C := batch hfull)
    (batch_hasPureBirthLog hfull) (batch_outgoing hfull)
  refine ⟨_, inferInstance, _, hcompletion fun k => ?_, fun ⟨b, j⟩ =>
    ⟨b + 1, (D.ofStages_wall_inr (batch hfull) _ b j).symm ▸ batch_hasPureBirthLog hfull b j⟩⟩
  -- Stage `k` sits inside the union as the indices of the batches before `k`.
  let e : ι ⊕ (stage hfull k).1 ↪ stageIndices (η := fun b => Fin (batchSize hfull b)) k :=
    .codRestrict _ ((Function.Embedding.refl ι).sumMap ⟨_, stageIndex_injective hfull k⟩) <| by
      rintro (j | j)
      exacts [inl_mem_stageIndices k j,
        (inr_mem_stageIndices k _).mpr (stageIndex_fst_lt hfull k j)]
  refine ((stage hfull k).2.property.consistent.of_embedding e ?_ ?_)
  · rintro (j | j)
    · exact (restrict_wall _ _ _).trans
        ((D.ofStages_wall_inl _ _ j).trans ((stage hfull k).2.property.wall_inl j).symm)
    · exact (restrict_wall _ _ _).trans ((D.ofStages_wall_inr _ _ _ _).trans
        (stage_wall_eq hfull k j).symm)
  · rintro ⟨j | a, hj⟩ -
    · exact ⟨.inl j, rfl⟩
    · obtain ⟨j', rfl⟩ := mem_range_stageIndex hfull k a ((inr_mem_stageIndices k a).mp hj)
      exact ⟨.inr j', rfl⟩

end

end TauCeti.DirectedDiagram

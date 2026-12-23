/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Assembly
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Step
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Refinement

/-!
# Existence of outgoing completions

Every directed diagram whose walls are full affine hyperplanes has an outgoing completion: a
consistent extension by outgoing walls. Full hyperplanes are automatically incoming, and only
finitely many input walls are active at each order, so this is the existence half of the
consistent completion of an incoming input; `DirectedDiagram.outgoingCompletion_unique` is the
uniqueness half.

The completion is built order by order. Stage `k` consists of the input together with
correction batches `0, …, k - 1`, batch `b` having outgoing walls with pure birth logarithms of
order `b + 1`, and it is consistent at order `k`. The central step
`DirectedDiagram.exists_isLevelConsistent_succ_sum_of_hasPureBirthLog` supplies batch `k`, making
stage `k + 1` consistent at order `k + 1`. Since batch `b` is invisible below order `b + 1`, the
union of all batches (`DirectedDiagram.ofStages`) is order-finite, and its consistency at order `k`
is that of stage `k` (`DirectedDiagram.outgoingCompletion_of_pureBirthStages`).

## Main results

* `DirectedDiagram.exists_outgoingCompletion`: a directed diagram of full affine hyperplanes has
  an outgoing completion, all of whose added walls have pure birth logarithms.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5), Theorem 2.6.
* M. Gross, P. Hacking, S. Keel, M. Kontsevich, *Canonical bases for cluster algebras*,
  [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), Theorem 1.21 and Construction C.1.
* M. Kontsevich, Y. Soibelman, *Affine structures and non-archimedean analytic spaces*,
  [arXiv:math/0406564](https://arxiv.org/abs/math/0406564), Proposition 3.3.2.
-/

public section

open Set TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

noncomputable section

universe u v w

variable {Γ : Type u} {V : Type v} {Λ R L : Type*} {ι : Type w}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  [Module.Free ℤ Γ] (D : DirectedDiagram (d := d) h H ι)

variable (d h H) in
/-- A directed diagram with an explicit index type, used for the correction walls accumulated
before a given order. -/
private abbrev Corrections :=
  Σ κ : Type (max u v), DirectedDiagram (d := d) h H κ

/-- A batch of outgoing walls with pure birth logarithms of order `k + 1` exists for every
diagram of corrections `S`; when the input walls are full hyperplanes and `D.sum S` is a
correction stage consistent at order `k`, adjoining the batch gives consistency at order
`k + 1`. -/
private theorem exists_batch (k : ℕ) {κ : Type (max u v)} (S : DirectedDiagram (d := d) h H κ) :
    ∃ B : Corrections d h H,
      (∀ j, (B.2.wall j).Outgoing) ∧ (∀ j, (B.2.wall j).HasPureBirthLog (k + 1)) ∧
      ((∀ j, ∃ b, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) →
        (D.sum S).IsLevelConsistent k → (∀ j, ∃ b ≤ k, (S.wall j).HasPureBirthLog b) →
          ((D.sum S).sum B.2).IsLevelConsistent (k + 1)) := by
  by_cases hS : (∀ j, ∃ b, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) ∧
      (D.sum S).IsLevelConsistent k ∧ ∀ j, ∃ b ≤ k, (S.wall j).HasPureBirthLog b
  · obtain ⟨hfull, hk, hpure⟩ := hS
    obtain ⟨η, -, F, hout, hbirth, hF⟩ :=
      (D.sum S).exists_isLevelConsistent_succ_sum_of_hasPureBirthLog hk (range Sum.inl)
        (by
          rintro _ ⟨j, rfl⟩
          simpa only [sum_wall_inl] using hfull j)
        (by
          rintro (j | j) hj
          · exact absurd ⟨j, rfl⟩ hj
          · simpa only [sum_wall_inr] using hpure j)
    exact ⟨⟨η, F⟩, hout, hbirth, fun _ _ _ => hF⟩
  · exact ⟨⟨PEmpty, ofFinite PEmpty.elim⟩, nofun, nofun,
      fun hfull hk hpure => absurd ⟨hfull, hk, hpure⟩ hS⟩

/-- The correction batch of order `k + 1` chosen for the corrections `S`. -/
private def batch (k : ℕ) (S : Corrections d h H) : Corrections d h H :=
  (D.exists_batch k S.2).choose

/-- The corrections of the first `k` batches: stage `k` of the completion is `D.sum (stage k).2`.
-/
private def stage : ℕ → Corrections d h H
  | 0 => ⟨PEmpty, ofFinite PEmpty.elim⟩
  | k + 1 => ⟨(stage k).1 ⊕ (D.batch k (stage k)).1, (stage k).2.sum (D.batch k (stage k)).2⟩

/-- The earlier corrections keep their walls in the next stage. -/
private theorem stage_succ_wall_inl (k : ℕ) (j : (D.stage k).1) :
    (D.stage (k + 1)).2.wall (.inl j) = (D.stage k).2.wall j :=
  sum_wall_inl _ _ j

/-- The new batch keeps its walls in the next stage. -/
private theorem stage_succ_wall_inr (k : ℕ) (j : (D.batch k (D.stage k)).1) :
    (D.stage (k + 1)).2.wall (.inr j) = (D.batch k (D.stage k)).2.wall j :=
  sum_wall_inr _ _ j

/-- The walls of batch `b`. -/
private abbrev batchDiagram (b : ℕ) : DirectedDiagram (d := d) h H (D.batch b (D.stage b)).1 :=
  (D.batch b (D.stage b)).2

/-- Every wall of every batch is outgoing. -/
private theorem batch_outgoing (b : ℕ) (j) : ((D.batchDiagram b).wall j).Outgoing :=
  (D.exists_batch b (D.stage b).2).choose_spec.1 j

/-- The walls of batch `b` have pure birth logarithms of order `b + 1`. -/
private theorem batch_hasPureBirthLog (b : ℕ) (j) :
    ((D.batchDiagram b).wall j).HasPureBirthLog (b + 1) :=
  (D.exists_batch b (D.stage b).2).choose_spec.2.1 j

/-- Each stage is a correction stage consistent at its own order: its corrections have pure birth
logarithms of order at most `k`, and it is consistent at order `k`. -/
private theorem stage_spec
    (hfull : ∀ j, ∃ b, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    ∀ k, (∀ j, ∃ b ≤ k, ((D.stage k).2.wall j).HasPureBirthLog b) ∧
      (D.sum (D.stage k).2).IsLevelConsistent k
  | 0 => ⟨nofun, isLevelConsistent_zero _⟩
  | k + 1 => by
    obtain ⟨hpure, hk⟩ := stage_spec hfull k
    have hB := (D.exists_batch k (D.stage k).2).choose_spec
    refine ⟨?_, ?_⟩
    · rintro (j | j)
      · obtain ⟨b, hb, hj⟩ := hpure j
        exact ⟨b, hb.trans k.le_succ, (D.stage_succ_wall_inl k j).symm ▸ hj⟩
      · exact ⟨k + 1, le_rfl, (D.stage_succ_wall_inr k j).symm ▸ hB.2.1 j⟩
    -- The central step gives consistency of `(D.sum S).sum B`; reassociate it.
    · exact (isLevelConsistent_sum_assoc _ _ _ _).mp (hB.2.2 hfull hk hpure)

/-- The position of each correction of stage `k` among all batches. -/
private def stageIndex : ∀ k, (D.stage k).1 → Σ b, (D.batch b (D.stage b)).1
  | 0 => PEmpty.elim
  | k + 1 => Sum.elim (stageIndex k) fun j => ⟨k, j⟩

/-- Each correction of stage `k` is a wall of its batch. -/
private theorem stage_wall_eq :
    ∀ k j, (D.stage k).2.wall j = (D.batchDiagram (D.stageIndex k j).1).wall (D.stageIndex k j).2
  | 0, j => j.elim
  | k + 1, .inl j => (D.stage_succ_wall_inl k j).trans (stage_wall_eq k j)
  | k + 1, .inr j => D.stage_succ_wall_inr k j

/-- The corrections of stage `k` come from the batches before `k`. -/
private theorem stageIndex_fst_lt : ∀ k j, (D.stageIndex k j).1 < k
  | 0, j => j.elim
  | k + 1, .inl j => (stageIndex_fst_lt k j).trans k.lt_succ_self
  | k + 1, .inr _ => k.lt_succ_self

/-- Distinct corrections of a stage sit at distinct positions among the batches. -/
private theorem stageIndex_injective : ∀ k, Function.Injective (D.stageIndex k)
  | 0 => fun j => j.elim
  | k + 1 => by
    rintro (j | j) (j' | j') hjj'
    · exact congrArg Sum.inl (stageIndex_injective k hjj')
    · exact absurd (congrArg Sigma.fst hjj') (D.stageIndex_fst_lt k j).ne
    · exact absurd (congrArg Sigma.fst hjj').symm (D.stageIndex_fst_lt k j').ne
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj hjj').2)

/-- Every wall of a batch before `k` is a correction of stage `k`. -/
private theorem mem_range_stageIndex :
    ∀ k (a : Σ b, (D.batch b (D.stage b)).1), a.1 < k → a ∈ range (D.stageIndex k)
  | 0, _, ha => absurd ha (Nat.not_lt_zero _)
  | k + 1, ⟨b, j⟩, ha => by
    rcases (Nat.lt_succ_iff.mp ha).lt_or_eq with hb | rfl
    · obtain ⟨j', hj'⟩ := mem_range_stageIndex k ⟨b, j⟩ hb
      exact ⟨.inl j', hj'⟩
    · exact ⟨.inr j, rfl⟩

/-- **Existence of outgoing completions.** A directed diagram whose walls are full affine
hyperplanes extends to a consistent diagram by adjoining outgoing walls. Each added wall has a
pure birth logarithm. -/
theorem exists_outgoingCompletion
    (hfull : ∀ j, ∃ b, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    ∃ (κ : Type (max u v)) (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
      D.IsOutgoingCompletion F ∧ ∀ j, ∃ b, (F.wall (.inr j)).HasPureBirthLog b := by
  have hcompletion := D.outgoingCompletion_of_pureBirthStages (C := D.batchDiagram)
    (D.batch_hasPureBirthLog) (D.batch_outgoing)
  refine ⟨_, _, hcompletion fun k => ?_, fun ⟨b, j⟩ =>
    ⟨b + 1, (D.ofStages_wall_inr D.batchDiagram _ b j).symm ▸ D.batch_hasPureBirthLog b j⟩⟩
  -- Stage `k` sits inside the union as the indices of the batches before `k`.
  let e : ι ⊕ (D.stage k).1 ↪ stageIndices (η := fun b => (D.batch b (D.stage b)).1) k :=
    ⟨Sum.elim (fun j => ⟨.inl j, inl_mem_stageIndices k j⟩)
        fun j => ⟨.inr (D.stageIndex k j),
          (inr_mem_stageIndices k _).mpr (D.stageIndex_fst_lt k j)⟩, by
      rintro (j | j) (j' | j') hjj' <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq,
        reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at hjj'
      · exact congrArg Sum.inl hjj'
      · exact congrArg Sum.inr (D.stageIndex_injective k hjj')⟩
  refine ((D.stage_spec hfull k).2.of_embedding e ?_ ?_)
  · rintro (j | j)
    · exact (restrict_wall _ _ _).trans
        ((D.ofStages_wall_inl _ _ j).trans (sum_wall_inl _ _ j).symm)
    · exact (restrict_wall _ _ _).trans ((D.ofStages_wall_inr _ _ _ _).trans
        ((D.stage_wall_eq k j).symm.trans (sum_wall_inr _ _ j).symm))
  · rintro ⟨j | a, hj⟩ -
    · exact ⟨.inl j, rfl⟩
    · obtain ⟨j', rfl⟩ := D.mem_range_stageIndex k a ((inr_mem_stageIndices k a).mp hj)
      exact ⟨.inr j', rfl⟩

end

end TauCeti.DirectedDiagram

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Assembly
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Step
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Refinement

/-!
# Existence of outgoing completions

Suppose `Γ` is free over `ℤ` and each initial wall has support equal to a full affine
hyperplane. Then the directed diagram has an outgoing completion. The completion is built
order by order. Order zero is consistent because the truncated group is trivial. At a stage
consistent through order `k`, whose initial walls are full hyperplanes and whose other walls
have pure birth logarithms of order at most `k`, the central step adjoins a finite batch of
outgoing walls with pure birth logarithms of order `k + 1`. `DirectedDiagram.ofStages`
assembles these batches. Walls in batch `b` are invisible through order `b`, so the union is
order-finite, and consistency of each finite stage passes to the stage of the union through
that order. `DirectedDiagram.CorrectionStep` is one successor step on correction stages, and
`DirectedDiagram.exists_outgoingCompletion_of_correctionStep` assembles it. The
full-hyperplane hypothesis supplies that step.

The stage induction follows `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Limit.lean`
in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors.
The existence statement is T. Mandel, *Scattering diagrams, theta functions, and refined
tropical curve counts*, [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5),
Theorem 2.6, and Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*,
[arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), Appendix C.1.
-/

public section

noncomputable section

open Function Set TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

variable {Γ Λ R V L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  {ι : Type*} {D : DirectedDiagram (d := d) h H ι}

/-- A correction stage of order `k` over `D` retains every wall of `D`, is consistent at
order `k`, and adds only outgoing walls with pure birth logarithms of order at most `k`.
This is the input of the central step at cutoff `k`: the order-zero stage is `D` itself,
and a successor step adjoins walls of birth order `k + 1`. -/
structure IsCorrectionStage (k : ℕ) {κ : Type*} (F : DirectedDiagram (d := d) h H (ι ⊕ κ)) :
    Prop where
  /-- The initial diagram is retained. -/
  wall_inl (j : ι) : F.wall (Sum.inl j) = D.wall j
  /-- The extension is consistent at order `k`. -/
  consistent : F.IsLevelConsistent k
  /-- Every added wall is outgoing. -/
  outgoing (j : κ) : (F.wall (Sum.inr j)).Outgoing
  /-- Every added wall has a pure birth logarithm of order at most `k`. -/
  hasBirth (j : κ) : ∃ b ≤ k, (F.wall (Sum.inr j)).HasPureBirthLog b

/-- One finite stage of the outgoing completion: the initial diagram plus finitely many walls,
packaged as a correction stage of order `k`. -/
private structure Stage (k : ℕ) where
  /-- Number of walls adjoined to the initial diagram. -/
  n : ℕ
  /-- The adjoined walls, indexed by an initial segment. -/
  wall : Fin n → DirectedWall (d := d) h H
  /-- The initial diagram plus these walls is a correction stage of order `k`. -/
  isStage : D.IsCorrectionStage k (D.sum (ofFinite wall))

/-- The order-zero stage adjoins no walls. -/
private def stageZero : D.Stage 0 where
  n := 0
  wall := Fin.elim0
  isStage := {
    wall_inl := fun j => by simp
    consistent := isLevelConsistent_zero _
    outgoing j := j.elim0
    hasBirth j := j.elim0
  }

/-- A finite outgoing correction taking a stage from order `k` to order `k + 1`. -/
private structure SuccData {k : ℕ} (S : D.Stage k) where
  /-- Number of new walls. -/
  m : ℕ
  /-- The new walls. -/
  wall : Fin m → DirectedWall (d := d) h H
  /-- Adjoining the new walls makes the stage consistent at order `k + 1`. -/
  consistent : ((D.sum (ofFinite S.wall)).sum (ofFinite wall)).IsLevelConsistent (k + 1)
  /-- The new walls are outgoing. -/
  outgoing : ∀ j, (wall j).Outgoing
  /-- The new walls have pure birth logarithms of order `k + 1`. -/
  hasBirth : ∀ j, (wall j).HasPureBirthLog (k + 1)

/-- Append a correction on the right of a stage. -/
private def Stage.succ {k : ℕ} (S : D.Stage k) (c : SuccData S) : D.Stage (k + 1) where
  n := S.n + c.m
  wall := Fin.append S.wall c.wall
  isStage := {
    wall_inl := fun j => by simp
    consistent :=
      (D.isLevelConsistent_sum_ofFinite_append_iff (f := S.wall) (g := c.wall)).mp c.consistent
    outgoing := fun j => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa [Fin.append_left] using S.isStage.outgoing i
      · simpa [Fin.append_right] using c.outgoing i
    hasBirth := fun j => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · obtain ⟨b, hb, hlog⟩ := S.isStage.hasBirth i
        exact ⟨b, Nat.le_succ_of_le hb, by simpa [Fin.append_left] using hlog⟩
      · exact ⟨k + 1, le_rfl, by simpa [Fin.append_right] using c.hasBirth i⟩
  }

/-- A successor step on correction stages: from a finite stage of order `k` indexed in `Type`,
adjoin finitely many outgoing walls of birth order `k + 1` and restore consistency at order
`k + 1`. Finite indices of any universe reduce to this one by `Fintype.equivFin`. -/
abbrev CorrectionStep.{w} :=
  ∀ (k : ℕ) {κ : Type} [Finite κ]
    (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
    D.IsCorrectionStage k F →
      ∃ (μ : Type w) (_ : Finite μ) (E : DirectedDiagram (d := d) h H μ),
        (∀ j, (E.wall j).Outgoing) ∧ (∀ j, (E.wall j).HasPureBirthLog (k + 1)) ∧
          (F.sum E).IsLevelConsistent (k + 1)

/-- A successor step on a finite stage supplies the next finite outgoing correction. -/
private theorem exists_succData (hstep : CorrectionStep (D := D)) {k : ℕ} (S : D.Stage k) :
    Nonempty (SuccData S) := by
  obtain ⟨μ, hμ, E, hout, hbirth, hcons⟩ :=
    hstep k (κ := Fin S.n) (D.sum (ofFinite S.wall)) S.isStage
  let _ : Fintype μ := @Fintype.ofFinite μ hμ
  let e := Fintype.equivFin μ
  exact ⟨{
    m := Fintype.card μ
    wall := fun j => E.wall (e.symm j)
    consistent :=
      (isLevelConsistent_sum_equiv_iff e (D.sum (ofFinite S.wall)) E).mp hcons
    outgoing := fun j => hout (e.symm j)
    hasBirth := fun j => hbirth (e.symm j)
  }⟩

/-- At each order, the cumulative stage and the correction that produces the next one.
The two components share one recursive choice, so the next stage is definitionally the
append of this correction. -/
private def tower (hstep : CorrectionStep (D := D)) : ∀ k, Σ S : D.Stage k, SuccData S
  | 0 => ⟨stageZero, Classical.choice (exists_succData hstep stageZero)⟩
  | k + 1 =>
    let prev := tower hstep k
    let S := prev.fst.succ prev.snd
    ⟨S, Classical.choice (exists_succData hstep S)⟩

/-- The stage at each order, obtained by iterating the successor step. -/
private abbrev stages (hstep : CorrectionStep (D := D)) (k : ℕ) : D.Stage k :=
  (tower hstep k).fst

/-- The successor correction adjoined when passing from order `k` to order `k + 1`. -/
private abbrev corr (hstep : CorrectionStep (D := D)) (k : ℕ) : SuccData (stages hstep k) :=
  (tower hstep k).snd

/-- The order-zero stage adjoins no walls. -/
private theorem stages_zero_n (hstep : CorrectionStep (D := D)) : (stages hstep 0).n = 0 := by
  unfold stages
  rw [tower.eq_1]
  rfl

/-- The next stage length is the previous length plus the new batch. -/
private theorem stages_succ_n (hstep : CorrectionStep (D := D)) (k : ℕ) :
    (stages hstep (k + 1)).n = (stages hstep k).n + (corr hstep k).m := by
  unfold stages corr
  rw [tower.eq_2]
  rfl

/-- The next stage's walls are the previous walls followed by the new batch.
At a successor the stage length is definitionally that sum, so an appended index is
already an index of the next stage. -/
private theorem stages_succ_wall (hstep : CorrectionStep (D := D)) (k : ℕ)
    (u : Fin ((stages hstep k).n + (corr hstep k).m)) :
    (stages hstep (k + 1)).wall u =
      Fin.append (stages hstep k).wall (corr hstep k).wall u := by
  unfold stages corr
  -- `tower` is recursive, so the successor clause is the equation lemma `tower.eq_2`.
  -- `cases` substitutes that tuple; only then is the wall field `Fin.append`.
  cases tower.eq_2 hstep k
  rfl

/-- The number of walls adjoined through order `k` is the sum of the batch sizes. -/
private theorem stages_n_eq (hstep : CorrectionStep (D := D)) (k : ℕ) :
    (stages hstep k).n = ∑ b : Fin k, (corr hstep b.val).m := by
  induction k with
  | zero =>
    rw [stages_zero_n]
    simp [Finset.univ_eq_empty]
  | succ k ih =>
    rw [stages_succ_n, ih, Fin.sum_univ_castSucc]
    simp [Fin.val_castSucc, Fin.val_last]

/-- Positions in the cumulative stage are the correction walls born before that order. -/
private def addedEquiv (hstep : CorrectionStep (D := D)) (k : ℕ) :
    Fin (stages hstep k).n ≃ Σ b : Fin k, Fin ((corr hstep b.val).m) :=
  (finCongr (stages_n_eq hstep k)).trans finSigmaFinEquiv.symm

/-- `finSigmaFinEquiv` sends a cumulative position to its underlying index. -/
private theorem addedEquiv_coe (hstep : CorrectionStep (D := D)) (k : ℕ)
    (j : Fin (stages hstep k).n) :
    (finSigmaFinEquiv (addedEquiv hstep k j) : ℕ) = j := by
  rw [addedEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply_coe]

/-- A position already present at order `k` keeps its batch coordinate at the next stage. -/
private theorem addedEquiv_castAdd (hstep : CorrectionStep (D := D)) (k : ℕ)
    (i : Fin (stages hstep k).n) :
    addedEquiv hstep (k + 1) (Fin.castAdd (corr hstep k).m i) =
      ⟨(addedEquiv hstep k i).fst.castSucc, (addedEquiv hstep k i).snd⟩ := by
  apply finSigmaFinEquiv.injective
  apply Fin.ext
  have hL := addedEquiv_coe hstep (k + 1) (Fin.castAdd (corr hstep k).m i)
  rw [hL, Fin.val_castAdd, ← addedEquiv_coe hstep k i, finSigmaFinEquiv_apply,
    finSigmaFinEquiv_apply]
  simp [Fin.val_castSucc]

/-- A position added at the step from `k` to `k + 1` lies in batch `k`. -/
private theorem addedEquiv_natAdd (hstep : CorrectionStep (D := D)) (k : ℕ)
    (i : Fin (corr hstep k).m) :
    addedEquiv hstep (k + 1) (Fin.natAdd (stages hstep k).n i) =
      ⟨Fin.last k, i⟩ := by
  apply finSigmaFinEquiv.injective
  apply Fin.ext
  have hL := addedEquiv_coe hstep (k + 1) (Fin.natAdd (stages hstep k).n i)
  rw [hL, Fin.val_natAdd, stages_n_eq, finSigmaFinEquiv_apply]
  simp [Fin.val_last]

/-- A cumulative stage wall is the wall of its birth batch. -/
private theorem stages_wall_toBatch (hstep : CorrectionStep (D := D)) {k : ℕ}
    (j : Fin (stages hstep k).n) :
    (stages hstep k).wall j =
      (corr hstep (addedEquiv hstep k j).fst.val).wall (addedEquiv hstep k j).snd := by
  induction k with
  | zero => exact (Fin.cast (stages_zero_n hstep) j).elim0
  | succ k ih =>
    -- The next length is definitionally the appended sum, so split that interval directly.
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [stages_succ_wall, Fin.append_left, ih, addedEquiv_castAdd]
      simp [Fin.val_castSucc]
    · rw [stages_succ_wall, Fin.append_right, addedEquiv_natAdd]
      simp [Fin.val_last]

/-- Send a cumulative stage index to its place in the stage of `ofStages`. -/
private def indexMap (hstep : CorrectionStep (D := D)) (k : ℕ) :
    ι ⊕ Fin (stages hstep k).n →
      stageIndices (ι := ι) (η := fun b => Fin ((corr hstep b).m)) k :=
  Sum.elim
    (fun j => ⟨Sum.inl j, inl_mem_stageIndices k j⟩)
    (fun j => ⟨Sum.inr ⟨(addedEquiv hstep k j).fst.val, (addedEquiv hstep k j).snd⟩,
      (inr_mem_stageIndices k _).mpr (addedEquiv hstep k j).fst.isLt⟩)

private theorem indexMap_bijective (hstep : CorrectionStep (D := D)) (k : ℕ) :
    Bijective (indexMap hstep k) := by
  constructor
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have hval := congrArg Subtype.val h
        simp only [indexMap, Sum.elim_inl] at hval
        exact congrArg Sum.inl (Sum.inl.inj hval)
      | inr b =>
        have hval := congrArg Subtype.val h
        simp only [indexMap, Sum.elim_inl, Sum.elim_inr] at hval
        exact nomatch hval
    | inr a =>
      cases b with
      | inl b =>
        have hval := congrArg Subtype.val h
        simp only [indexMap, Sum.elim_inl, Sum.elim_inr] at hval
        exact nomatch hval
      | inr b =>
        have hval := congrArg Subtype.val h
        simp only [indexMap, Sum.elim_inr] at hval
        injection hval with hs
        injection hs with hfst hsnd
        apply congrArg Sum.inr
        apply (addedEquiv hstep k).injective
        exact Sigma.ext (Fin.ext hfst) hsnd
  · intro ⟨s, hs⟩
    cases s with
    | inl j => exact ⟨Sum.inl j, by simp [indexMap]⟩
    | inr a =>
      have ha : a.fst < k := (inr_mem_stageIndices k a).mp hs
      refine ⟨Sum.inr ((addedEquiv hstep k).symm ⟨⟨a.fst, ha⟩, a.snd⟩), ?_⟩
      apply Subtype.ext
      simp only [indexMap, Sum.elim_inr]
      rw [(addedEquiv hstep k).apply_symm_apply ⟨⟨a.fst, ha⟩, a.snd⟩]

/-- The cumulative stage index is the stage of `ofStages` through that order. -/
private def indexEquiv (hstep : CorrectionStep (D := D)) (k : ℕ) :
    ι ⊕ Fin (stages hstep k).n ≃
      stageIndices (ι := ι) (η := fun b => Fin ((corr hstep b).m)) k :=
  Equiv.ofBijective (indexMap hstep k) (indexMap_bijective hstep k)

/-- An initial wall keeps its index in the stage of the union. -/
private theorem indexEquiv_apply_inl (hstep : CorrectionStep (D := D)) (k : ℕ) (j : ι) :
    (indexEquiv hstep k (Sum.inl j)).val = Sum.inl j := rfl

/-- An adjoined wall appears as its birth batch in the stage of the union. -/
private theorem indexEquiv_apply_inr (hstep : CorrectionStep (D := D)) (k : ℕ)
    (j : Fin (stages hstep k).n) :
    (indexEquiv hstep k (Sum.inr j)).val =
      Sum.inr ⟨(addedEquiv hstep k j).fst.val, (addedEquiv hstep k j).snd⟩ := rfl

/-- The finite correction batch adjoined when passing to order `b + 1`. -/
private def batch (hstep : CorrectionStep (D := D)) (b : ℕ) :
    DirectedDiagram (d := d) h H (Fin ((corr hstep b).m)) :=
  ofFinite (corr hstep b).wall

/-- Each wall of batch `b` has a pure birth logarithm of order `b + 1`. -/
private theorem batch_hasBirth (hstep : CorrectionStep (D := D)) (b : ℕ)
    (j : Fin ((corr hstep b).m)) :
    ((batch hstep b).wall j).HasPureBirthLog (b + 1) := by
  simpa [batch, ofFinite_wall] using (corr hstep b).hasBirth j

/-- Each wall of a correction batch is outgoing. -/
private theorem batch_outgoing (hstep : CorrectionStep (D := D)) (b : ℕ)
    (j : Fin ((corr hstep b).m)) :
    ((batch hstep b).wall j).Outgoing := by
  simpa [batch, ofFinite_wall] using (corr hstep b).outgoing j

/-- Walls of batch `b` are invisible through order `b`. -/
private theorem batch_invisible (hstep : CorrectionStep (D := D)) (b : ℕ)
    (j : Fin ((corr hstep b).m)) :
    projection b ((batch hstep b).wall j).label = 1 :=
  (batch_hasBirth hstep b j).projection_eq_one_iff.mpr (Nat.lt_succ_self b)

/-- At order `k`, the stage of the assembled union agrees with the cumulative finite stage. -/
private theorem restrict_stage_isLevelConsistent (hstep : CorrectionStep (D := D)) (k : ℕ) :
    ((D.ofStages (batch hstep) (batch_invisible hstep)).restrict
      (stageIndices (ι := ι) (η := fun b => Fin ((corr hstep b).m)) k)).IsLevelConsistent k := by
  let e := indexEquiv hstep k
  refine (stages hstep k).isStage.consistent.of_embedding e.toEmbedding ?_
      (subset_range_of_surjective e.surjective _)
  intro j
  cases j with
  | inl j =>
    rw [restrict_wall, Equiv.toEmbedding_apply, indexEquiv_apply_inl, ofStages_wall_inl,
      sum_wall_inl]
  | inr j =>
    rw [restrict_wall, Equiv.toEmbedding_apply, indexEquiv_apply_inr, ofStages_wall_inr, batch,
      ofFinite_wall, sum_wall_inr, ofFinite_wall]
    exact (stages_wall_toBatch hstep j).symm

/-- Assemble an outgoing completion from a successor step on correction stages.
From any correction stage of order `k`, `hstep` adjoins finitely many outgoing walls
with pure birth logarithms of order `k + 1` and restores consistency at order `k + 1`.
The resulting batches are invisible through their birth order, so `DirectedDiagram.ofStages`
is an outgoing completion, and each added wall is active exactly from its birth order on. -/
theorem exists_outgoingCompletion_of_correctionStep
    (hstep : CorrectionStep (D := D)) :
    ∃ (κ : Type) (_ : Countable κ) (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
      D.IsOutgoingCompletion F ∧
        ∀ j, ∃ b, (F.wall (Sum.inr j)).HasPureBirthLog b ∧
          ∀ k, Sum.inr j ∈ F.active k ↔ b ≤ k := by
  refine ⟨Σ b, Fin ((corr hstep b).m), inferInstance,
      D.ofStages (batch hstep) (batch_invisible hstep), ?_, ?_⟩
  · exact D.outgoingCompletion_of_pureBirthStages (batch_hasBirth hstep) (batch_outgoing hstep)
      fun k => restrict_stage_isLevelConsistent hstep k
  · intro j
    refine ⟨j.fst + 1, ?_, fun k => ?_⟩
    · rw [ofStages_wall_inr]
      exact batch_hasBirth hstep j.fst j.snd
    · rw [mem_active, ofStages_wall_inr]
      exact ((batch_hasBirth hstep j.fst j.snd).projection_eq_one_iff.not).trans Nat.not_lt

/-- **Existence of an outgoing completion.** Suppose `Γ` is free over `ℤ` and each wall of `D`
has support equal to a full affine hyperplane. Then `D` admits a consistent extension that keeps
those walls and adds only countably many outgoing walls, each with a pure birth logarithm and
active exactly from that order on. -/
theorem exists_outgoingCompletion [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    ∃ (κ : Type) (_ : Countable κ) (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
      D.IsOutgoingCompletion F ∧
        ∀ j, ∃ b, (F.wall (Sum.inr j)).HasPureBirthLog b ∧
          ∀ k, Sum.inr j ∈ F.active k ↔ b ≤ k :=
  exists_outgoingCompletion_of_correctionStep fun k {κ : Type} [Finite κ]
      (F : DirectedDiagram (d := d) h H (ι ⊕ κ)) hF =>
    F.exists_isLevelConsistent_succ_sum_of_hasPureBirthLog hF.consistent (Set.range Sum.inl)
      (by
        rintro _ ⟨j, rfl⟩
        rw [hF.wall_inl]
        exact hfull j)
      (by
        intro j hj
        cases j with
        | inl j => exact (hj ⟨j, rfl⟩).elim
        | inr j => exact hF.hasBirth j)

end TauCeti.DirectedDiagram

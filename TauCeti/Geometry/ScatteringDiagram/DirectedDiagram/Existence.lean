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
that order. The same induction, for an arbitrary successor step on correction stages, is
`DirectedDiagram.exists_outgoingCompletion_of_correctionStep`. The full-hyperplane hypothesis
supplies that step.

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

/-- One finite stage of the outgoing completion, consistent at a fixed order. -/
private structure Stage (k : ℕ) where
  /-- Number of walls adjoined to the initial diagram. -/
  n : ℕ
  /-- The adjoined walls, indexed by an initial segment. -/
  wall : Fin n → DirectedWall (d := d) h H
  /-- The initial diagram plus these walls is consistent at order `k`. -/
  consistent : (D.sum (ofFinite wall)).IsLevelConsistent k
  /-- Every adjoined wall is outgoing. -/
  outgoing : ∀ j, (wall j).Outgoing
  /-- Birth order of each adjoined wall. -/
  birthOrder : Fin n → ℕ
  /-- Birth orders at this stage are at most the stage cutoff. -/
  birth_le : ∀ j, birthOrder j ≤ k
  /-- Each adjoined wall has a pure birth logarithm of its birth order. -/
  hasBirth : ∀ j, (wall j).HasPureBirthLog (birthOrder j)

/-- The order-zero stage adjoins no walls. -/
private def stageZero : D.Stage 0 where
  n := 0
  wall := Fin.elim0
  consistent := isLevelConsistent_zero _
  outgoing j := j.elim0
  birthOrder := Fin.elim0
  birth_le j := j.elim0
  hasBirth j := j.elim0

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
  consistent :=
    (D.isLevelConsistent_sum_ofFinite_append_iff (f := S.wall) (g := c.wall)).mp c.consistent
  outgoing j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [wall, Fin.append_left] using S.outgoing i
    · simpa [wall, Fin.append_right] using c.outgoing i
  birthOrder := Fin.append S.birthOrder (fun _ => k + 1)
  birth_le j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [birthOrder, Fin.append_left] using Nat.le_succ_of_le (S.birth_le i)
    · simp [Fin.append_right]
  hasBirth j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [wall, birthOrder, Fin.append_left] using S.hasBirth i
    · simpa [wall, birthOrder, Fin.append_right] using c.hasBirth i

/-- A successor step on correction stages: from a finite stage of order `k` indexed in `Type`,
adjoin finitely many outgoing walls of birth order `k + 1` and restore consistency at order
`k + 1`. Finite indices of any universe reduce to this one by `Fintype.equivFin`. -/
private abbrev CorrectionStep.{w} :=
  ∀ (k : ℕ) {κ : Type} [Finite κ]
    (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
    D.IsCorrectionStage k F →
      ∃ (μ : Type w) (_ : Finite μ) (E : DirectedDiagram (d := d) h H μ),
        (∀ j, (E.wall j).Outgoing) ∧ (∀ j, (E.wall j).HasPureBirthLog (k + 1)) ∧
          (F.sum E).IsLevelConsistent (k + 1)

/-- A successor step on a finite stage supplies the next finite outgoing correction. -/
private theorem exists_succData (hstep : CorrectionStep (D := D)) {k : ℕ} (S : D.Stage k) :
    Nonempty (SuccData S) := by
  let L : DirectedDiagram (d := d) h H (ι ⊕ Fin S.n) := D.sum (ofFinite S.wall)
  have hStage : D.IsCorrectionStage k L := {
    wall_inl := fun j => by simp [L]
    consistent := S.consistent
    outgoing := fun j => by simpa [L] using S.outgoing j
    hasBirth := fun j => ⟨S.birthOrder j, S.birth_le j, by simpa [L] using S.hasBirth j⟩
  }
  obtain ⟨μ, hμ, E, hout, hbirth, hcons⟩ := hstep k (κ := Fin S.n) L hStage
  let _ : Fintype μ := @Fintype.ofFinite μ hμ
  let e := Fintype.equivFin μ
  exact ⟨{
    m := Fintype.card μ
    wall := fun j => E.wall (e.symm j)
    consistent := (isLevelConsistent_sum_equiv_iff e L E).mp hcons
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

/-- The next stage wall, read at `j`, is the appended batch at the transported index. -/
private theorem stages_succ_wall (hstep : CorrectionStep (D := D)) (k : ℕ)
    (j : Fin (stages hstep (k + 1)).n) :
    (stages hstep (k + 1)).wall j =
      Fin.append (stages hstep k).wall (corr hstep k).wall
        (j.cast (stages_succ_n hstep k).symm) := by
  unfold stages corr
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
    addedEquiv hstep (k + 1)
        ((Fin.castAdd (corr hstep k).m i).cast (stages_succ_n hstep k)) =
      ⟨(addedEquiv hstep k i).fst.castSucc, (addedEquiv hstep k i).snd⟩ := by
  apply finSigmaFinEquiv.injective
  apply Fin.ext
  refine (addedEquiv_coe hstep (k + 1) _).trans ?_
  refine (Fin.val_cast _ _).trans ?_
  refine (Fin.val_castAdd _ _).trans ?_
  refine (addedEquiv_coe hstep k i).symm.trans ?_
  refine (finSigmaFinEquiv_apply _).trans ?_
  refine (finSigmaFinEquiv_apply _).symm.trans ?_
  simp [Fin.val_castSucc, Fin.val_castLE]

/-- A position added at the step from `k` to `k + 1` lies in batch `k`. -/
private theorem addedEquiv_natAdd (hstep : CorrectionStep (D := D)) (k : ℕ)
    (i : Fin (corr hstep k).m) :
    addedEquiv hstep (k + 1)
        ((Fin.natAdd (stages hstep k).n i).cast (stages_succ_n hstep k)) =
      ⟨Fin.last k, i⟩ := by
  apply finSigmaFinEquiv.injective
  apply Fin.ext
  refine (addedEquiv_coe hstep (k + 1) _).trans ?_
  refine (Fin.val_cast _ _).trans ?_
  refine (Fin.val_natAdd _ _).trans ?_
  refine (congrArg (fun n : ℕ => n + (i : ℕ)) (stages_n_eq hstep k)).trans ?_
  simp [finSigmaFinEquiv_apply, Fin.val_last, Fin.val_castLE]

/-- A cumulative stage wall is the wall of its birth batch. -/
private theorem stages_wall_toBatch (hstep : CorrectionStep (D := D)) {k : ℕ}
    (j : Fin (stages hstep k).n) :
    (stages hstep k).wall j =
      (corr hstep (addedEquiv hstep k j).fst.val).wall (addedEquiv hstep k j).snd := by
  induction k with
  | zero => exact (Fin.cast (stages_zero_n hstep) j).elim0
  | succ k ih =>
    let w (a : Σ b : Fin (k + 1), Fin ((corr hstep b.val).m)) :=
      (corr hstep a.fst.val).wall a.snd
    -- `finCongr` is surjective, so reindex `j` once and then split the appended interval.
    let t := j.cast (stages_succ_n hstep k).symm
    have hback : j = t.cast (stages_succ_n hstep k) :=
      ((finCongr (stages_succ_n hstep k)).eq_symm_apply.mp rfl).symm
    have hround (u : Fin ((stages hstep k).n + (corr hstep k).m)) :
        ((u.cast (stages_succ_n hstep k)).cast (stages_succ_n hstep k).symm) = u :=
      (finCongr (stages_succ_n hstep k)).left_inv u
    refine hback.symm ▸ Fin.addCases
      (motive := fun u =>
        (stages hstep (k + 1)).wall (u.cast (stages_succ_n hstep k)) =
          w (addedEquiv hstep (k + 1) (u.cast (stages_succ_n hstep k))))
      (fun i => ?_) (fun i => ?_) t
    · calc
        (stages hstep (k + 1)).wall
            ((Fin.castAdd (corr hstep k).m i).cast (stages_succ_n hstep k))
          = Fin.append (stages hstep k).wall (corr hstep k).wall
              (((Fin.castAdd (corr hstep k).m i).cast (stages_succ_n hstep k)).cast
                (stages_succ_n hstep k).symm) :=
            stages_succ_wall hstep k _
        _ = Fin.append (stages hstep k).wall (corr hstep k).wall
              (Fin.castAdd (corr hstep k).m i) :=
            congrArg _ (hround _)
        _ = (stages hstep k).wall i :=
          Fin.append_left (stages hstep k).wall (corr hstep k).wall i
        _ = (corr hstep (addedEquiv hstep k i).fst.val).wall (addedEquiv hstep k i).snd := ih i
        _ = w (addedEquiv hstep (k + 1)
            ((Fin.castAdd (corr hstep k).m i).cast (stages_succ_n hstep k))) :=
          (congrArg w (addedEquiv_castAdd hstep k i)).symm
    · calc
        (stages hstep (k + 1)).wall
            ((Fin.natAdd (stages hstep k).n i).cast (stages_succ_n hstep k))
          = Fin.append (stages hstep k).wall (corr hstep k).wall
              (((Fin.natAdd (stages hstep k).n i).cast (stages_succ_n hstep k)).cast
                (stages_succ_n hstep k).symm) :=
            stages_succ_wall hstep k _
        _ = Fin.append (stages hstep k).wall (corr hstep k).wall
              (Fin.natAdd (stages hstep k).n i) :=
            congrArg _ (hround _)
        _ = (corr hstep k).wall i :=
          Fin.append_right (stages hstep k).wall (corr hstep k).wall i
        _ = w (addedEquiv hstep (k + 1)
            ((Fin.natAdd (stages hstep k).n i).cast (stages_succ_n hstep k))) :=
          (congrArg w (addedEquiv_natAdd hstep k i)).symm

/-- The cumulative stage index is the stage of `ofStages` through that order. -/
private def indexEquiv (hstep : CorrectionStep (D := D)) (k : ℕ) :
    ι ⊕ Fin (stages hstep k).n ≃
      stageIndices (ι := ι) (η := fun b => Fin ((corr hstep b).m)) k :=
  let η := fun b : ℕ => Fin ((corr hstep b).m)
  let p : ι ⊕ (Σ b, η b) → Prop :=
    Sum.elim (fun _ => True) (fun a => a.fst < k)
  let eLeft : ι ≃ {a : ι // p (Sum.inl a)} :=
    (Equiv.subtypeUnivEquiv fun _ => by simp [p]).symm
  let eRight : Fin (stages hstep k).n ≃ {a : Σ b, η b // p (Sum.inr a)} :=
    (addedEquiv hstep k).trans <|
      (Fin.equivSubtype.sigmaCongrLeft (β := fun x : {n : ℕ // n < k} => η x.val)).trans <|
        (Equiv.subtypeSigmaEquiv η (fun b => b < k)).symm.trans <|
          Equiv.subtypeEquivRight fun _ => by simp [p]
  ((eLeft.sumCongr eRight).trans (Equiv.subtypeSum (p := p)).symm).trans
    (Equiv.subtypeEquivRight fun j => by
      cases j with
      | inl j => simp [p, inl_mem_stageIndices]
      | inr a => simp [p, inr_mem_stageIndices])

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
  refine (stages hstep k).consistent.of_embedding e.toEmbedding ?_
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
theorem exists_outgoingCompletion_of_correctionStep.{w}
    (hstep : ∀ (k : ℕ) {κ : Type} [Finite κ]
      (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
      D.IsCorrectionStage k F →
        ∃ (μ : Type w) (_ : Finite μ) (E : DirectedDiagram (d := d) h H μ),
          (∀ j, (E.wall j).Outgoing) ∧ (∀ j, (E.wall j).HasPureBirthLog (k + 1)) ∧
            (F.sum E).IsLevelConsistent (k + 1)) :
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
        | inr j =>
          obtain ⟨b, hb, hlog⟩ := hF.hasBirth j
          exact ⟨b, hb, hlog⟩)

end TauCeti.DirectedDiagram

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
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Step
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Refinement

/-!
# Existence of outgoing completions

Suppose `Γ` is free over `ℤ` and each initial wall has support equal to a full affine
hyperplane. Then the directed diagram has an outgoing completion. The completion is built
order by order. A correction stage of index `k + 1` retains the initial walls, is consistent
at order `k`, and adds only outgoing walls with pure birth logarithms of order at most `k`.
The stage of index `1` is the initial diagram with an empty family of added walls: order zero
is consistent because the truncated group is trivial. The central step
`DirectedDiagram.exists_isLevelConsistent_succ_sum_of_hasPureBirthLog` consumes that stage
and adjoins a finite batch of outgoing walls with pure birth logarithms of order `k + 1`.
`DirectedDiagram.ofStages` assembles these batches. Walls in batch `b` are invisible through
order `b`, so the union is order-finite, and consistency of each finite stage passes to the
stage of the union through that order. `DirectedDiagram.CorrectionStep` is one successor
step on correction stages, and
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

/-- A correction stage of index `k`, for `k ≥ 1`, over `D`. The diagram retains every wall
of `D`, is consistent through order `k - 1`, and adds only outgoing walls with pure birth
logarithms of order strictly below `k`. The stage of index `1` is `D` with an empty family
of added walls. `DirectedDiagram.exists_isLevelConsistent_succ_sum_of_hasPureBirthLog`
consumes a stage of index `k + 1` and adjoins outgoing walls of birth order `k + 1`. -/
structure IsCorrectionStage (k : ℕ) {κ : Type*} (F : DirectedDiagram (d := d) h H (ι ⊕ κ)) :
    Prop where
  /-- The initial diagram is retained. -/
  wall_inl (j : ι) : F.wall (Sum.inl j) = D.wall j
  /-- The extension is consistent through order `k - 1`. -/
  consistent : F.IsLevelConsistent (k - 1)
  /-- Every added wall is outgoing. -/
  outgoing (j : κ) : (F.wall (Sum.inr j)).Outgoing
  /-- Every added wall has a pure birth logarithm of order strictly below `k`. -/
  hasBirth (j : κ) : ∃ b < k, (F.wall (Sum.inr j)).HasPureBirthLog b

/-- The initial diagram with an empty family of added walls is a correction stage of index `1`. -/
theorem isCorrectionStage_one {κ : Type*} [IsEmpty κ] (E : DirectedDiagram (d := d) h H κ) :
    D.IsCorrectionStage 1 (D.sum E) where
  wall_inl j := by simp
  consistent := isLevelConsistent_zero _
  outgoing j := isEmptyElim j
  hasBirth j := isEmptyElim j

/-- Adjoin outgoing walls of birth order `k` to a correction stage of index `k`.
Reindexing the summed diagram along an equivalence `σ` that fixes the initial summand
yields a correction stage of index `k + 1`. -/
theorem IsCorrectionStage.sum {k : ℕ} {κ μ ν : Type*}
    {F : DirectedDiagram (d := d) h H (ι ⊕ κ)} (hF : D.IsCorrectionStage k F)
    (E : DirectedDiagram (d := d) h H μ) (hout : ∀ j, (E.wall j).Outgoing)
    (hbirth : ∀ j, (E.wall j).HasPureBirthLog k)
    (hcons : (F.sum E).IsLevelConsistent k)
    {G : DirectedDiagram (d := d) h H (ι ⊕ ν)} (σ : (ι ⊕ κ) ⊕ μ ≃ ι ⊕ ν)
    (hσ : ∀ j, G.wall (σ j) = (F.sum E).wall j)
    (hfix : ∀ j : ι, σ (Sum.inl (Sum.inl j)) = Sum.inl j) :
    D.IsCorrectionStage (k + 1) G := by
  have hGwall (j : ι ⊕ ν) : G.wall j = (F.sum E).wall (σ.symm j) := by
    rw [← hσ, Equiv.apply_symm_apply]
  have hpre (j : ν) :
      (∃ i, G.wall (Sum.inr j) = F.wall (Sum.inr i)) ∨
        (∃ i, G.wall (Sum.inr j) = E.wall i) := by
    have hwall : (F.sum E).wall (σ.symm (Sum.inr j)) = G.wall (Sum.inr j) := by
      rw [← hσ, Equiv.apply_symm_apply]
    cases hidx : σ.symm (Sum.inr j) with
    | inl s =>
      cases s with
      | inl i =>
        have hcontr : Sum.inr j = Sum.inl i := by
          rw [← Equiv.apply_symm_apply σ (Sum.inr j), hidx]
          exact hfix i
        cases hcontr
      | inr i =>
        exact Or.inl ⟨i, by rw [← hwall, hidx, sum_wall_inl]⟩
    | inr i =>
      exact Or.inr ⟨i, by rw [← hwall, hidx, sum_wall_inr]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have hpreL : σ.symm (Sum.inl j) = Sum.inl (Sum.inl j) :=
      σ.symm_apply_eq.mpr (hfix j).symm
    rw [hGwall, hpreL, sum_wall_inl]
    exact hF.wall_inl j
  · have hG : G.IsLevelConsistent k :=
      ((Refinement.ofEquiv σ.symm hGwall).isLevelConsistent_iff k).mp hcons
    simpa [Nat.add_sub_cancel] using hG
  · intro j
    obtain (⟨i, hwall⟩ | ⟨i, hwall⟩) := hpre j
    · simpa [hwall] using hF.outgoing i
    · simpa [hwall] using hout i
  · intro j
    obtain (⟨i, hwall⟩ | ⟨i, hwall⟩) := hpre j
    · obtain ⟨b, hb, hlog⟩ := hF.hasBirth i
      exact ⟨b, Nat.lt_succ_of_lt hb, by simpa [hwall] using hlog⟩
    · exact ⟨k, Nat.lt_succ_self k, by simpa [hwall] using hbirth i⟩

/-- One finite stage of the outgoing completion: the initial diagram plus finitely many walls,
packaged as a correction stage of index `k + 1`. -/
private structure Stage (k : ℕ) where
  /-- Number of walls adjoined to the initial diagram. -/
  n : ℕ
  /-- The adjoined walls, indexed by an initial segment. -/
  wall : Fin n → DirectedWall (d := d) h H
  /-- The initial diagram plus these walls is a correction stage of index `k + 1`. -/
  isStage : D.IsCorrectionStage (k + 1) (D.sum (ofFinite wall))

/-- The stage of index `1` adjoins no walls. -/
private def stageZero : D.Stage 0 where
  n := 0
  wall := Fin.elim0
  isStage := by
    simpa [Nat.zero_add] using D.isCorrectionStage_one (ofFinite Fin.elim0)

/-- A finite outgoing correction taking a stage of index `k + 1` to index `k + 2`. -/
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
  isStage := by
    let E := ofFinite c.wall
    let G := D.sum (ofFinite (Fin.append S.wall c.wall))
    let σ : (ι ⊕ Fin S.n) ⊕ Fin c.m ≃ ι ⊕ Fin (S.n + c.m) :=
      (Equiv.sumAssoc ι (Fin S.n) (Fin c.m)).trans
        (Equiv.sumCongr (Equiv.refl ι) finSumFinEquiv)
    exact S.isStage.sum E (fun j => by simpa [E, ofFinite_wall] using c.outgoing j)
      (fun j => by simpa [E, ofFinite_wall] using c.hasBirth j) c.consistent (G := G) (σ := σ)
      (fun j => by
        cases j with
        | inl j =>
          cases j with
          | inl j =>
            simp [σ, E, G, Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply, sum_wall_inl]
          | inr j =>
            simp [σ, E, G, Equiv.sumAssoc_apply_inl_inr, Equiv.sumCongr_apply,
              finSumFinEquiv_apply_left, Fin.append_left, ofFinite_wall, sum_wall_inr]
        | inr j =>
          simp [σ, E, G, Equiv.sumAssoc_apply_inr, Equiv.sumCongr_apply,
            finSumFinEquiv_apply_right, Fin.append_right, ofFinite_wall, sum_wall_inr])
      (fun j => by simp [σ, Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply])

/-- A successor step on correction stages. From a stage of index `k + 1`, adjoin finitely
many outgoing walls of birth order `k + 1` and restore consistency at order `k + 1`.
Finite indices of any universe reduce to `Fin` by `Fintype.equivFin`. -/
abbrev CorrectionStep.{w} :=
  ∀ (k : ℕ) {κ : Type} [Finite κ]
    (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
    D.IsCorrectionStage (k + 1) F →
      ∃ (μ : Type w) (_ : Finite μ) (E : DirectedDiagram (d := d) h H μ),
        (∀ j, (E.wall j).Outgoing) ∧ (∀ j, (E.wall j).HasPureBirthLog (k + 1)) ∧
          (F.sum E).IsLevelConsistent (k + 1)

/-- Transport consistency across `Fintype.equivFin` on the right summand. The target is the
`ofFinite` diagram on the reindexed walls. -/
private theorem isLevelConsistent_sum_equiv_iff {κ κ' ιL : Type*} [Finite κ'] {k : ℕ}
    (e : κ ≃ κ') (L : DirectedDiagram (d := d) h H ιL)
    (E : DirectedDiagram (d := d) h H κ) :
    (L.sum E).IsLevelConsistent k ↔
      (L.sum (ofFinite fun j : κ' => E.wall (e.symm j))).IsLevelConsistent k := by
  let σ := Equiv.sumCongr (Equiv.refl ιL) e
  have hwall (j : ιL ⊕ κ) :
      (L.sum (ofFinite fun i => E.wall (e.symm i))).wall (σ j) = (L.sum E).wall j := by
    cases j with
    | inl j => simp [σ, sum_wall_inl]
    | inr j =>
      have hσ : σ (Sum.inr j) = Sum.inr (e j) := by simp [σ, Equiv.sumCongr_apply]
      rw [hσ]
      simp only [sum_wall_inr, ofFinite_wall]
      exact congrArg E.wall (e.symm_apply_apply j)
  exact ((Refinement.ofEquiv σ (fun j => (hwall j).symm)).isLevelConsistent_iff k).symm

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
  -- `tower hstep (k + 1)` reduces to a pair whose first component is
  -- `(tower hstep k).fst.succ (tower hstep k).snd`, and the `wall` field of
  -- `Stage.succ` is `Fin.append`.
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

/-- The assembled union, restricted to walls born before order `k`, is consistent at
order `k`. -/
private theorem restrict_stage_isLevelConsistent (hstep : CorrectionStep (D := D)) (k : ℕ) :
    ((D.ofStages (batch hstep) (batch_invisible hstep)).restrict
      (stageIndices (ι := ι) (η := fun b => Fin ((corr hstep b).m)) k)).IsLevelConsistent k := by
  let F := D.ofStages (batch hstep) (batch_invisible hstep)
  let φ : (Σ b : Fin k, Fin ((corr hstep b.val).m)) ↪ Σ b, Fin ((corr hstep b).m) :=
    Fin.valEmbedding.sigmaMap (fun b => Function.Embedding.refl (Fin ((corr hstep b.val).m)))
  -- Initial indices stay on the left. A cumulative position is its birth batch.
  let e : ι ⊕ Fin (stages hstep k).n ↪ ι ⊕ Σ b, Fin ((corr hstep b).m) :=
    (Embedding.refl ι).sumMap ((addedEquiv hstep k).toEmbedding.trans φ)
  have hstage : F.active k ⊆ stageIndices (ι := ι) (η := fun b => Fin ((corr hstep b).m)) k :=
    D.active_ofStages_subset_stageIndices (batch hstep) (batch_invisible hstep) le_rfl
  have hbatch (j : Fin (stages hstep k).n) :
      e (Sum.inr j) =
        Sum.inr ⟨(addedEquiv hstep k j).fst.val, (addedEquiv hstep k j).snd⟩ := by
    simp only [e, Embedding.coe_sumMap, Sum.map_inr, Embedding.coe_trans, Function.comp_apply]
    rfl
  refine (F.isLevelConsistent_restrict_iff hstage).mpr ?_
  refine (stages hstep k).isStage.consistent.of_embedding e ?_ ?_
  · intro j
    cases j with
    | inl j =>
      simp only [e, F, Embedding.coe_sumMap, Sum.map_inl, Embedding.refl_apply, ofStages_wall_inl,
        sum_wall_inl]
    | inr j =>
      rw [hbatch]
      simp only [F, ofStages_wall_inr, sum_wall_inr, ofFinite_wall, batch]
      exact (stages_wall_toBatch hstep j).symm
  · intro j hj
    cases j with
    | inl j =>
      exact ⟨Sum.inl j, by simp only [e, Embedding.coe_sumMap, Sum.map_inl, Embedding.refl_apply]⟩
    | inr a =>
      have ha : a.fst < k := (inr_mem_stageIndices k a).mp (hstage hj)
      refine ⟨Sum.inr ((addedEquiv hstep k).symm ⟨⟨a.fst, ha⟩, a.snd⟩), ?_⟩
      rw [hbatch, Equiv.apply_symm_apply]

/-- A successor step on correction stages yields a countable outgoing completion.
Every added wall has a pure birth logarithm and is active exactly from that order on. -/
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
    F.exists_isLevelConsistent_succ_sum_of_hasPureBirthLog
      (by simpa [Nat.add_sub_cancel] using hF.consistent) (Set.range Sum.inl)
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
          exact ⟨b, Nat.lt_succ_iff.mp hb, hlog⟩)

end TauCeti.DirectedDiagram

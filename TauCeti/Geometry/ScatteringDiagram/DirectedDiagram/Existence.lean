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
import Mathlib.Logic.Equiv.Fin.Basic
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
that order.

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

/-- Reindexing a finite summand along `Fintype.equivFin` preserves consistency. -/
private theorem isLevelConsistent_sum_equivFin {κ ιL : Type*} [Fintype κ] {k : ℕ}
    (L : DirectedDiagram (d := d) h H ιL) (E : DirectedDiagram (d := d) h H κ)
    (hE : (L.sum E).IsLevelConsistent k) :
    (L.sum (ofFinite (fun j : Fin (Fintype.card κ) =>
      E.wall ((Fintype.equivFin κ).symm j)))).IsLevelConsistent k := by
  let e := Fintype.equivFin κ
  let σ := Equiv.sumCongr (Equiv.refl ιL) e
  refine hE.of_embedding σ.toEmbedding ?_ (subset_range_of_surjective σ.surjective _)
  intro j
  cases j with
  | inl j => simp [σ, sum_wall_inl]
  | inr j =>
    have hσ : σ (Sum.inr j) = Sum.inr (e j) := by
      simp [σ, Equiv.sumCongr_apply]
    rw [Equiv.toEmbedding_apply, hσ]
    simp only [sum_wall_inr, ofFinite_wall]
    exact congrArg E.wall (e.symm_apply_apply j)

/-- Flattening `(ι ⊕ Fin n) ⊕ Fin m` onto `ι ⊕ Fin (n + m)` preserves consistency. -/
private theorem isLevelConsistent_append {n m k : ℕ}
    {f : Fin n → DirectedWall (d := d) h H} {g : Fin m → DirectedWall (d := d) h H}
    (hcons : ((D.sum (ofFinite f)).sum (ofFinite g)).IsLevelConsistent k) :
    (D.sum (ofFinite (Fin.append f g))).IsLevelConsistent k := by
  let σ : (ι ⊕ Fin n) ⊕ Fin m ≃ ι ⊕ Fin (n + m) :=
    (Equiv.sumAssoc ι (Fin n) (Fin m)).trans (Equiv.sumCongr (Equiv.refl ι) finSumFinEquiv)
  refine hcons.of_embedding σ.toEmbedding ?_ (subset_range_of_surjective σ.surjective _)
  intro j
  cases j with
  | inl j =>
    cases j with
    | inl j =>
      simp [σ, Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply, sum_wall_inl]
    | inr j =>
      simp [σ, Equiv.sumAssoc_apply_inl_inr, Equiv.sumCongr_apply, finSumFinEquiv_apply_left,
        Fin.append_left, ofFinite_wall, sum_wall_inr]
  | inr j =>
    simp [σ, Equiv.sumAssoc_apply_inr, Equiv.sumCongr_apply, finSumFinEquiv_apply_right,
      Fin.append_right, ofFinite_wall, sum_wall_inr]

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
  consistent := isLevelConsistent_append (f := S.wall) (g := c.wall) c.consistent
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

/-- Full hyperplanes and pure birth walls of order at most `k` admit a finite outgoing
correction consistent at order `k + 1`. -/
private theorem exists_succData [Module.Free ℤ Γ] {k : ℕ} (S : D.Stage k)
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    Nonempty (SuccData S) := by
  let L : DirectedDiagram (d := d) h H (ι ⊕ Fin S.n) := D.sum (ofFinite S.wall)
  obtain ⟨κ, _, F, hout, hbirth, hcons⟩ :=
    L.exists_isLevelConsistent_succ_sum_of_hasPureBirthLog S.consistent (Set.range Sum.inl)
      (by
        rintro _ ⟨i, rfl⟩
        simpa [L, sum_wall_inl] using hfull i)
      (by
        intro j hj
        cases j with
        | inl j => exact (hj ⟨j, rfl⟩).elim
        | inr j =>
          refine ⟨S.birthOrder j, S.birth_le j, ?_⟩
          simpa [L, sum_wall_inr, ofFinite_wall] using S.hasBirth j)
  let _ : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  exact ⟨{
    m := Fintype.card κ
    wall := fun j => F.wall (e.symm j)
    consistent := isLevelConsistent_sum_equivFin L F hcons
    outgoing := fun j => hout (e.symm j)
    hasBirth := fun j => hbirth (e.symm j)
  }⟩

/-- At each order, the cumulative stage and the correction that produces the next one.
The two components share one recursive choice, so the next stage is definitionally the
append of this correction. -/
private def tower [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    ∀ k, Σ S : D.Stage k, SuccData S
  | 0 => ⟨stageZero, Classical.choice (exists_succData stageZero hfull)⟩
  | k + 1 =>
    let prev := tower hfull k
    let S := prev.fst.succ prev.snd
    ⟨S, Classical.choice (exists_succData S hfull)⟩

/-- The stage at each order, obtained by iterating the central step. -/
private abbrev stages [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) : D.Stage k :=
  (tower hfull k).fst

/-- The successor correction adjoined when passing from order `k` to order `k + 1`. -/
private abbrev corr [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) : SuccData (stages hfull k) :=
  (tower hfull k).snd

/-- The number of walls adjoined through order `k` is the sum of the batch sizes. -/
private theorem stages_n_eq [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) :
    (stages hfull k).n = ∑ b : Fin k, (corr hfull b.val).m := by
  induction k with
  | zero =>
    rw [stages, tower.eq_1]
    simp [stageZero, Finset.univ_eq_empty]
  | succ k ih =>
    have hn : (stages hfull (k + 1)).n = (stages hfull k).n + (corr hfull k).m := by
      rw [stages, corr, tower.eq_2]
      rfl
    rw [hn, ih, Fin.sum_univ_castSucc]
    rfl

/-- Positions in the cumulative stage are the correction walls born before that order. -/
private def addedEquiv [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) :
    Fin (stages hfull k).n ≃ Σ b : Fin k, Fin ((corr hfull b.val).m) :=
  (finCongr (stages_n_eq hfull k)).trans finSigmaFinEquiv.symm

/-- `finSigmaFinEquiv` sends a cumulative position to its underlying index. -/
private theorem addedEquiv_coe [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) (j : Fin (stages hfull k).n) :
    (finSigmaFinEquiv (addedEquiv hfull k j) : ℕ) = j := by
  rw [addedEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply_coe]

/-- A position already present at order `k` keeps its batch coordinate at the next stage. -/
private theorem addedEquiv_castAdd [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) (i : Fin (stages hfull k).n) :
    addedEquiv hfull (k + 1) (Fin.castAdd (corr hfull k).m i) =
      ⟨(addedEquiv hfull k i).fst.castSucc, (addedEquiv hfull k i).snd⟩ := by
  apply finSigmaFinEquiv.injective
  apply Fin.ext
  -- Unfolding `tower` makes the appended length definitionally the next stage length.
  erw [addedEquiv_coe, ← addedEquiv_coe hfull k i, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  rfl

/-- A position added at the step from `k` to `k + 1` lies in batch `k`. -/
private theorem addedEquiv_natAdd [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) (i : Fin (corr hfull k).m) :
    addedEquiv hfull (k + 1) (Fin.natAdd (stages hfull k).n i) = ⟨Fin.last k, i⟩ := by
  apply finSigmaFinEquiv.injective
  apply Fin.ext
  have hnat : (Fin.natAdd (stages hfull k).n i : ℕ) = (stages hfull k).n + i := rfl
  -- Unfolding `tower` makes the appended length definitionally the next stage length.
  erw [addedEquiv_coe, finSigmaFinEquiv_apply]
  rw [hnat, stages_n_eq]
  rfl

/-- A cumulative stage wall is the wall of its birth batch. -/
private theorem stages_wall_toBatch [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    {k : ℕ} (j : Fin (stages hfull k).n) :
    (stages hfull k).wall j =
      (corr hfull (addedEquiv hfull k j).fst.val).wall (addedEquiv hfull k j).snd := by
  induction k with
  | zero => exact (Fin.cast (by dsimp [stages]; rw [tower.eq_1]; rfl) j).elim0
  | succ k ih =>
    have happ :
        (stages hfull (k + 1)).wall =
          Fin.append (stages hfull k).wall (corr hfull k).wall := rfl
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [happ, Fin.append_left, addedEquiv_castAdd]
      simpa using ih i
    · rw [happ, Fin.append_right, addedEquiv_natAdd]
      rfl

/-- The cumulative stage index is the stage of `ofStages` through that order. -/
private def indexEquiv [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) :
    ι ⊕ Fin (stages hfull k).n ≃
      stageIndices (ι := ι) (η := fun b => Fin ((corr hfull b).m)) k :=
  let η := fun b : ℕ => Fin ((corr hfull b).m)
  let p : ι ⊕ (Σ b, η b) → Prop :=
    Sum.elim (fun _ => True) (fun a => a.fst < k)
  let eLeft : ι ≃ {a : ι // p (Sum.inl a)} :=
    (Equiv.subtypeUnivEquiv fun _ => by simp [p]).symm
  let eRight : Fin (stages hfull k).n ≃ {a : Σ b, η b // p (Sum.inr a)} :=
    (addedEquiv hfull k).trans <|
      (Fin.equivSubtype.sigmaCongrLeft (β := fun x : {n : ℕ // n < k} => η x.val)).trans <|
        (Equiv.subtypeSigmaEquiv η (fun b => b < k)).symm.trans <|
          Equiv.subtypeEquivRight fun _ => by simp [p]
  ((eLeft.sumCongr eRight).trans (Equiv.subtypeSum (p := p)).symm).trans
    (Equiv.subtypeEquivRight fun j => by
      cases j with
      | inl j => simp [p, inl_mem_stageIndices]
      | inr a => simp [p, inr_mem_stageIndices])

/-- An initial wall keeps its index in the stage of the union. -/
private theorem indexEquiv_apply_inl [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) (j : ι) :
    (indexEquiv hfull k (Sum.inl j)).val = Sum.inl j := rfl

/-- An adjoined wall appears as its birth batch in the stage of the union. -/
private theorem indexEquiv_apply_inr [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) (j : Fin (stages hfull k).n) :
    (indexEquiv hfull k (Sum.inr j)).val =
      Sum.inr ⟨(addedEquiv hfull k j).fst.val, (addedEquiv hfull k j).snd⟩ := rfl

/-- The finite correction batch adjoined when passing to order `b + 1`. -/
private def batch [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (b : ℕ) : DirectedDiagram (d := d) h H (Fin ((corr hfull b).m)) :=
  ofFinite (corr hfull b).wall

/-- Each wall of batch `b` has a pure birth logarithm of order `b + 1`. -/
private theorem batch_hasBirth [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (b : ℕ) (j : Fin ((corr hfull b).m)) :
    ((batch hfull b).wall j).HasPureBirthLog (b + 1) := by
  simpa [batch, ofFinite_wall] using (corr hfull b).hasBirth j

/-- Each wall of a correction batch is outgoing. -/
private theorem batch_outgoing [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (b : ℕ) (j : Fin ((corr hfull b).m)) : ((batch hfull b).wall j).Outgoing := by
  simpa [batch, ofFinite_wall] using (corr hfull b).outgoing j

/-- Walls of batch `b` are invisible through order `b`. -/
private theorem batch_invisible [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (b : ℕ) (j : Fin ((corr hfull b).m)) :
    projection b ((batch hfull b).wall j).label = 1 :=
  (batch_hasBirth hfull b j).projection_eq_one_iff.mpr (Nat.lt_succ_self b)

/-- At order `k`, the stage of the assembled union agrees with the cumulative finite stage. -/
private theorem restrict_stage_isLevelConsistent [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) :
    ((D.ofStages (batch hfull) (batch_invisible hfull)).restrict
      (stageIndices (ι := ι) (η := fun b => Fin ((corr hfull b).m)) k)).IsLevelConsistent k := by
  let e := indexEquiv hfull k
  refine (stages hfull k).consistent.of_embedding e.toEmbedding ?_
      (subset_range_of_surjective e.surjective _)
  intro j
  cases j with
  | inl j =>
    rw [restrict_wall, Equiv.toEmbedding_apply, indexEquiv_apply_inl, ofStages_wall_inl,
      sum_wall_inl]
  | inr j =>
    rw [restrict_wall, Equiv.toEmbedding_apply, indexEquiv_apply_inr, ofStages_wall_inr, batch,
      ofFinite_wall, sum_wall_inr, ofFinite_wall]
    exact (stages_wall_toBatch hfull j).symm

/-- **Existence of an outgoing completion.** Suppose `Γ` is free over `ℤ` and each wall of `D`
has support equal to a full affine hyperplane. Then `D` admits a consistent extension that keeps
those walls and adds only countably many outgoing walls, each with a pure birth logarithm and
active exactly from that order on. -/
theorem exists_outgoingCompletion [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    ∃ (κ : Type) (_ : Countable κ) (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
      D.IsOutgoingCompletion F ∧
        ∀ j, ∃ b, (F.wall (Sum.inr j)).HasPureBirthLog b ∧
          ∀ k, Sum.inr j ∈ F.active k ↔ b ≤ k := by
  refine ⟨Σ b, Fin ((corr hfull b).m), inferInstance,
      D.ofStages (batch hfull) (batch_invisible hfull), ?_, ?_⟩
  · exact D.outgoingCompletion_of_pureBirthStages (batch_hasBirth hfull) (batch_outgoing hfull)
      (fun k => restrict_stage_isLevelConsistent hfull k)
  · intro j
    refine ⟨j.fst + 1, ?_, fun k => ?_⟩
    · rw [ofStages_wall_inr]
      exact batch_hasBirth hfull j.fst j.snd
    · rw [mem_active, ofStages_wall_inr]
      exact ((batch_hasBirth hfull j.fst j.snd).projection_eq_one_iff.not).trans Nat.not_lt

end TauCeti.DirectedDiagram

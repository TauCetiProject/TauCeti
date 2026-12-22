/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Assembly
public import Mathlib.LinearAlgebra.FreeModule.Basic

import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Algebra.Lie.Graded.Truncation
import TauCeti.Algebra.PositiveDegrees.RestrictScalars
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Step

/-!
# Existence of outgoing completions

Every directed diagram whose walls lie on full affine hyperplanes has an outgoing
completion. The completion is built order by order. Order zero is consistent because
the truncated group is trivial. At a stage consistent through order `k`, whose initial
walls are full hyperplanes and whose other walls have pure birth logarithms of order
at most `k`, the central step adjoins finitely many outgoing walls with pure birth
logarithms of order `k + 1`. The stages are nested by initial segments of a finite
index. Walls added after order `k` are invisible at that order, so the countable union
is order-finite and consistent at every order.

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

open CategoryTheory Opposite Function Set TauCeti.BCHGroup TauCeti.CompletedGroup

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

/-- Every directed diagram is consistent at order zero: the order-zero truncation is trivial. -/
theorem isLevelConsistent_zero : D.IsLevelConsistent 0 := by
  rw [isLevelConsistent_iff]
  intro x y p q
  have : Subsingleton ↑((d.bchTower (fun n => (ℒ n).restrictScalars ℚ)).obj (op 0)) := by
    rw [PositiveDegrees.bchTower_obj]
    exact (BCHGroup.log
      (L := d.truncatedLie (fun n => (ℒ n).restrictScalars ℚ) 0)).injective.subsingleton
  exact Subsingleton.elim (D.levelPathProduct 0 p) (D.levelPathProduct 0 q)

/-- Reindexing a finite summand along `Fintype.equivFin` preserves consistency. -/
private theorem isLevelConsistent_sum_equivFin {κ ιL : Type*} [Fintype κ] {k : ℕ}
    (L : DirectedDiagram (d := d) h H ιL) (E : DirectedDiagram (d := d) h H κ)
    (hE : (L.sum E).IsLevelConsistent k) :
    (L.sum (ofFinite (fun j : Fin (Fintype.card κ) =>
      E.wall ((Fintype.equivFin κ).symm j)))).IsLevelConsistent k := by
  let e := Fintype.equivFin κ
  refine hE.of_embedding (Embedding.sumMap (Embedding.refl ιL) e.toEmbedding) ?_ ?_
  · intro j
    cases j with
    | inl j => simp [sum_wall_inl, Embedding.coe_sumMap]
    | inr j =>
      simp [ofFinite_wall, sum_wall_inr, Embedding.coe_sumMap, e, Equiv.symm_apply_apply]
  · intro j _
    cases j with
    | inl j => exact ⟨Sum.inl j, by simp [Embedding.coe_sumMap]⟩
    | inr j =>
      exact ⟨Sum.inr (e.symm j), by simp [Embedding.coe_sumMap, e, Equiv.apply_symm_apply]⟩

/-- Flattening `(ι ⊕ Fin n) ⊕ Fin m` onto `ι ⊕ Fin (n + m)` preserves consistency. -/
private theorem isLevelConsistent_append {n m k : ℕ}
    {f : Fin n → DirectedWall (d := d) h H} {g : Fin m → DirectedWall (d := d) h H}
    (hcons : ((D.sum (ofFinite f)).sum (ofFinite g)).IsLevelConsistent k) :
    (D.sum (ofFinite (fun j : Fin (n + m) =>
      Sum.elim f g (finSumFinEquiv.symm j)))).IsLevelConsistent k := by
  let σ : (ι ⊕ Fin n) ⊕ Fin m ≃ ι ⊕ Fin (n + m) :=
    (Equiv.sumAssoc ι (Fin n) (Fin m)).trans (Equiv.sumCongr (Equiv.refl ι) finSumFinEquiv)
  refine hcons.of_embedding σ.toEmbedding ?_ ?_
  · intro j
    cases j with
    | inl j =>
      cases j with
      | inl j =>
        simp [σ, Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply, sum_wall_inl]
      | inr j =>
        simp [σ, Equiv.sumAssoc_apply_inl_inr, Equiv.sumCongr_apply,
          finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd, ofFinite_wall,
          sum_wall_inr]
    | inr j =>
      simp [σ, Equiv.sumAssoc_apply_inr, Equiv.sumCongr_apply, finSumFinEquiv_apply_right,
        finSumFinEquiv_symm_apply_natAdd, ofFinite_wall, sum_wall_inr]
  · intro j _
    exact ⟨σ.symm j, σ.apply_symm_apply j⟩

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
  consistent := by
    refine D.isLevelConsistent_zero.of_embedding Embedding.inl ?_ ?_
    · intro j
      simp [sum_wall_inl]
    · intro j _
      cases j with
      | inl j => exact ⟨j, rfl⟩
      | inr j => exact j.elim0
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
  wall j := Sum.elim S.wall c.wall (finSumFinEquiv.symm j)
  consistent := by
    exact isLevelConsistent_append (f := S.wall) (g := c.wall) c.consistent
  outgoing j := by
    rcases h : finSumFinEquiv.symm j with j | j
    · simpa [h] using S.outgoing j
    · simpa [h] using c.outgoing j
  birthOrder j := Sum.elim S.birthOrder (fun _ => k + 1) (finSumFinEquiv.symm j)
  birth_le j := by
    rcases h : finSumFinEquiv.symm j with j | j
    · simpa [h] using Nat.le_succ_of_le (S.birth_le j)
    · simp
  hasBirth j := by
    rcases h : finSumFinEquiv.symm j with j | j
    · simpa [h] using S.hasBirth j
    · simpa [h] using c.hasBirth j

/-- Old walls occupy the initial segment of the next stage. -/
private theorem Stage.succ_wall_castAdd {k : ℕ} (S : D.Stage k) (c : SuccData S) (j : Fin S.n) :
    (S.succ c).wall (Fin.castAdd c.m j) = S.wall j := by
  simp [Stage.succ, finSumFinEquiv_symm_apply_castAdd]

/-- Birth orders of old walls are unchanged by the next stage. -/
private theorem Stage.succ_birth_castAdd {k : ℕ} (S : D.Stage k) (c : SuccData S)
    (j : Fin S.n) : (S.succ c).birthOrder (Fin.castAdd c.m j) = S.birthOrder j := by
  simp [Stage.succ, finSumFinEquiv_symm_apply_castAdd]

/-- Walls added at the next stage have birth order `k + 1`. -/
private theorem Stage.succ_birth_natAdd {k : ℕ} (S : D.Stage k) (c : SuccData S) (j : Fin c.m) :
    (S.succ c).birthOrder (Fin.natAdd S.n j) = k + 1 := by
  simp [Stage.succ, finSumFinEquiv_symm_apply_natAdd]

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

/-- The stage at each order, obtained by iterating the central step. -/
private def stages [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    ∀ k, D.Stage k
  | 0 => stageZero
  | k + 1 =>
    (stages hfull k).succ (Classical.choice (exists_succData (stages hfull k) hfull))

/-- Unfold one inductive step of `stages`. -/
private theorem stages_succ_eq [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) :
    stages hfull (k + 1) =
      (stages hfull k).succ (Classical.choice (exists_succData (stages hfull k) hfull)) := rfl

/-- Later stages adjoin at least the walls of earlier stages. -/
private theorem stages_n_le [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    {k m : ℕ} (hkm : k ≤ m) : (stages hfull k).n ≤ (stages hfull m).n := by
  induction hkm with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (Nat.le_add_right _ _)

/-- A wall present at order `k` keeps its data at every later stage. -/
private theorem stages_wall_castLE [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    {k m : ℕ} (hkm : k ≤ m) (j : Fin (stages hfull k).n) :
    (stages hfull m).wall (j.castLE (stages_n_le hfull hkm)) = (stages hfull k).wall j := by
  induction hkm with
  | refl => simp [Fin.castLE_refl]
  | @step m hkm ih =>
    let c := Classical.choice (exists_succData (stages hfull m) hfull)
    have hEq : j.castLE (stages_n_le hfull (Nat.le_succ_of_le hkm)) =
        Fin.castAdd c.m (j.castLE (stages_n_le hfull hkm)) := by
      apply Fin.ext
      simp
    rw [hEq]
    exact (Stage.succ_wall_castAdd (stages hfull m) c _).trans ih

/-- Birth orders of walls already present are stable at later stages. -/
private theorem stages_birth_castLE [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    {k m : ℕ} (hkm : k ≤ m) (j : Fin (stages hfull k).n) :
    (stages hfull m).birthOrder (j.castLE (stages_n_le hfull hkm)) =
      (stages hfull k).birthOrder j := by
  induction hkm with
  | refl => simp [Fin.castLE_refl]
  | @step m hkm ih =>
    let c := Classical.choice (exists_succData (stages hfull m) hfull)
    have hEq : j.castLE (stages_n_le hfull (Nat.le_succ_of_le hkm)) =
        Fin.castAdd c.m (j.castLE (stages_n_le hfull hkm)) := by
      apply Fin.ext
      simp
    rw [hEq]
    exact (Stage.succ_birth_castAdd (stages hfull m) c _).trans ih

/-- A position first appearing at the step from `k` to `k + 1` has birth order `k + 1`. -/
private theorem stages_birth_of_ge [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    {k j : ℕ} (hge : (stages hfull k).n ≤ j) (hlt : j < (stages hfull (k + 1)).n) :
    (stages hfull (k + 1)).birthOrder ⟨j, hlt⟩ = k + 1 := by
  let c := Classical.choice (exists_succData (stages hfull k) hfull)
  have hlt' : j - (stages hfull k).n < c.m := by
    have hn : (stages hfull (k + 1)).n = (stages hfull k).n + c.m := rfl
    omega
  have hEq : (⟨j, hlt⟩ : Fin (stages hfull (k + 1)).n) =
      Fin.natAdd (stages hfull k).n ⟨j - (stages hfull k).n, hlt'⟩ := by
    apply Fin.ext
    rw [Fin.val_natAdd]
    exact (Nat.add_sub_of_le hge).symm
  rw [hEq]
  exact Stage.succ_birth_natAdd (stages hfull k) c _

/-- Indices of walls that appear at some finite stage. -/
private def AddedIndex [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :=
  {j : ℕ // ∃ k, j < (stages hfull k).n}

/-- The first stage at which an added index is present. -/
private def addedBirth [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (j : AddedIndex hfull) : ℕ :=
  Nat.find j.property

/-- An added index lies in the stage that first contains it. -/
private theorem addedBirth_lt [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (j : AddedIndex hfull) : j.val < (stages hfull (addedBirth hfull j)).n := by
  simpa [addedBirth] using Nat.find_spec j.property

/-- Every added index appears only after the empty order-zero stage. -/
private theorem addedBirth_pos [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (j : AddedIndex hfull) : 0 < addedBirth hfull j := by
  refine Nat.pos_of_ne_zero ?_
  intro h0
  have hlt := addedBirth_lt hfull j
  rw [h0] at hlt
  have hn : (stages hfull 0).n = 0 := rfl
  exact absurd (hn ▸ hlt) (Nat.not_lt_zero _)

/-- The wall carried by an added index, read at the first stage where it appears. -/
private def addedWall [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (j : AddedIndex hfull) : DirectedWall (d := d) h H :=
  (stages hfull (addedBirth hfull j)).wall ⟨j.val, Nat.find_spec j.property⟩

/-- An added wall equals the stage wall at every later stage that contains it. -/
private theorem addedWall_eq_stage [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    {k : ℕ} (j : Fin (stages hfull k).n) :
    addedWall hfull ⟨j.val, ⟨k, j.isLt⟩⟩ = (stages hfull k).wall j := by
  let A : AddedIndex hfull := ⟨j.val, ⟨k, j.isLt⟩⟩
  have hle : addedBirth hfull A ≤ k := Nat.find_min' A.property j.isLt
  have hspec : j.val < (stages hfull (addedBirth hfull A)).n := Nat.find_spec A.property
  have hwall := stages_wall_castLE hfull hle ⟨j.val, hspec⟩
  have hId : (⟨j.val, hspec⟩ : Fin _).castLE (stages_n_le hfull hle) = j := by
    apply Fin.ext
    simp
  simpa [addedWall, hId] using hwall.symm

/-- Each added wall has a pure birth logarithm of its first stage. -/
private theorem added_hasBirth [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (j : AddedIndex hfull) :
    (addedWall hfull j).HasPureBirthLog (addedBirth hfull j) := by
  let b := addedBirth hfull j
  have hb : 0 < b := addedBirth_pos hfull j
  let k := b - 1
  have hk : k + 1 = b := Nat.succ_pred_eq_of_pos hb
  have hge : (stages hfull k).n ≤ j.val := by
    by_contra hlt
    have hlt' : j.val < (stages hfull k).n := Nat.lt_of_not_ge hlt
    have hle : b ≤ k := Nat.find_min' j.property hlt'
    omega
  have hlt : j.val < (stages hfull (k + 1)).n := by
    rw [hk]
    simpa [addedBirth, b] using Nat.find_spec j.property
  have hbirth : (stages hfull (k + 1)).birthOrder ⟨j.val, hlt⟩ = k + 1 :=
    stages_birth_of_ge hfull hge hlt
  have hwall := addedWall_eq_stage hfull ⟨j.val, hlt⟩
  have hidx : (⟨j.val, ⟨k + 1, hlt⟩⟩ : AddedIndex hfull) = j := Subtype.ext rfl
  rw [hidx] at hwall
  let W := (stages hfull (k + 1)).wall ⟨j.val, hlt⟩
  have hW : W.HasPureBirthLog b := by
    have hlog : W.HasPureBirthLog ((stages hfull (k + 1)).birthOrder ⟨j.val, hlt⟩) :=
      (stages hfull (k + 1)).hasBirth ⟨j.val, hlt⟩
    rw [hbirth, hk] at hlog
    exact hlog
  exact hwall.symm ▸ hW

/-- Each added wall is outgoing. -/
private theorem added_outgoing [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (j : AddedIndex hfull) : (addedWall hfull j).Outgoing := by
  simpa [addedWall] using
    (stages hfull (addedBirth hfull j)).outgoing ⟨j.val, Nat.find_spec j.property⟩

/-- Only finitely many added walls are active at a fixed order. -/
private theorem added_active_finite [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) :
    (Function.mulSupport fun j : AddedIndex hfull =>
      projection k (addedWall hfull j).label).Finite := by
  let n := (stages hfull k).n
  refine (Set.finite_range (fun i : Fin n =>
      (⟨i.val, ⟨k, i.isLt⟩⟩ : AddedIndex hfull))).subset ?_
  intro j hj
  have hne : projection k (addedWall hfull j).label ≠ 1 :=
    (Function.mem_mulSupport).mp hj
  have hb : addedBirth hfull j ≤ k :=
    Nat.le_of_not_gt ((added_hasBirth hfull j).projection_eq_one_iff.not.mp hne)
  have hlt : j.val < n :=
    Nat.lt_of_lt_of_le (Nat.find_spec j.property) (stages_n_le hfull hb)
  exact ⟨⟨j.val, hlt⟩, Subtype.ext rfl⟩

/-- The initial walls together with the added walls are order-finite. -/
private theorem completion_finite_active [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    HasFiniteSupport fun j : ι ⊕ AddedIndex hfull =>
      (Sum.elim D.wall (addedWall hfull) j).label := by
  intro k
  refine Set.finite_preimage_inl_and_inr.mp ⟨?_, ?_⟩
  · have hpre :
        Sum.inl ⁻¹' (Function.mulSupport fun j : ι ⊕ AddedIndex hfull =>
          projection k (Sum.elim D.wall (addedWall hfull) j).label) =
        Function.mulSupport fun j => projection k (D.wall j).label := by
      ext j
      simp [Function.mem_mulSupport]
    simpa [hpre] using D.finite_active k
  · have hinr :
        Sum.inr ⁻¹' (Function.mulSupport fun j : ι ⊕ AddedIndex hfull =>
          projection k (Sum.elim D.wall (addedWall hfull) j).label) =
        Function.mulSupport fun j => projection k (addedWall hfull j).label := by
      ext j
      simp [Function.mem_mulSupport, Sum.elim_inr]
    simpa [hinr] using added_active_finite hfull k

/-- The outgoing completion: the initial diagram plus every wall from the stages. -/
private def completion [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    DirectedDiagram (d := d) h H (ι ⊕ AddedIndex hfull) where
  wall := Sum.elim D.wall (addedWall hfull)
  finite_active := completion_finite_active hfull

/-- At order `k`, the completion agrees with the finite stage on every active wall. -/
private theorem completion_isLevelConsistent [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (k : ℕ) : (completion hfull).IsLevelConsistent k := by
  let n := (stages hfull k).n
  let e : ι ⊕ Fin n ↪ ι ⊕ AddedIndex hfull :=
    Embedding.sumMap (Embedding.refl ι)
      ⟨fun j => ⟨j.val, ⟨k, j.isLt⟩⟩, fun a b hab => Fin.ext (congrArg Subtype.val hab)⟩
  refine (stages hfull k).consistent.of_embedding e ?_ ?_
  · intro j
    cases j with
    | inl j => simp [completion, e, Embedding.coe_sumMap]
    | inr j =>
      have hE : e (Sum.inr j) = Sum.inr ⟨j.val, ⟨k, j.isLt⟩⟩ := by
        simp only [e, Embedding.coe_sumMap, Sum.map, Sum.elim_inr, Function.comp_apply]
        exact congrArg Sum.inr (Subtype.ext rfl)
      simp only [completion, hE, sum_wall_inr, ofFinite_wall]
      exact addedWall_eq_stage hfull j
  · intro j hj
    cases j with
    | inl j => exact ⟨Sum.inl j, rfl⟩
    | inr j =>
      have hne : projection k (addedWall hfull j).label ≠ 1 := by
        simpa [completion, mem_active] using hj
      have hb : addedBirth hfull j ≤ k :=
        Nat.le_of_not_gt ((added_hasBirth hfull j).projection_eq_one_iff.not.mp hne)
      have hlt : j.val < n :=
        Nat.lt_of_lt_of_le (Nat.find_spec j.property) (stages_n_le hfull hb)
      exact ⟨Sum.inr ⟨j.val, hlt⟩, by
        simp only [e, Embedding.coe_sumMap, Sum.map, Sum.elim_inr, Function.comp_apply]
        exact congrArg Sum.inr (Subtype.ext rfl)⟩

/-- The staged union is an outgoing completion of `D`. -/
private theorem completion_isOutgoingCompletion [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    D.IsOutgoingCompletion (completion hfull) where
  wall_inl _ := rfl
  outgoing j := added_outgoing hfull j
  consistent := (isConsistent_iff (D := completion hfull)).mpr
    (completion_isLevelConsistent hfull)

/-- An added wall is active at order `k` exactly from its birth order onward. -/
private theorem added_active_iff [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b})
    (j : AddedIndex hfull) (k : ℕ) :
    Sum.inr j ∈ (completion hfull).active k ↔ addedBirth hfull j ≤ k := by
  simp only [mem_active, completion]
  exact ((added_hasBirth hfull j).projection_eq_one_iff.not).trans Nat.not_lt

/-- **Existence of an outgoing completion.** A directed diagram whose walls are full affine
hyperplanes admits a consistent extension that keeps those walls and adds only countably many
outgoing walls, each with a pure birth logarithm and active exactly from that order on. -/
theorem exists_outgoingCompletion [Module.Free ℤ Γ]
    (hfull : ∀ j, ∃ b : ℝ, (D.wall j).support = {v | h.realCharacter (D.wall j).normal v = b}) :
    ∃ (κ : Type) (_ : Countable κ) (F : DirectedDiagram (d := d) h H (ι ⊕ κ)),
      D.IsOutgoingCompletion F ∧
        ∀ j, ∃ b, (F.wall (Sum.inr j)).HasPureBirthLog b ∧
          ∀ k, Sum.inr j ∈ F.active k ↔ b ≤ k := by
  refine ⟨AddedIndex hfull, ?_, completion hfull, completion_isOutgoingCompletion hfull, ?_⟩
  · unfold AddedIndex
    infer_instance
  · intro j
    exact ⟨addedBirth hfull j, added_hasBirth hfull j, added_active_iff hfull j⟩

end TauCeti.DirectedDiagram

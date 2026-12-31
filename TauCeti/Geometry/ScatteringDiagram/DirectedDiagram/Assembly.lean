/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Restriction
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.PureBirth

/-!
# Assembly of directed scattering diagrams

Adjoin successive batches of walls to an order-finite initial diagram. At any
cutoff only the batches scheduled through that cutoff can contribute. The indexed union
therefore remains order-finite, and its consistency can be checked on the bounded
stages. This applies to outgoing corrections with pure birth logarithms, including
corrections to a diagram with infinitely many initial walls.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Assembly.lean` and
`Correction/Limit.lean` in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The induction by cutoff follows T. Mandel, *Scattering diagrams, theta functions,
and refined tropical curve counts*, [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5),
Theorem 2.6, and Gross–Hacking–Keel–Kontsevich, *Canonical bases for cluster algebras*,
[arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2), Appendix C.1.
-/

public section

noncomputable section

open Set TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

variable {Γ Λ R V L : Type*}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  {ι κ : Type*} (D : DirectedDiagram (d := d) h H ι)

/-- A consistent extension retaining each indexed wall of the initial diagram
and adding only outgoing walls. -/
structure IsOutgoingCompletion (F : DirectedDiagram (d := d) h H (ι ⊕ κ)) : Prop where
  /-- The initial family appears with all its original wall data. -/
  wall_inl (j : ι) : F.wall (.inl j) = D.wall j
  /-- The added walls are outgoing. -/
  outgoing (j : κ) : (F.wall (.inr j)).Outgoing
  /-- Path products in the extension depend only on endpoints at every order. -/
  consistent : F.IsConsistent

variable {D} in
/-- A consistent diagram, with no walls added, is an outgoing completion of itself. -/
theorem IsConsistent.isOutgoingCompletion_sum [IsEmpty κ] (hD : D.IsConsistent)
    (E : DirectedDiagram (d := d) h H κ) : D.IsOutgoingCompletion (D.sum E) where
  wall_inl := sum_wall_inl D E
  outgoing := isEmptyElim
  consistent := (isConsistent_iff _).mpr fun k =>
    (D.isConsistent_iff.mp hD k).sum (Set.eq_empty_of_isEmpty _)

section Assembly

variable {η : ℕ → Type*} (C : ∀ b, DirectedDiagram (d := d) h H (η b))
  (hinvisible : ∀ b j, projection b ((C b).wall j).label = 1)

include hinvisible in
private theorem batch_lt_of_mem_active {b k : ℕ} {j : η b} (hj : j ∈ (C b).active k) :
    b < k :=
  lt_of_not_ge fun hkb => ((C b).mem_active b j).mp ((C b).active_mono hkb hj) (hinvisible b j)

/-- Adjoin to the initial diagram all batches of walls, where batch `b` first
contributes at order `b + 1` or later. Each occurrence keeps its original index
within its batch. -/
def ofStages : DirectedDiagram (d := d) h H (ι ⊕ Σ b, η b) where
  wall := Sum.elim D.wall (fun j => (C j.1).wall j.2)
  finite_active k := by
    have hfinite : (⋃ b ∈ Iio k, (fun j : η b => (Sum.inr ⟨b, j⟩ : ι ⊕ Σ b, η b)) ''
        (C b).active k).Finite :=
      (finite_Iio k).biUnion fun b _ => (Set.toFinite ((C b).active k)).image _
    refine (((Set.toFinite (D.active k)).image Sum.inl).union hfinite).subset ?_
    -- The finiteness field measures the multiplicative support of the projected labels.
    rintro (j | ⟨b, j⟩) hj
    · simp only [Function.mem_mulSupport, Sum.elim_inl] at hj
      exact Or.inl (mem_image_of_mem Sum.inl ((D.mem_active k j).mpr hj))
    · simp only [Function.mem_mulSupport, Sum.elim_inr] at hj
      have ha := ((C b).mem_active k j).mpr hj
      exact Or.inr (mem_iUnion₂.mpr
        ⟨b, batch_lt_of_mem_active C hinvisible ha, mem_image_of_mem _ ha⟩)

/-- The union preserves each initial wall. -/
@[simp]
theorem ofStages_wall_inl (j : ι) : (D.ofStages C hinvisible).wall (.inl j) = D.wall j := (rfl)

/-- The union preserves every wall in every correction batch. -/
@[simp]
theorem ofStages_wall_inr (b : ℕ) (j : η b) :
    (D.ofStages C hinvisible).wall (.inr ⟨b, j⟩) = (C b).wall j := (rfl)

/-- The indices present through order `k`: all initial walls and the batches
scheduled to contribute from order `k` or earlier. -/
def stageIndices (k : ℕ) : Set (ι ⊕ Σ b, η b) :=
  {j | Sum.elim (fun _ => True) (fun a : Σ b, η b => a.1 < k) j}

/-- Each stage retains the entire initial diagram. -/
@[simp]
theorem inl_mem_stageIndices (k : ℕ) (j : ι) : Sum.inl j ∈ stageIndices (η := η) k :=
  trivial

/-- A correction occurs in a stage exactly when its batch is scheduled within the cutoff. -/
@[simp]
theorem inr_mem_stageIndices (k : ℕ) (a : Σ b, η b) :
    (Sum.inr a : ι ⊕ Σ b, η b) ∈ stageIndices k ↔ a.1 < k := (Iff.rfl)

/-- Every later stage retains the indices of every earlier stage. -/
theorem stageIndices_mono : Monotone (stageIndices (ι := ι) (η := η)) := by
  intro k m hkm j hj
  rcases j with j | a
  · exact inl_mem_stageIndices m j
  · exact (inr_mem_stageIndices m a).mpr (((inr_mem_stageIndices k a).mp hj).trans_le hkm)

/-- At cutoff `k` every active wall lies in the stage through any order `m ≥ k`. -/
theorem active_ofStages_subset_stageIndices {k m : ℕ} (hkm : k ≤ m) :
    (D.ofStages C hinvisible).active k ⊆ stageIndices m := by
  refine Set.Subset.trans ?_ (stageIndices_mono hkm)
  rintro (j | ⟨b, j⟩) hj
  · simp
  · have ha : j ∈ (C b).active k := by
      simpa only [mem_active, ofStages_wall_inr] using hj
    simp only [inr_mem_stageIndices]
    exact batch_lt_of_mem_active C hinvisible ha

/-- The indexed union is consistent exactly when each correction stage is
consistent at its own order. -/
theorem isConsistent_ofStages_iff :
    (D.ofStages C hinvisible).IsConsistent ↔
      ∀ k, ((D.ofStages C hinvisible).restrict (stageIndices k)).IsLevelConsistent k :=
  (D.ofStages C hinvisible).isConsistent_iff_forall_restrict
    (fun k => D.active_ofStages_subset_stageIndices C hinvisible (le_refl k))

end Assembly

variable {η : ℕ → Type*}
  {C : ∀ b, DirectedDiagram (d := d) h H (η b)}

/-- Consistent successive correction stages give an outgoing completion when the walls in
batch `b` are outgoing and invisible at cutoff `b`. -/
theorem outgoingCompletion_of_stages
    (hinvisible : ∀ b j, projection b ((C b).wall j).label = 1)
    (hout : ∀ b j, ((C b).wall j).Outgoing)
    (hstage : ∀ k,
      ((D.ofStages C hinvisible).restrict (stageIndices k)).IsLevelConsistent k) :
    D.IsOutgoingCompletion (D.ofStages C hinvisible) where
  wall_inl := by simp
  outgoing := by
    rintro ⟨b, j⟩
    simpa only [ofStages_wall_inr] using hout b j
  consistent := (D.isConsistent_ofStages_iff C hinvisible).mpr hstage

/-- Outgoing batches with pure birth logarithms of order `b + 1` give an outgoing
completion when every correction stage is consistent at its own cutoff. -/
theorem outgoingCompletion_of_pureBirthStages
    (hbirth : ∀ b j, ((C b).wall j).HasPureBirthLog (b + 1))
    (hout : ∀ b j, ((C b).wall j).Outgoing) :
    let hinvisible := fun b j => (hbirth b j).projection_eq_one_iff.mpr (Nat.lt_succ_self b)
    (∀ k, ((D.ofStages C hinvisible).restrict (stageIndices k)).IsLevelConsistent k) →
      D.IsOutgoingCompletion (D.ofStages C hinvisible) :=
  D.outgoingCompletion_of_stages _ hout

end TauCeti.DirectedDiagram

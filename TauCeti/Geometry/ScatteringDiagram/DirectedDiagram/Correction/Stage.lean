/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Basic
public import TauCeti.Geometry.ScatteringDiagram.DirectedWall.PureBirth
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Correction.Step
import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Equivalence.Basic

/-!
# Correction stages of directed scattering diagrams

An outgoing completion of a directed diagram `D` is built one order at a time. For `k ≥ 1`, a
correction stage of index `k` over `D` is a diagram which retains the walls of `D`, is consistent
at order `k - 1`, and whose other walls are outgoing with pure birth logarithms of orders below
`k`. The first stage is `D` itself. When the walls of `D` are full affine hyperplanes, the central
step `DirectedDiagram.exists_isLevelConsistent_succ_sum_of_hasPureBirthLog` turns each stage into
the next one by adjoining finitely many walls.

## Main definitions and results

* `DirectedDiagram.IsCorrectionStage`: the predicate on extensions of `D`.
* `DirectedDiagram.isCorrectionStage_one`: `D` with no added walls is a stage of index `1`.
* `DirectedDiagram.IsCorrectionStage.exists_succ`: a stage of index `k + 1` over a diagram of full
  affine hyperplanes extends by finitely many walls of birth order `k + 1` to a stage of index
  `k + 2`.

## Attribution

The stage induction follows `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Limit.lean`
in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors.
The order-by-order construction is that of M. Gross, P. Hacking, S. Keel, M. Kontsevich,
*Canonical bases for cluster algebras*, [arXiv:1411.1394v2](https://arxiv.org/abs/1411.1394v2),
Construction C.1.
-/

public section

open Set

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

/-- For `k ≥ 1`, a correction stage of index `k` over `D` is a diagram which retains each indexed
wall of `D`, is consistent at order `k - 1`, and whose added walls are outgoing with pure birth
logarithms of orders below `k`. -/
structure IsCorrectionStage (k : ℕ) (F : DirectedDiagram (d := d) h H (ι ⊕ κ)) : Prop where
  /-- The initial family appears with all its original wall data. -/
  wall_inl (j : ι) : F.wall (.inl j) = D.wall j
  /-- The stage is consistent at order `k - 1`. -/
  consistent : F.IsLevelConsistent (k - 1)
  /-- The added walls are outgoing. -/
  outgoing (j : κ) : (F.wall (.inr j)).Outgoing
  /-- Each added wall has a pure birth logarithm of order below `k`. -/
  hasPureBirthLog (j : κ) : ∃ b < k, (F.wall (.inr j)).HasPureBirthLog b

/-- A directed diagram with an empty family of added walls is a correction stage of index `1`. -/
@[simp]
theorem isCorrectionStage_one [IsEmpty κ] (E : DirectedDiagram (d := d) h H κ) :
    D.IsCorrectionStage 1 (D.sum E) where
  wall_inl := sum_wall_inl D E
  consistent := isLevelConsistent_zero _
  outgoing := isEmptyElim
  hasPureBirthLog := isEmptyElim

variable {D}

/-- **The central step on correction stages.** Over a diagram whose walls are full affine
hyperplanes, a correction stage of index `k + 1` extends to one of index `k + 2` by adjoining
finitely many walls with pure birth logarithms of order `k + 1`. -/
theorem IsCorrectionStage.exists_succ [Module.Free ℤ Γ] {k : ℕ}
    {F : DirectedDiagram (d := d) h H (ι ⊕ κ)} (hF : D.IsCorrectionStage (k + 1) F)
    (hfull : ∀ j, (D.wall j).IsFullHyperplane) :
    ∃ (n : ℕ) (G : DirectedDiagram (d := d) h H (ι ⊕ (κ ⊕ Fin n))),
      D.IsCorrectionStage (k + 2) G ∧
        (∀ j, G.wall (.inr (.inl j)) = F.wall (.inr j)) ∧
          ∀ j, (G.wall (.inr (.inr j))).HasPureBirthLog (k + 1) := by
  obtain ⟨μ, _, E, hout, hbirth, hE⟩ :=
    F.exists_isLevelConsistent_succ_sum_of_hasPureBirthLog hF.consistent (range Sum.inl)
      (by
        rintro _ ⟨j, rfl⟩
        simpa only [hF.wall_inl] using hfull j)
      (by
        rintro (j | j) hj
        · exact absurd ⟨j, rfl⟩ hj
        · obtain ⟨b, hb, hlog⟩ := hF.hasPureBirthLog j
          exact ⟨b, Nat.lt_succ_iff.mp hb, hlog⟩)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin μ
  -- Reassociate the indices of `F.sum E` and enumerate the new walls.
  let σ : ι ⊕ (κ ⊕ Fin n) ≃ (ι ⊕ κ) ⊕ μ :=
    (Equiv.sumAssoc ι κ (Fin n)).symm.trans (Equiv.sumCongr (Equiv.refl _) e.symm)
  let G : DirectedDiagram (d := d) h H (ι ⊕ (κ ⊕ Fin n)) := (F.sum E).reindex σ.toEmbedding
  have hG (j) : G.wall j = (F.sum E).wall (σ j) := (F.sum E).reindex_wall σ.toEmbedding j
  have hold (j : κ) : G.wall (.inr (.inl j)) = F.wall (.inr j) :=
    (hG _).trans (sum_wall_inl F E (.inr j))
  have hnew (j : Fin n) : G.wall (.inr (.inr j)) = E.wall (e.symm j) :=
    (hG _).trans (sum_wall_inr F E _)
  refine ⟨n, G, ⟨fun j => (hG _).trans ((sum_wall_inl F E (.inl j)).trans (hF.wall_inl j)),
    ((Refinement.ofEquiv σ hG).isLevelConsistent_iff _).mp hE, ?_, ?_⟩, hold,
    fun j => (hnew j).symm ▸ hbirth _⟩
  · rintro (j | j)
    exacts [(hold j).symm ▸ hF.outgoing j, (hnew j).symm ▸ hout _]
  · rintro (j | j)
    · obtain ⟨b, hb, hlog⟩ := hF.hasPureBirthLog j
      exact ⟨b, hb.trans (Nat.lt_succ_self _), (hold j).symm ▸ hlog⟩
    · exact ⟨k + 1, Nat.lt_succ_self _, (hnew j).symm ▸ hbirth _⟩

end TauCeti.DirectedDiagram

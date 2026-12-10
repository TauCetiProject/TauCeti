/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Obstruction
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Restriction
import TauCeti.Geometry.ScatteringDiagram.Path.CentralDifference.BCH

/-!
# Transport under central corrections of directed scattering diagrams

Retain all walls active at order `k`. At order `k + 1` the deleted walls have
central labels, and their signed logarithms add along any path admissible for the full
diagram. Consistency at the new order is equivalent to these crossing sums cancelling
the loop obstructions of the retained diagram.

Adapted from `Mei/Geometry/ScatteringDiagram/DirectedDiagram/Correction/Transport.lean`
in [yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0, original copyright 2026 Mei
contributors, original author Codex). See also T. Mandel, *Scattering diagrams, theta
functions, and refined tropical curve counts*, [arXiv:1503.06183v5](https://arxiv.org/abs/1503.06183v5),
proof of Theorem 2.6.
-/

public section

noncomputable section

open Multiplicative Set TauCeti.BCHGroup TauCeti.CompletedGroup

namespace TauCeti.DirectedDiagram

universe u

variable {Γ : Type} {Λ R V ι : Type*} {L : Type u}
  [AddCommGroup Γ] [DecidableEq Γ] [AddCommGroup Λ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
  [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  {i : Λ →+ V} {h : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
  (D : DirectedDiagram (d := d) h H ι)
  {k : ℕ} {s : Set ι} (hs : D.active k ⊆ s)

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))
local notation "Lₖ₊₁" => (PositiveDegrees.truncatedLie d ℒℚ (k + 1))
local notation "K" => LieHom.ker (PositiveDegrees.truncationMap d ℒℚ (Nat.le_succ k))
local notation "levelNormal" => (fun j : DirectedDiagram.active D (k + 1) =>
  Toric.IsIntegralLattice.realCharacter h (DirectedWall.normal (DirectedDiagram.wall D j)))
local notation "levelLabel" => (fun j : DirectedDiagram.active D (k + 1) =>
  (projection (k + 1) (DirectedWall.label (DirectedDiagram.wall D j)) : BCHGroup Lₖ₊₁))

include hs in
private theorem projection_eq_one_of_notMem (j : D.active (k + 1)) (hj : j.val ∉ s) :
    projection k (D.wall j).label = 1 := by
  by_contra hn
  exact hj (hs ((D.mem_active k j.val).mpr hn))

private def correctionWallLog (j : D.active (k + 1)) : K :=
  ⟨(Subtype.val ⁻¹' s)ᶜ.indicator (log (L := Lₖ₊₁) ∘ levelLabel) j, by
    by_cases hj : j.val ∈ s
    · rw [indicator_of_notMem (show j ∉ (Subtype.val ⁻¹' s)ᶜ from not_not_intro hj)]
      exact zero_mem _
    · rw [indicator_of_mem (show j ∈ (Subtype.val ⁻¹' s)ᶜ from hj)]
      apply (mem_ker_truncationMap_iff d ℒℚ (Nat.le_succ k)).mp
      apply MonoidHom.mem_ker.mpr
      exact (map_projection k (k + 1) (Nat.le_succ k) (D.wall j).label).trans
        (D.projection_eq_one_of_notMem hs j hj)⟩

@[simp]
private theorem coe_correctionWallLog (j : D.active (k + 1)) :
    (D.correctionWallLog hs j : Lₖ₊₁) =
      (Subtype.val ⁻¹' s)ᶜ.indicator (log (L := Lₖ₊₁) ∘ levelLabel) j := (rfl)

variable {x y : WallComplement (D.levelSupport (k + 1))}

/-- Sum the signed logarithms of the walls outside the retained set along a path. The sum
lies in the successive Lie truncation kernel because each omitted label is invisible at order
`k`. Simultaneous crossings and repeated visits retain their multiplicities. -/
def correctionCrossingSum (p : AdmissiblePLPath x y) : K :=
  p.wallCrossingSum levelNormal (D.correctionWallLog hs)

/-- In the ambient Lie truncation, correction transport uses the original wall logarithms
outside the retained set and zero coefficients on it. -/
@[simp]
theorem coe_correctionCrossingSum (p : AdmissiblePLPath x y) :
    (D.correctionCrossingSum hs p : Lₖ₊₁) =
      p.wallCrossingSum (E := Lₖ₊₁) levelNormal
        ((Subtype.val ⁻¹' s)ᶜ.indicator (log (L := Lₖ₊₁) ∘ levelLabel)) := by
  simpa only [correctionCrossingSum, LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype,
    coe_correctionWallLog] using
    AddMonoidHom.map_wallCrossingSum (K).toSubmodule.subtype.toAddMonoidHom p levelNormal
      (D.correctionWallLog hs)

/-- The empty path has zero correction sum. -/
@[simp]
theorem correctionCrossingSum_nil :
    D.correctionCrossingSum hs (Quiver.Path.nil : AdmissiblePLPath x x) = 0 := by
  simp [correctionCrossingSum]

/-- Concatenation adds the correction sums of the two paths. -/
@[simp]
theorem correctionCrossingSum_comp {z : WallComplement (D.levelSupport (k + 1))}
    (p : AdmissiblePLPath x y) (q : AdmissiblePLPath y z) :
    D.correctionCrossingSum hs (p.comp q) =
      D.correctionCrossingSum hs p + D.correctionCrossingSum hs q := by
  simp [correctionCrossingSum]

/-- Reversing a path negates its correction sum. -/
@[simp]
theorem correctionCrossingSum_reverse (p : AdmissiblePLPath x y) :
    D.correctionCrossingSum hs p.reverse = -D.correctionCrossingSum hs p := by
  exact p.wallCrossingSum_reverse levelNormal (D.correctionWallLog hs)
    (fun j => (D.wall j).direction_support.symm.le)

/-- At the next order, adjoining the omitted walls multiplies retained transport by the
exponential of their signed logarithmic crossing sum. -/
theorem levelPathProduct_eq_exp_correctionCrossingSum_mul_restrict (p : AdmissiblePLPath x y) :
    (D.levelPathProduct (k + 1) p : BCHGroup Lₖ₊₁) =
      exp (D.correctionCrossingSum hs p : Lₖ₊₁) *
        -- Select BCH multiplication by typing the retained tower component as a BCH value.
        (show BCHGroup Lₖ₊₁ from
          (D.restrict s).levelPathProduct (k + 1) ((D.restrictLevelPath s (k + 1)).mapPath p)) := by
  let t : Set (D.active (k + 1)) := Subtype.val ⁻¹' s
  let F (j : D.active (k + 1)) := D.wall j
  let full : D.active (k + 1) → BCHGroup Lₖ₊₁ := levelLabel
  let retained := subsetLabel F t (k + 1)
  have hkeep (j : D.active (k + 1)) (hj : j.val ∈ s) : retained j = full j :=
    subsetLabel_of_mem F (k + 1) (show j ∈ t from hj)
  have hdrop (j : D.active (k + 1)) (hj : j.val ∉ s) : retained j = 1 :=
    subsetLabel_of_notMem F (k + 1) (show j ∉ t from hj)
  have hfull (j j' : D.active (k + 1))
      (he : affineSpan ℝ (F j).support = affineSpan ℝ (F j').support) :
      Commute (full j) (full j') :=
    D.commute_projection_of_affineSpan_eq (k + 1) j j' he
  have hcomm := commute_subsetLabel F t (k + 1)
  let π := BCHGroup.map (d.truncationMap ℒℚ (Nat.le_succ k))
  have hproject (j : D.active (k + 1)) : π (full j) = π (retained j) := by
    by_cases hj : j.val ∈ s
    · rw [hkeep j hj]
    · rw [hdrop j hj, map_one]
      change BCHGroup.map (d.truncationMap ℒℚ (Nat.le_succ k)) (full j) = 1
      rw [← truncationMap_eq_map_rat]
      exact (truncationMap_projection d ℒℚ (Nat.le_succ k) (D.wall j).label).trans
        (D.projection_eq_one_of_notMem hs j hj)
  have hdiff := p.ofAdd_log_wallPathProduct_div_of_map_eq
    (d.truncationMap ℒℚ (Nat.le_succ k)) (d.ker_truncationMap_succ_le_center ℒℚ k)
    levelNormal full retained hfull hcomm
    (fun e => by
      change π (TauCeti.WallComplement.segmentPathProduct levelNormal full hfull e) =
        π (TauCeti.WallComplement.segmentPathProduct levelNormal retained hcomm e)
      simp only [TauCeti.WallComplement.map_segmentPathProduct, hproject])
  have hcoeff (j : D.active (k + 1)) :
      log (full j) - log (retained j) =
        tᶜ.indicator (log (L := Lₖ₊₁) ∘ levelLabel) j := by
    by_cases hj : j.val ∈ s
    · rw [hkeep j hj, sub_self, indicator_of_notMem (show j ∉ tᶜ from not_not_intro hj)]
    · rw [hdrop j hj, log_one, sub_zero, indicator_of_mem (show j ∈ tᶜ from hj)]
      rfl
  simp only [hcoeff] at hdiff
  have htransport : (D.levelPathProduct (k + 1) p : BCHGroup Lₖ₊₁) =
      p.wallPathProduct levelNormal full hfull :=
    D.levelPathProduct_def (k + 1) p
  rw [coe_correctionCrossingSum, Quiver.Path.wallCrossingSum_eq_toAdd_wallPathProduct,
    htransport,
    D.levelPathProduct_restrict_eq_wallPathProduct s (k + 1) retained hcomm hkeep hdrop]
  have hquot := congrArg (fun g : Multiplicative Lₖ₊₁ => exp g.toAdd) hdiff
  simp only [toAdd_ofAdd, exp_log] at hquot
  exact (div_eq_iff_eq_mul (G := BCHGroup Lₖ₊₁)).mp hquot

/-- The change in the logarithm of path transport is the signed sum of the added wall
logarithms, even when the retained labels are noncommutative. -/
theorem log_levelPathProduct_eq_correctionCrossingSum_add_restrict (p : AdmissiblePLPath x y) :
    log (L := Lₖ₊₁) (D.levelPathProduct (k + 1) p) = (D.correctionCrossingSum hs p : Lₖ₊₁) +
      log (L := Lₖ₊₁) ((D.restrict s).levelPathProduct (k + 1)
        ((D.restrictLevelPath s (k + 1)).mapPath p)) := by
  have hcentral : log (exp (D.correctionCrossingSum hs p : Lₖ₊₁)) ∈
      LieAlgebra.center ℚ Lₖ₊₁ := by
    rw [log_exp]
    exact d.ker_truncationMap_succ_le_center ℒℚ k (D.correctionCrossingSum hs p).property
  rw [D.levelPathProduct_eq_exp_correctionCrossingSum_mul_restrict hs p,
    log_mul_of_log_mem_center hcentral, log_exp]

/-- The loop obstruction of the full diagram is the sum of the corrections and the obstruction
of the retained diagram, in the same successive truncation kernel. -/
theorem loopObstruction_eq_correctionCrossingSum_add_restrict (hk : D.IsLevelConsistent k)
    (p : AdmissiblePLPath x x) :
    D.loopObstruction hk p = D.correctionCrossingSum hs p +
      (D.restrict s).loopObstruction ((D.isLevelConsistent_restrict_iff hs).mpr hk)
        ((D.restrictLevelPath s (k + 1)).mapPath p) := by
  apply Subtype.ext
  simpa only [coe_loopObstruction, LieSubmodule.coe_add] using
    D.log_levelPathProduct_eq_correctionCrossingSum_add_restrict hs p

/-- Consistency at the next order holds exactly when the corrections cancel the retained
obstruction on each loop admissible for the corrected diagram. -/
theorem isLevelConsistent_succ_iff_correctionCrossingSum_eq_neg (hk : D.IsLevelConsistent k) :
    D.IsLevelConsistent (k + 1) ↔
      ∀ (x : WallComplement (D.levelSupport (k + 1))) (p : AdmissiblePLPath x x),
        D.correctionCrossingSum hs p =
          -(D.restrict s).loopObstruction ((D.isLevelConsistent_restrict_iff hs).mpr hk)
            ((D.restrictLevelPath s (k + 1)).mapPath p) := by
  simp only [isLevelConsistent_iff_levelPathProduct_eq_one, ← D.loopObstruction_eq_zero_iff hk,
    D.loopObstruction_eq_correctionCrossingSum_add_restrict hs hk, add_eq_zero_iff_eq_neg]

end TauCeti.DirectedDiagram

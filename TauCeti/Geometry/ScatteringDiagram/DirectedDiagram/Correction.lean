/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Obstruction
public import TauCeti.Geometry.ScatteringDiagram.DirectedDiagram.Restriction
import TauCeti.Geometry.ScatteringDiagram.Path.CentralDifference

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

open Classical in
private def correctionWallLog (j : D.active (k + 1)) : K :=
  ⟨if j.val ∈ s then 0 else log (levelLabel j), by
    split_ifs with hj
    · exact zero_mem _
    · apply (mem_ker_truncationMap_iff d ℒℚ (Nat.le_succ k)).mp
      apply MonoidHom.mem_ker.mpr
      refine (map_projection k (k + 1) (Nat.le_succ k) (D.wall j).label).trans ?_
      by_contra hn
      exact hj (hs ((D.mem_active k j.val).mpr hn))⟩

variable {x y : WallComplement (D.levelSupport (k + 1))}

/-- Sum the signed logarithms of the walls outside the retained set along a path. The sum
lies in the successive Lie truncation kernel because each omitted label is invisible at order
`k`. Simultaneous crossings and repeated visits retain their multiplicities. -/
def correctionCrossingSum (p : AdmissiblePLPath x y) : K :=
  p.wallCrossingSum levelNormal (D.correctionWallLog hs)

open Classical in
/-- In the ambient Lie truncation, correction transport uses the original wall logarithms
outside the retained set and zero coefficients on it. -/
@[simp]
theorem coe_correctionCrossingSum (p : AdmissiblePLPath x y) :
    (D.correctionCrossingSum hs p : Lₖ₊₁) =
      p.wallCrossingSum (E := Lₖ₊₁) levelNormal
        (fun j => if j.val ∈ s then 0 else log (levelLabel j)) :=
  AddMonoidHom.map_wallCrossingSum (K).toSubmodule.subtype.toAddMonoidHom p levelNormal _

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
    D.levelPathProduct (k + 1) p =
      Mul.mul (α := BCHGroup Lₖ₊₁) (exp (D.correctionCrossingSum hs p : Lₖ₊₁))
        ((D.restrict s).levelPathProduct (k + 1) ((D.restrictLevelPath s (k + 1)).mapPath p)) := by
  classical
  let retained (j : D.active (k + 1)) : BCHGroup Lₖ₊₁ := if j.val ∈ s then levelLabel j else 1
  have hkeep (j : D.active (k + 1)) (hj : j.val ∈ s) : retained j = levelLabel j := ite_eq_left hj
  have hdrop (j : D.active (k + 1)) (hj : j.val ∉ s) : retained j = 1 := ite_eq_right hj
  have hcomm (a b : D.active (k + 1))
      (hab : affineSpan ℝ (D.levelSupport (k + 1) a) = affineSpan ℝ (D.levelSupport (k + 1) b)) :
      Commute (retained a) (retained b) := by
    by_cases ha : a.val ∈ s
    · by_cases hb : b.val ∈ s
      · rw [hkeep a ha, hkeep b hb]
        exact D.commute_projection_of_affineSpan_eq (k + 1) a b hab
      · rw [hdrop b hb]
        exact Commute.one_right _
    · rw [hdrop a ha]
      exact Commute.one_left _
  rw [levelPathProduct_def,
    D.levelPathProduct_restrict_eq_wallPathProduct s (k + 1) retained hcomm hkeep hdrop]
  -- Exponentiation is multiplicative on the additive copy of the central Lie kernel.
  let f : Multiplicative K →* BCHGroup Lₖ₊₁ :=
    { toFun := fun a => exp (a.toAdd : Lₖ₊₁)
      map_one' := exp_zero
      map_mul' := fun a b => exp_add_of_lie_eq_zero
        ((LieModule.mem_maxTrivSubmodule ℚ Lₖ₊₁ Lₖ₊₁ (b.toAdd : Lₖ₊₁)).mp
          (d.ker_truncationMap_succ_le_center ℒℚ k b.toAdd.property) a.toAdd) }
  have hcentral (a : K) (g : BCHGroup Lₖ₊₁) : Commute (f (Multiplicative.ofAdd a)) g := by
    have hz := (LieModule.mem_maxTrivSubmodule ℚ Lₖ₊₁ Lₖ₊₁ (a : Lₖ₊₁)).mp
      (d.ker_truncationMap_succ_le_center ℒℚ k a.property) (log g)
    simpa only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, exp_log] using
      (commute_exp_of_lie_eq_zero hz).symm
  have hf (a : Multiplicative K) : f a = exp (a.toAdd : Lₖ₊₁) := (rfl)
  have hfactor (j : D.active (k + 1)) :
      levelLabel j = f (Multiplicative.ofAdd (D.correctionWallLog hs j)) * retained j := by
    have he : f (Multiplicative.ofAdd (D.correctionWallLog hs j)) =
        exp (if j.val ∈ s then 0 else log (levelLabel j) : Lₖ₊₁) := (rfl)
    by_cases hj : j.val ∈ s
    · rw [he, ite_eq_left hj, exp_zero, one_mul]
      exact (hkeep j hj).symm
    · rw [he, ite_eq_right hj, hdrop j hj, mul_one]
      exact (exp_log (levelLabel j)).symm
  -- The group at this tower component is the concrete BCH group of the Lie truncation.
  simpa only [correctionCrossingSum, Quiver.Path.wallCrossingSum_eq_toAdd_wallPathProduct,
    Function.comp_def, hf] using!
    p.wallPathProduct_eq_map_mul_of_eq_mul (G := BCHGroup Lₖ₊₁) (ν := levelNormal)
      (ha := D.commute_projection_of_affineSpan_eq (k + 1)) (hb := hcomm)
      (hc := fun _ _ _ => Commute.all _ _) f
      (fun a b => hcentral (D.correctionWallLog hs a) (retained b)) hfactor

/-- The change in the logarithm of path transport is the signed sum of the added wall
logarithms, even when the retained labels are noncommutative. -/
theorem log_levelPathProduct_eq_correctionCrossingSum_add_restrict (p : AdmissiblePLPath x y) :
    log (L := Lₖ₊₁) (D.levelPathProduct (k + 1) p) = (D.correctionCrossingSum hs p : Lₖ₊₁) +
      log (L := Lₖ₊₁) ((D.restrict s).levelPathProduct (k + 1)
        ((D.restrictLevelPath s (k + 1)).mapPath p)) := by
  let a := D.correctionCrossingSum hs p
  let b : BCHGroup Lₖ₊₁ :=
    (D.restrict s).levelPathProduct (k + 1) ((D.restrictLevelPath s (k + 1)).mapPath p)
  have hz := (LieModule.mem_maxTrivSubmodule ℚ Lₖ₊₁ Lₖ₊₁ (a : Lₖ₊₁)).mp
    (d.ker_truncationMap_succ_le_center ℒℚ k a.property) (log b)
  have hlie : ⁅(a : Lₖ₊₁), log b⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
  calc
    _ = log (exp (a : Lₖ₊₁) * b) :=
      congrArg (log (L := Lₖ₊₁)) (D.levelPathProduct_eq_exp_correctionCrossingSum_mul_restrict hs p)
    _ = (a : Lₖ₊₁) + log b := by rw [log_mul, log_exp, bch_eq_add_of_lie_eq_zero hlie]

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

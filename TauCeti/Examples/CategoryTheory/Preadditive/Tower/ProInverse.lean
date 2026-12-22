/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Tower.ProInverse
public import TauCeti.Examples.CategoryTheory.Preadditive.Tower.Lim

/-!
# Cofinal subsequences of towers of abelian groups

Passing to a cofinal subsequence does not change `lim` and `lim¹`
(`TauCeti.CategoryTheory.Preadditive.Tower.ProInverse`):

* the shifted tower `n ↦ F_{n + 1}` of any tower of abelian groups has the same `lim` and `lim¹`;
* the tower `ℤ ← ℤ ← ⋯` with transitions multiplication by `p²`, the even terms of the tower with
  transitions multiplication by a prime `p`, has `lim¹ ≅ ℤ_[p] ⧸ ℤ`, which is not zero.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

namespace TowerProInverseExamples

/-- The shifted tower `n ↦ F_{n + 1}` has the same `lim`. -/
noncomputable example (F : ModuleTower.{0} ℤ) :
    ((add_left_mono (a := (1 : ℕ))).functor.op ⋙ F).towerLim ≅ F.towerLim :=
  F.towerLimSubsequenceIso (add_left_mono (a := (1 : ℕ))) Nat.le_succ

/-- The shifted tower `n ↦ F_{n + 1}` has the same `lim¹`. -/
noncomputable example (F : ModuleTower.{0} ℤ) :
    ((add_left_mono (a := (1 : ℕ))).functor.op ⋙ F).towerLimOne ≅ F.towerLimOne :=
  F.towerLimOneSubsequenceIso (add_left_mono (a := (1 : ℕ))) Nat.le_succ

variable (p : ℕ) [Fact p.Prime]

/-- The even terms of the tower `ℤ ← ℤ ← ⋯` with transitions multiplication by a prime `p`, a
tower with transitions multiplication by `p²`, have `lim¹ ≅ ℤ_[p] ⧸ ℤ`. -/
noncomputable def towerLimOneEvenMultiplicationTowerIso :
    ((mul_right_mono (a := (2 : ℕ))).functor.op ⋙
      ModuleTower.multiplicationTower (p : ℤ)).towerLimOne ≅
      ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) :=
  (ModuleTower.multiplicationTower (p : ℤ)).towerLimOneSubsequenceIso
    (mul_right_mono (a := (2 : ℕ))) (fun n ↦ Nat.le_mul_of_pos_left n two_pos) ≪≫
    TowerLimExamples.towerLimOneMultiplicationTowerIso p

/-- The even terms of the tower with transitions multiplication by a prime `p` have `lim¹ ≠ 0`. -/
theorem not_isZero_towerLimOne_evenMultiplicationTower :
    ¬IsZero ((mul_right_mono (a := (2 : ℕ))).functor.op ⋙
      ModuleTower.multiplicationTower (p : ℤ)).towerLimOne := fun h ↦
  TowerLimExamples.not_isZero_towerLimOne_multiplicationTower p <|
    h.of_iso ((ModuleTower.multiplicationTower (p : ℤ)).towerLimOneSubsequenceIso
      (mul_right_mono (a := (2 : ℕ))) (fun n ↦ Nat.le_mul_of_pos_left n two_pos)).symm

end TowerProInverseExamples

end TauCeti

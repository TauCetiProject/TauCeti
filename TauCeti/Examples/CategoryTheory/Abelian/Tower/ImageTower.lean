/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.CategoryTheory.Abelian.Tower.ImageTower

/-!
# Checks: the outer terms of Boardman's sequence for two kinds of towers

For a tower `A` of abelian groups, Boardman's sequence
`0 ⟶ lim¹_s Q^s ⟶ lim¹_s A^s ⟶ lim_s RQ^s ⟶ 0` has all three terms zero

* for the constant tower `ℤ ← ℤ ← ⋯` with identity transitions, where `Im^r A^s = ℤ`, `Q^s ≅ ℤ` and
  `RQ^s = 0`;
* for a tower that is zero from some index on, where every image tower is pro-zero.

Abelian groups form a replete category, so if the transitions `Q^{s+1} ⟶ Q^s` are surjective, every
projection `lim_s Q^s ⟶ Q^s` is surjective (`TauCeti.IsReplete.epi_π_app`).
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.Examples.BoardmanTowers

/-- The constant tower `ℤ ← ℤ ← ⋯` with identity transitions. -/
noncomputable abbrev constTower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  (Functor.const ℕᵒᵖ).obj (ModuleCat.of ℤ ℤ)

theorem isIso_constTower_map (n : ℕ) : IsIso (constTower.map (homOfLE (Nat.le_succ n)).op) := by
  dsimp
  infer_instance

/-- For the constant tower on `ℤ`, all three terms of Boardman's sequence vanish. -/
theorem boardman_constTower :
    IsZero constTower.boardmanQ.towerLimOne ∧ IsZero constTower.towerLimOne ∧
      IsZero constTower.boardmanRQ.towerLim :=
  ⟨Functor.isZero_towerLimOne_boardmanQ_of_isSplitEpi fun n ↦
      have := isIso_constTower_map n
      inferInstance,
    Functor.isZero_towerLimOne_const _,
    Functor.isZero_towerLim_boardmanRQ_of_epi fun n ↦
      have := isIso_constTower_map n
      inferInstance⟩

/-- For a tower of abelian groups that is zero from some index `s₀` on, all three terms of
Boardman's sequence vanish: the tower is pro-zero. -/
theorem boardman_of_isZero (A : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ) (s₀ : ℕ)
    (h : ∀ s, s₀ ≤ s → IsZero (A.obj (op s))) :
    IsZero A.boardmanQ.towerLimOne ∧ IsZero A.towerLimOne ∧ IsZero A.boardmanRQ.towerLim := by
  have hA : A.IsProZero := (Functor.isProZero_iff_forall_exists_le A).2 fun n ↦
    ⟨max n s₀, le_max_left _ _, (h _ (le_max_right _ _)).eq_of_src _ _⟩
  exact ⟨hA.isZero_towerLimOne_boardmanQ, hA.isZero_towerLimOne, hA.isZero_towerLim_boardmanRQ⟩

/-- If the transitions `Q^{s+1} ⟶ Q^s` of a tower of abelian groups are epimorphisms, so is every
projection `lim_s Q^s ⟶ Q^s`. -/
example (A : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (hQ : ∀ s, Epi (A.boardmanQ.map (homOfLE (Nat.le_succ s)).op)) (s : ℕ) :
    Epi (A.boardmanQ.towerLimCone.π.app (op s)) :=
  TauCeti.IsReplete.epi_π_app hQ A.boardmanQ.isLimitTowerLimCone s

end TauCeti.Examples.BoardmanTowers

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.CategoryTheory.Filtration.TowerLimOne.SixTerm
public import TauCeti.Examples.CategoryTheory.Filtration.Decreasing

/-!
# Checks: completeness through `lim¹` on `ℤ`

Countable products of abelian groups are exact, so a decreasing filtration of an abelian group is
complete exactly when it is separated and its steps `F^n` (`n : ℕ`) have `lim¹ = 0`
(`CategoryTheory.FilteredObject.isComplete_iff_isSeparated_and_isZero_towerLimOne`).

* The `ℓ`-adic filtration of `ℤ`, for `ℓ ≥ 2`, is separated and not complete, so its steps
  `ℓ^n ℤ` have `lim¹ ≠ 0`.
* The constant filtration `F^p = ℤ` has `lim¹ = 0`, its transitions being isomorphisms, and it is
  not complete, since it is not separated: separation cannot be dropped from the converse.
-/

public section

open CategoryTheory Limits Opposite FilteredObject

namespace TauCeti.Examples.DecreasingFiltration

/-- The steps `ℓ^n ℤ` of the `ℓ`-adic filtration of `ℤ`, for `ℓ ≥ 2`, have `lim¹ ≠ 0`: the
filtration is separated and not complete. -/
theorem not_isZero_towerLimOne_stepTower_adicFiltration {ℓ : ℤ} (hℓ : 2 ≤ ℓ) :
    ¬ IsZero (adicFiltration (Ideal.span {ℓ}) ℤ).stepTower.towerLimOne := fun h ↦
  not_isComplete_adicFiltration hℓ <|
    isComplete_of_isSeparated_of_isZero_towerLimOne (isSeparated_adicFiltration (by omega)) h

/-- The constant filtration `F^p = ℤ` of `ℤ` has `lim¹ = 0` on its steps: every transition is an
isomorphism. -/
theorem isZero_towerLimOne_stepTower_const_top :
    IsZero (ofSubmodules (fun _ : ℤᵒᵖ ↦ (⊤ : Submodule ℤ ℤ))
      fun _ _ _ ↦ le_rfl).stepTower.towerLimOne := by
  set F := ofSubmodules (fun _ : ℤᵒᵖ ↦ (⊤ : Submodule ℤ ℤ)) fun _ _ _ ↦ le_rfl
  have hι (n : ℕ) : IsIso (F.stepTowerι n) := by
    have h : IsIso (F.stepι (op (n : ℤ))) := by
      rw [← step_eq_top_iff, step_ofSubmodules, map_top]
    exact (F.stepTowerι_eq n).symm ▸ h
  refine Functor.isZero_towerLimOne_of_isSplitEpi fun n ↦ ?_
  have := hι n
  have := hι (n + 1)
  have : IsIso (F.stepTower.map (homOfLE (Nat.le_add_right n 1)).op ≫ F.stepTowerι n) := by
    rw [stepTower_map_stepTowerι]
    infer_instance
  have := IsIso.of_isIso_comp_right (F.stepTower.map (homOfLE (Nat.le_add_right n 1)).op)
    (F.stepTowerι n)
  infer_instance

/-- The constant filtration `F^p = ℤ` of `ℤ` is not complete, although its steps have
`lim¹ = 0`: it is not separated. -/
theorem not_isComplete_const_top :
    ¬ (ofSubmodules (fun _ : ℤᵒᵖ ↦ (⊤ : Submodule ℤ ℤ)) fun _ _ _ ↦ le_rfl).IsComplete :=
  fun h ↦ not_isSeparated_const_top h.isSeparated

end TauCeti.Examples.DecreasingFiltration

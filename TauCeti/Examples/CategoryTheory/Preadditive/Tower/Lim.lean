/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Padic
public import TauCeti.Algebra.Category.ModuleCat.Tower.TowerLim

/-!
# `lim` and `lim¹` of three towers of abelian groups

We compute the categorical `lim` and `lim¹` of `TauCeti.CategoryTheory.Preadditive.Tower.Lim` for
three towers in `ModuleCat ℤ`:

* the constant tower on `A` with identity transitions has `lim ≅ A` and `lim¹ = 0`;
* the tower `ℤ ← ℤ ← ⋯` with transitions multiplication by a prime `p` has `lim = 0` and
  `lim¹ ≅ ℤ_[p] ⧸ ℤ`, which is not zero;
* the tower `ℤ/ℓ ← ℤ/ℓ ← ⋯` with zero transitions is pro-zero, so `lim = lim¹ = 0`.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

namespace TowerLimExamples

/-- The constant tower on a module `A` has `lim ≅ A`. -/
example (A : ModuleCat.{0} ℤ) : Nonempty (((Functor.const ℕᵒᵖ).obj A).towerLim ≅ A) :=
  ⟨Functor.towerLimConstIso A⟩

/-- The constant tower on a module `A` has `lim¹ = 0`. -/
example (A : ModuleCat.{0} ℤ) : IsZero ((Functor.const ℕᵒᵖ).obj A).towerLimOne :=
  Functor.isZero_towerLimOne_const A

variable (p : ℕ) [Fact p.Prime]

/-- The tower `ℤ ← ℤ ← ⋯` with transitions multiplication by a prime `p` has `lim = 0`. -/
theorem isZero_towerLim_multiplicationTower :
    IsZero (ModuleTower.multiplicationTower (p : ℤ)).towerLim := by
  have hp : ¬IsUnit (p : ℤ) := fun h ↦
    (Fact.out : p.Prime).one_lt.ne' (by simpa using Int.isUnit_iff_natAbs_eq.1 h)
  have : Subsingleton (ModuleTower.multiplicationTower (p : ℤ)).lim := by
    rw [ModuleTower.lim_multiplicationTower_eq_bot hp]
    infer_instance
  exact IsZero.of_iso (ModuleCat.isZero_of_subsingleton _) (ModuleTower.towerLimIso _)

/-- The tower `ℤ ← ℤ ← ⋯` with transitions multiplication by a prime `p` has
`lim¹ ≅ ℤ_[p] ⧸ ℤ`. -/
noncomputable def towerLimOneMultiplicationTowerIso :
    (ModuleTower.multiplicationTower (p : ℤ)).towerLimOne ≅
      ModuleCat.of ℤ (ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range) :=
  ModuleTower.towerLimOneIso _ ≪≫
    (ModuleTower.limOneMultiplicationTowerEquiv p).toIntLinearEquiv.toModuleIso

/-- The tower `ℤ ← ℤ ← ⋯` with transitions multiplication by a prime `p` has `lim¹ ≠ 0`. -/
theorem not_isZero_towerLimOne_multiplicationTower :
    ¬IsZero (ModuleTower.multiplicationTower (p : ℤ)).towerLimOne := fun h ↦
  not_subsingleton (ModuleTower.multiplicationTower (p : ℤ)).limOne <|
    ModuleCat.subsingleton_of_isZero (h.of_iso (ModuleTower.towerLimOneIso _).symm)

variable (ℓ : ℕ)

/-- The tower `ℤ/ℓ ← ℤ/ℓ ← ⋯` with zero transitions. -/
noncomputable abbrev zeroTower : ModuleTower.{0} ℤ :=
  Functor.ofOpSequence (X := fun _ ↦ ModuleCat.of ℤ (ZMod ℓ)) fun _ ↦ 0

/-- The tower `ℤ/ℓ` with zero transitions is pro-zero. -/
theorem isProZero_zeroTower : (zeroTower ℓ).IsProZero :=
  (Functor.isProZero_iff _).2 fun j ↦
    ⟨op (j.unop + 1), (homOfLE (Nat.le_succ j.unop)).op, Functor.ofOpSequence_map_homOfLE_succ _ _⟩

/-- The tower `ℤ/ℓ` with zero transitions has `lim = 0`. -/
example : IsZero (zeroTower ℓ).towerLim :=
  (isProZero_zeroTower ℓ).isZero_towerLim

/-- The tower `ℤ/ℓ` with zero transitions has `lim¹ = 0`, although its transitions are not
surjective when `ℓ ≠ 1`. -/
example : IsZero (zeroTower ℓ).towerLimOne :=
  (isProZero_zeroTower ℓ).isZero_towerLimOne

end TowerLimExamples

end TauCeti

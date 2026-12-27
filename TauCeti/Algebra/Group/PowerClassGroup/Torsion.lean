/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom

/-!
# Power classes modulo torsion

Counting power classes in the torsion-free quotient of a commutative group measures the
contribution of the non-torsion part. The count takes values in `ℕ∞` so that infinite
quotients exceed every finite bound.
-/

public section

open CommGroup (torsion)

namespace TauCeti

variable (A : Type*) [CommGroup A]

/-- The number of `n`-th power classes after removing the torsion of `A`. -/
noncomputable def powerClassCardModTorsion (n : ℕ) : ℕ∞ :=
  ENat.card (powerClassQuotient (A ⧸ torsion A) n)

theorem powerClassCardModTorsion_def (n : ℕ) :
    powerClassCardModTorsion A n = ENat.card (powerClassQuotient (A ⧸ torsion A) n) :=
  (rfl)

variable {A} {B : Type*} [CommGroup B]

/-- An isomorphism preserves the count of power classes modulo torsion. -/
theorem _root_.MulEquiv.powerClassCardModTorsion_congr (e : A ≃* B) (n : ℕ) :
    powerClassCardModTorsion A n = powerClassCardModTorsion B n := by
  simp only [powerClassCardModTorsion_def, powerClassQuotient, powerSubgroup_eq_range_powMonoidHom]
  exact ENat.card_congr (QuotientGroup.congrRangePowMonoidHom
    (QuotientGroup.congr _ _ e e.map_torsion) n).toEquiv

end TauCeti

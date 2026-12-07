/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import Mathlib.LinearAlgebra.RootSystem.Base

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.LinearAlgebra.RootSystem.Base.PairingInvariance
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Balanced.Finite
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
import TauCeti.LinearAlgebra.RootSystem.BaseChange.Restrict.Basic

/-!
# Bases of integral root data

Mathlib's `RootPairing.nonempty_base` gives a base of a finite reduced crystallographic root system
over a field of characteristic zero. This file deduces that every finite reduced integral root
datum has a base. The roots and coroots need not span the lattices.

## Main results

* `RootPairing.nonempty_base_int`: a finite reduced integral root datum has a base.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1, no. 5.
-/

public section

namespace RootPairing

/-- **A finite reduced integral root datum has a base.** The roots and coroots need not span the
lattices. -/
theorem nonempty_base_int {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ Y]
    [Finite ι] (P : RootPairing ι ℤ X Y) [P.IsReduced] : Nonempty P.Base := by
  have : Module.IsReflexive ℤ Y := .of_isPerfPair P.toLinearMap.flip
  have : Module.Free ℤ Y := inferInstance
  have : (P.baseChange ℚ).IsReduced := P.isReduced_baseChange_of_charZero ℚ
  -- The rational root and coroot spans carry a root system on the same root indices.
  obtain ⟨b⟩ := ((P.baseChange ℚ).restrictScalars' ℚ).nonempty_base
  exact ⟨b.mapOfPairingIn (.refl ι) fun i j ↦ by
    rw [restrictScalars'_pairingIn, baseChange_pairingIn, Equiv.refl_apply, Equiv.refl_apply]⟩

end RootPairing

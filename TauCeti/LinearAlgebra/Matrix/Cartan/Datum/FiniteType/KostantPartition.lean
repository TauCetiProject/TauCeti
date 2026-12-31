/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.DegreeWeight
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.Basic
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Basic

import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.FiniteType.FundamentalDomain

/-!
# The Kostant partition function of a Cartan datum of finite type

The Kostant partition function of the root pairing of a Cartan datum of finite type is nonzero
exactly on the cone `Q⁺` of nonnegative combinations `∑ᵢ γᵢ αᵢ` of the simple roots of the datum.

## Main results

* `TauCeti.CartanDatum.IsFiniteType.kostantPartition_ne_zero_iff_exists_degreeWeight_eq`: the
  support of the Kostant partition function.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, §24.1.
-/

public section

namespace TauCeti.CartanDatum.IsFiniteType

variable {ι X Y : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [AddCommGroup Y]
  {D : CartanDatum ι X Y} (hD : D.IsFiniteType)

/-- **The support of the Kostant partition function is `Q⁺`**: the partition function of the root
pairing of the datum is nonzero at `ξ` exactly when `ξ = ∑ᵢ γᵢ αᵢ` for natural numbers `γᵢ`. -/
theorem kostantPartition_ne_zero_iff_exists_degreeWeight_eq {ξ : X} :
    kostantPartition hD.toRootPairing hD.base ξ ≠ 0 ↔ ∃ γ : ι →₀ ℕ, D.degreeWeight γ = ξ := by
  rw [hD.toRootPairing.kostantPartition_ne_zero_iff, ← hD.closure_range_root_eq_posRootCone,
    D.mem_closure_range_root_iff]

end TauCeti.CartanDatum.IsFiniteType

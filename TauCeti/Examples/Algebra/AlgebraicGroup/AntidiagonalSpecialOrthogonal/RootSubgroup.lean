/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.RootSubgroup

/-!
# Examples of root subgroups of `SO_l^J`

The root matrices of `TauCeti.AntidiagonalSpecialOrthogonal.rootMatrix` for `l = 4` and the pair
`(0, 1)`, the root `ε₁ - ε₂`, are `I + a(E₀₁ - E₂₃)`, and they lie in `SO_4^J`.
-/

public section

open Matrix

namespace TauCeti.AntidiagonalSpecialOrthogonal

variable {A : Type*} [CommRing A]

/-- The root index `(0, 1)` of `SO_4^J`, of the root `ε₁ - ε₂`. -/
def rootSubgroupIndexFour : RootSubgroupIndex 4 :=
  ⟨0, 1, by decide, by decide, by decide, by decide⟩

/-- For `l = 4`, the root matrix of `(0, 1)` is `I + a(E₀₁ - E₂₃)`. -/
example (a : A) :
    rootMatrix rootSubgroupIndexFour a = 1 + a • (single 0 1 1 - single 2 3 1) := by
  rw [rootMatrix_def, rootNilpotent_def]
  congr

/-- The root matrix of `(0, 1)` lies in `SO_4^J`. -/
example (a : A) :
    rootHom rootSubgroupIndexFour A (Multiplicative.ofAdd a) ∈ pointsSubgroup 4 A :=
  rootHom_mem_pointsSubgroup _ _

end TauCeti.AntidiagonalSpecialOrthogonal

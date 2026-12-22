/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic

/-!
# The lattices of a Cartan datum are torsion-free

The pairing of a `TauCeti.CartanDatum` is perfect, so each of its lattices `X` and `Y` embeds in the
`ℤ`-dual of the other and is torsion-free. No finiteness is assumed.

## Main results

* `TauCeti.CartanDatum.isTorsionFree_left`, `TauCeti.CartanDatum.isTorsionFree_right`: `X` and `Y`
  are torsion-free.
-/

public section

namespace TauCeti.CartanDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)

include D

/-- The weight lattice `X` of a Cartan datum is torsion-free. -/
theorem isTorsionFree_left : Module.IsTorsionFree ℤ X :=
  (LinearMap.IsPerfPair.bijective_left D.pairing).1.moduleIsTorsionFree _ (map_zsmul _)

/-- The coweight lattice `Y` of a Cartan datum is torsion-free. -/
theorem isTorsionFree_right : Module.IsTorsionFree ℤ Y :=
  (LinearMap.IsPerfPair.bijective_right D.pairing).1.moduleIsTorsionFree _ (map_zsmul _)

end TauCeti.CartanDatum

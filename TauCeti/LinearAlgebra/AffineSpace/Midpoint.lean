/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Midpoints of unordered pairs

Symmetry lets the affine midpoint descend to an unordered pair of points, as used for
the midpoint subdivision of a graph embedded in an affine space.
-/

public section

namespace Sym2

variable (R : Type*) {V P : Type*} [Ring R] [Invertible (2 : R)]
  [AddCommGroup V] [Module R V] [AddTorsor V P]

/-- The midpoint of an unordered pair of points in an affine space. -/
def midpoint : Sym2 P → P :=
  Sym2.lift ⟨_root_.midpoint R, midpoint_comm⟩

/-- The midpoint of a pair given by its two endpoints. -/
@[simp]
theorem midpoint_mk (x y : P) : midpoint R s(x, y) = _root_.midpoint R x y :=
  (rfl)

end Sym2

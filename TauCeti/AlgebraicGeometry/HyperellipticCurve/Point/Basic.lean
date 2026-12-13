/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Model
import Mathlib.Tactic.Ring

/-!
# Affine points on a hyperelliptic model

For a Weierstrass `Model` over a commutative ring, `Model.AffinePoint` consists of the
solutions of `y² + h(x) y = f(x)`. The map `Model.AffinePoint.involution` fixes the
x-coordinate (`Model.AffinePoint.involution_x`) and sends `y` to `-h(x) - y`
(`Model.AffinePoint.involution_y`). Applying it twice gives back the original point
(`Model.AffinePoint.involution_involution`), so the map is involutive
(`Model.AffinePoint.involution_involutive`).
-/

public section

namespace TauCeti.HyperellipticCurve.Model

variable {R : Type*} [CommRing R] {g : ℕ}

/-- An affine point of `W` is a pair of coordinates satisfying `y² + h(x) y = f(x)`. -/
@[ext]
structure AffinePoint (W : Model R g) where
  /-- The `x`-coordinate. -/
  x : R
  /-- The `y`-coordinate. -/
  y : R
  /-- The Weierstrass equation at `(x, y)`. -/
  equation : y ^ 2 + W.h.eval x * y = W.f.eval x

namespace AffinePoint

variable {W : Model R g}

/-- The hyperelliptic involution sends the affine point `(x, y)` to `(x, -h(x) - y)`. -/
def involution (P : W.AffinePoint) : W.AffinePoint where
  x := P.x
  y := -W.h.eval P.x - P.y
  equation := Eq.trans (by ring1) P.equation

/-- The hyperelliptic involution fixes the `x`-coordinate. -/
@[simp] theorem involution_x (P : W.AffinePoint) : P.involution.x = P.x := by
  rw [involution]

/-- The `y`-coordinate of the image under the hyperelliptic involution is `-h(x) - y`. -/
@[simp] theorem involution_y (P : W.AffinePoint) : P.involution.y = -W.h.eval P.x - P.y := by
  rw [involution]

/-- Applying the hyperelliptic involution twice fixes an affine point. -/
@[simp] theorem involution_involution (P : W.AffinePoint) : P.involution.involution = P := by
  apply AffinePoint.ext
  · rw [involution_x, involution_x]
  · simp only [involution_y, involution_x, sub_sub_cancel]

/-- The hyperelliptic involution is an involutive function on the affine points of `W`. -/
theorem involution_involutive : Function.Involutive (involution (W := W)) :=
  involution_involution

end AffinePoint

end TauCeti.HyperellipticCurve.Model

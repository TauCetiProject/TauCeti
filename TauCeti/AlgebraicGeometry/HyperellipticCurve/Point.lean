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
solutions of `y² + h(x) y = f(x)`. The map `Model.AffinePoint.involution` fixes the first
coordinate (`Model.AffinePoint.involution_fst`) and exchanges `y` with `-h(x) - y`
(`Model.AffinePoint.involution_snd`). Applying it twice gives back the original point
(`Model.AffinePoint.involution_involution`).
-/

public section

namespace TauCeti.HyperellipticCurve.Model

variable {R : Type*} [CommRing R] {g : ℕ}

/-- An affine point of `W` is a pair of coordinates satisfying `y² + h(x) y = f(x)`. -/
@[ext]
structure AffinePoint (W : Model R g) where
  /-- The `x`-coordinate. -/
  fst : R
  /-- The `y`-coordinate. -/
  snd : R
  /-- The Weierstrass equation at `(fst, snd)`. -/
  equation : snd ^ 2 + W.h.eval fst * snd = W.f.eval fst

namespace AffinePoint

variable {W : Model R g}

/-- The hyperelliptic involution sends the affine point `(x, y)` to `(x, -h(x) - y)`. -/
def involution (P : W.AffinePoint) : W.AffinePoint where
  fst := P.fst
  snd := -W.h.eval P.fst - P.snd
  equation := Eq.trans (by ring1) P.equation

/-- The hyperelliptic involution fixes the `x`-coordinate. -/
@[simp] theorem involution_fst (P : W.AffinePoint) : P.involution.fst = P.fst := by
  rw [involution]

/-- The `y`-coordinate of the image under the hyperelliptic involution is `-h(x) - y`. -/
@[simp] theorem involution_snd (P : W.AffinePoint) :
    P.involution.snd = -W.h.eval P.fst - P.snd := by
  rw [involution]

/-- Applying the hyperelliptic involution twice fixes an affine point. -/
@[simp] theorem involution_involution (P : W.AffinePoint) : P.involution.involution = P := by
  apply AffinePoint.ext
  · rw [involution_fst, involution_fst]
  · simp only [involution_snd, involution_fst, sub_sub_cancel]

end AffinePoint

end TauCeti.HyperellipticCurve.Model

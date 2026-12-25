/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.HyperellipticCurve.Model
public import Mathlib.SetTheory.Cardinal.Finite
-- Proof-only: finite fields of the same cardinality are isomorphic.
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring

/-!
# Points of a hyperelliptic model

For a Weierstrass `Model` over a commutative ring, `Model.AffinePoint` consists of the
solutions of `y² + h(x) y = f(x)`. The map `Model.AffinePoint.involution` fixes the
x-coordinate (`Model.AffinePoint.involution_x`) and sends `y` to `-h(x) - y`
(`Model.AffinePoint.involution_y`). Applying it twice gives back the original point
(`Model.AffinePoint.involution_involution`), so the map is involutive
(`Model.AffinePoint.involution_involutive`).

Over a field `K`, the model is the affine chart `z = 1` of the curve
`y² + H(x, z) y = F(x, z)` in the weighted projective plane `ℙ(1, g + 1, 1)`, where `F` and `H`
are the binary forms of degrees `2g + 2` and `g + 1` with dehomogenizations `f` and `h`. The
points on the line `z = 0` all lie in the chart `x = 1`, where the equation becomes
`y² + h_{g+1} y = f_{2g+2}` in terms of the coefficients of `x ^ (g + 1)` in `h` and of
`x ^ (2g + 2)` in `f`. `Model.pointCount` counts the points of both charts; when the model is
smooth this is the number of `K`-points of the smooth projective curve it defines. It is unchanged
by an isomorphism of fields (`Model.pointCount_map_ringEquiv`). For a model over `ℤ`, the count of
its base change to a field therefore depends only on the field up to isomorphism
(`Model.pointCount_map_int_congr`), and over a finite field only on its number of elements
(`Model.pointCount_map_int_of_card_eq`).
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

section Field

variable {K L : Type*} [Field K] [Field L]

/-- The **number of `K`-points** of the curve `y² + H(x, z) y = F(x, z)` in the weighted
projective plane `ℙ(1, g + 1, 1)` defined by `W`: the affine points `W.AffinePoint` of the chart
`z = 1`, plus the solutions of `y² + h_{g+1} y = f_{2g+2}` in the chart `x = 1` on the line
`z = 0`, where `h_{g+1}` and `f_{2g+2}` are the coefficients of `x ^ (g + 1)` in `h` and of
`x ^ (2g + 2)` in `f`. It is the honest count whenever these solution types are finite, for
instance over a finite field. -/
noncomputable def pointCount (W : Model K g) : ℕ :=
  Nat.card W.AffinePoint +
    Nat.card {y : K // y ^ 2 + W.h.coeff (g + 1) * y = W.f.coeff (2 * g + 2)}

/-- The defining formula of `Model.pointCount`. -/
theorem pointCount_def (W : Model K g) :
    W.pointCount = Nat.card W.AffinePoint +
      Nat.card {y : K // y ^ 2 + W.h.coeff (g + 1) * y = W.f.coeff (2 * g + 2)} :=
  (rfl)

/-- The number of points of a model is unchanged by an isomorphism of fields. -/
@[simp]
theorem pointCount_map_ringEquiv (W : Model K g) (e : K ≃+* L) :
    (W.map (e : K →+* L)).pointCount = W.pointCount := by
  have heval (p : Polynomial K) (x : K) : (p.map (e : K →+* L)).eval (e x) = e (p.eval x) :=
    Polynomial.eval_map_apply (e : K →+* L) x
  have hpt : (W.map (e : K →+* L)).AffinePoint ≃ W.AffinePoint :=
    { toFun P := ⟨e.symm P.x, e.symm P.y, e.injective <| by
        have h := P.equation
        rw [← e.apply_symm_apply P.x, map_f, map_h, heval, heval] at h
        simpa using h⟩
      invFun P := ⟨e P.x, e P.y, by
        simpa [map_f, map_h, heval] using congrArg e P.equation⟩
      left_inv P := by ext <;> simp
      right_inv P := by ext <;> simp }
  have hinf : {y : L // y ^ 2 + (W.map (e : K →+* L)).h.coeff (g + 1) * y =
      (W.map (e : K →+* L)).f.coeff (2 * g + 2)} ≃
      {y : K // y ^ 2 + W.h.coeff (g + 1) * y = W.f.coeff (2 * g + 2)} :=
    (e.symm.toEquiv.subtypeEquiv fun y ↦ by
      rw [← e.injective.eq_iff]
      simp [map_f, map_h])
  rw [pointCount_def, pointCount_def, Nat.card_congr hpt, Nat.card_congr hinf]

/-- The number of points of the base change of a model over `ℤ` to a field is the same over
isomorphic fields. -/
theorem pointCount_map_int_congr (W : Model ℤ g) (e : K ≃+* L) :
    (W.map (Int.castRingHom L)).pointCount = (W.map (Int.castRingHom K)).pointCount := by
  rw [← pointCount_map_ringEquiv _ e, map_map]
  congr 2
  exact RingHom.ext_int _ _

/-- The number of points of the base change of a model over `ℤ` to a finite field depends only on
the number of elements of the field. -/
theorem pointCount_map_int_of_card_eq [Fintype K] [Fintype L] (W : Model ℤ g)
    (h : Fintype.card K = Fintype.card L) :
    (W.map (Int.castRingHom K)).pointCount = (W.map (Int.castRingHom L)).pointCount :=
  (pointCount_map_int_congr W (FiniteField.ringEquivOfCardEq h)).symm

end Field

end TauCeti.HyperellipticCurve.Model

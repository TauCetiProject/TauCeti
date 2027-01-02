/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The projective Weierstrass polynomial

Over any commutative ring, `WeierstrassCurve.Projective.isHomogeneous_polynomial` shows
that the projective Weierstrass polynomial is homogeneous of degree three, and
`WeierstrassCurve.Projective.polynomial_ne_zero` that it is nonzero over a nontrivial ring.
`WeierstrassCurve.toTernaryCubic` bundles it as a cubic form in the order `X, Y, Z`.
This construction commutes with changes of coefficients (`WeierstrassCurve.toTernaryCubic_map`).
-/

public section

namespace WeierstrassCurve.Projective

open MvPolynomial

variable {R : Type*} [CommRing R] (W' : Projective R)

/-- The Weierstrass polynomial `Y²Z + a₁XYZ + a₃YZ² - (X³ + a₂X²Z + a₄XZ² + a₆Z³)` in projective
coordinates is homogeneous of degree `3`. -/
theorem isHomogeneous_polynomial : W'.polynomial.IsHomogeneous 3 := by
  have hX (i : Fin 3) : (X i : MvPolynomial (Fin 3) R).IsHomogeneous 1 := isHomogeneous_X R i
  have hC (r : R) : (C r : MvPolynomial (Fin 3) R).IsHomogeneous 0 := isHomogeneous_C _ r
  rw [polynomial]
  refine ((((hX 1).pow 2).mul (hX 2)).add ((((hC _).mul (hX 0)).mul (hX 1)).mul (hX 2))).add
    (((hC _).mul (hX 1)).mul ((hX 2).pow 2)) |>.sub ?_
  exact ((((hX 0).pow 3).add (((hC _).mul ((hX 0).pow 2)).mul (hX 2))).add
    (((hC _).mul (hX 0)).mul ((hX 2).pow 2))).add ((hC _).mul ((hX 2).pow 3))

/-- The projective Weierstrass polynomial is nonzero over a nontrivial ring: its value at
`[1 : 0 : 0]` is `-1`. -/
theorem polynomial_ne_zero [Nontrivial R] : W'.polynomial ≠ 0 := fun h ↦ by
  simpa [eval_polynomial] using congrArg (MvPolynomial.eval ![1, 0, 0]) h

end WeierstrassCurve.Projective

namespace WeierstrassCurve

open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The homogeneous Weierstrass equation as a ternary cubic in the order `X, Y, Z`. -/
noncomputable def toTernaryCubic (W : WeierstrassCurve R) : homogeneousSubmodule (Fin 3) R 3 :=
  ⟨W.toProjective.polynomial, W.toProjective.isHomogeneous_polynomial⟩

/-- The polynomial underlying the cubic is the projective Weierstrass polynomial. -/
@[simp]
theorem coe_toTernaryCubic (W : WeierstrassCurve R) :
    (W.toTernaryCubic : MvPolynomial (Fin 3) R) = W.toProjective.polynomial :=
  (rfl)

/-- Forming the ternary cubic commutes with any change of coefficients. -/
theorem toTernaryCubic_map (W : WeierstrassCurve R) (f : R →+* S) :
    (W.map f).toTernaryCubic =
      ⟨MvPolynomial.map f W.toTernaryCubic,
        ((mem_homogeneousSubmodule 3 _).mp W.toTernaryCubic.property).map f⟩ := by
  apply Subtype.ext
  simpa only [coe_toTernaryCubic, Subtype.coe_mk] using W.toProjective.map_polynomial f

end WeierstrassCurve

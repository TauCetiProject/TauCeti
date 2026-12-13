/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Endomorphism.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Endomorphism.Field

/-!
# The geometric endomorphism order of an ordinary curve

`WeierstrassCurve.geometricEndOrderEquivOfIsOrdinary` identifies the geometric endomorphism
ring with the rational endomorphism order in `ℚ(π_q)`. It composes inverse geometric base
change, the inverse of `TauCeti.OrdinaryEnd.ringEquiv`, and `TauCeti.OrdinaryEnd.orderEquiv`.
See [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], V.3.
-/

public section

open TauCeti.Isogeny

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [ExpChar F p]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- The geometric endomorphism ring of an ordinary elliptic curve over a finite field is
the same order in `ℚ(π_q)` as the rational endomorphism ring. -/
noncomputable def geometricEndOrderEquivOfIsOrdinary (hW : W.IsOrdinary p) :
    W.GeometricEnd ≃+* (TauCeti.OrdinaryEnd.order hW).toSubalgebra :=
  (W.geometricEndEquivOfIsOrdinary hW).symm.trans
    ((TauCeti.OrdinaryEnd.ringEquiv hW).symm.trans (TauCeti.OrdinaryEnd.orderEquiv hW))

/-- The geometric order comparison takes a base-changed endomorphism to its rational order image. -/
@[simp]
theorem geometricEndOrderEquivOfIsOrdinary_map (hW : W.IsOrdinary p)
    (f : Hom W.toAffine W.toAffine) :
    W.geometricEndOrderEquivOfIsOrdinary hW (f.map (algebraMap F (SeparableClosure F))) =
      TauCeti.OrdinaryEnd.orderEquiv hW ((TauCeti.OrdinaryEnd.ringEquiv hW).symm f) := by
  let g : W.GeometricEnd := f.map (algebraMap F (SeparableClosure F))
  have hg : (W.geometricEndEquivOfIsOrdinary hW).symm g = f := by
    simpa only [baseChangeEndEquivOfIsOrdinary_apply] using
      (W.geometricEndEquivOfIsOrdinary hW).symm_apply_apply f
  have h : W.geometricEndOrderEquivOfIsOrdinary hW g =
      TauCeti.OrdinaryEnd.orderEquiv hW ((TauCeti.OrdinaryEnd.ringEquiv hW).symm f) := by
    simp only [geometricEndOrderEquivOfIsOrdinary, RingEquiv.trans_apply, hg]
  exact h

end WeierstrassCurve

end

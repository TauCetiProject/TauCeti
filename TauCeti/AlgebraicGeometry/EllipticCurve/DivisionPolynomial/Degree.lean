/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree

/-!
# Degree bounds for division polynomials

`WeierstrassCurve.natDegree_ΨSq_lt` sharpens `WeierstrassCurve.natDegree_ΨSq_le` for a
nonzero multiplier. It makes the degree-`n.natAbs ^ 2` coefficient of the denominator
`ΨSq n` vanish, so subtracting a scalar multiple of the denominator does not change the
leading term of the numerator `Φ n`.
-/

namespace WeierstrassCurve

/-- The denominator `ΨSq n` has natural degree strictly less than `n.natAbs ^ 2` for `n ≠ 0`. -/
public theorem natDegree_ΨSq_lt {R : Type*} [CommRing R] (W : WeierstrassCurve R) {n : ℤ}
    (hn : n ≠ 0) : (W.ΨSq n).natDegree < n.natAbs ^ 2 :=
  (W.natDegree_ΨSq_le n).trans_lt (Nat.sub_lt (pow_pos (Int.natAbs_pos.mpr hn) _) Nat.zero_lt_one)

end WeierstrassCurve

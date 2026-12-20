/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# Étale torsion of elliptic curves where the coefficient is invertible

Let `E` be an elliptic curve over a field `K` and let `n` be an integer which is invertible in `K`.
The `n`-torsion `E[n]` (`EllipticCurveGeom.torsion`) is étale over `Spec K`. Over an arbitrary
base, it is étale whenever `n` is invertible in every residue field (Katz–Mazur 2.3.1).

The isomorphism between `K` and the global sections of `Spec K` transports invertibility to
the base of the smooth commutative group scheme, where the relative torsion theorem applies.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_torsion_hom`: the field criterion.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.etale_torsion_hom_of_forall_intCast_ne_zero`:
  the criterion over an arbitrary base scheme.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.3.1.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-- **The `n`-torsion of an elliptic curve over a field is étale** when `n` is invertible
(Katz–Mazur 2.3.1). For an elliptic curve `E` over a field `K` and an integer `n` with
`(n : K) ≠ 0`, the `n`-torsion `E[n]` is étale over `Spec K`. -/
theorem etale_torsion_hom {K : Type u} [Field K] (E : EllipticCurveGeom (Spec (.of K)))
    {n : ℤ} (hn : (n : K) ≠ 0) : Etale (E.torsion n).X.hom := by
  rw [E.torsion_eq_kernel, ← GroupScheme.torsion_eq_kernel]
  exact GroupScheme.etale_torsion_hom_of_intCast_ne_zero E.toCommGrp hn

/-- The `n`-torsion of an elliptic curve over `S` is étale if `n` is invertible in every
residue field of `S` (Katz–Mazur 2.3.1). -/
theorem etale_torsion_hom_of_forall_intCast_ne_zero {S : Scheme.{u}} (E : EllipticCurveGeom S)
    {n : ℤ} (hn : ∀ s : S, (n : S.residueField s) ≠ 0) : Etale (E.torsion n).X.hom := by
  rw [E.torsion_eq_kernel, ← GroupScheme.torsion_eq_kernel]
  exact GroupScheme.etale_torsion_hom_of_isUnit E.toCommGrp
    ((Scheme.isUnit_intCast_top_iff_forall_residueField_ne_zero S n).mpr hn)

end TauCeti.AlgebraicGeometry.EllipticCurveGeom

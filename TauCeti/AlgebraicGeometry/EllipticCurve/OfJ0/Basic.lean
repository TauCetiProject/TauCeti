/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

/-!
# Over a separably closed field, the curves with `j = 0` are isomorphic to `y² + y = x³`

Mathlib's `WeierstrassCurve.ofJ0` is the curve `y² + y = x³`, with `j = 0`. Over a separably
closed field over which it is elliptic, every elliptic curve with `j = 0` is obtained from it by
a change of variables. It is elliptic in every characteristic other than three (by Mathlib's
instance for `Fact (IsUnit 3)`, and in characteristic two by
`WeierstrassCurve.isElliptic_ofJ0_of_char_two` in
`TauCeti/AlgebraicGeometry/EllipticCurve/OfJ0/CharTwo.lean`), so the automorphism group of
`y² + y = x³` computed there is that of every elliptic curve with `j = 0` over a separably closed
field of characteristic two.

## Main results

* `WeierstrassCurve.j_eq_zero_iff_exists_smul_ofJ0_eq`: over a separably closed field over which
  `y² + y = x³` is elliptic, an elliptic curve has `j = 0` exactly when a change of variables
  carries `y² + y = x³` to it.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1 and Appendix A,
  Proposition 1.2.
-/

public section

namespace WeierstrassCurve

variable {K : Type*} [Field K] [IsSepClosed K]

/-- **Up to isomorphism `y² + y = x³` is the only elliptic curve with `j = 0`** whenever it is
elliptic: over a separably closed field over which `y² + y = x³` is elliptic, an elliptic curve
has `j = 0` exactly when a change of variables carries `y² + y = x³` to it. This applies in
characteristic two by `isElliptic_ofJ0_of_char_two`, and in every characteristic other than three
by Mathlib's instance for `Fact (IsUnit 3)`. -/
theorem j_eq_zero_iff_exists_smul_ofJ0_eq [(ofJ0 K).IsElliptic] {W : WeierstrassCurve K}
    [W.IsElliptic] : W.j = 0 ↔ ∃ C : VariableChange K, C • ofJ0 K = W := by
  refine ⟨fun h ↦ exists_variableChange_of_j_eq _ _ ?_, ?_⟩
  · rw [h, (ofJ0 K).j_eq_zero (ofJ0_c₄ K)]
  · rintro ⟨C, rfl⟩
    rw [variableChange_j, (ofJ0 K).j_eq_zero (ofJ0_c₄ K)]

end WeierstrassCurve

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.Sum

/-!
# The function with divisor `n(T) - n(O)` at an `n`-torsion point

The sum of `(T) - (O)` is `T`, so the sum of `n(T) - n(O)` is `n • T`, and a degree-zero divisor is
principal exactly when its sum is `O`. At an `n`-torsion point, therefore, `n(T) - n(O)` is
principal.

This is the first input to the divisor construction of the Weil pairing (Silverman III.8): the
pairing is built from such a function together with a second one whose `n`-th power is its
pullback along `[n]`.

## Main definitions

* `WeierstrassCurve.Affine.torsionFunction`: a choice of function with divisor `n(T) - n(O)`.

## Main results

* `WeierstrassCurve.Affine.exists_principal_eq_zsmul_ofPoint_sub_infinity`: at an `n`-torsion
  point `T`, the divisor `n(T) - n(O)` is the divisor of a function.
* `WeierstrassCurve.Affine.principal_torsionFunction`: the divisor of the chosen function.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.1.
* [H. Stichtenoth, *Algebraic Function Fields and Codes*][stichtenoth2009], I.4.
-/

public section

namespace WeierstrassCurve.Affine

open TauCeti AlgebraicGeometry IsDedekindDomain

variable {F : Type*} [Field F] (W : WeierstrassCurve.Affine F)
  [DecidableEq F] [W.IsElliptic]

/-- **At an `n`-torsion point, `n(T) - n(O)` is the divisor of a function** (Silverman III.8.1). -/
theorem exists_principal_eq_zsmul_ofPoint_sub_infinity {n : ℤ} {T : W.Point} (hT : n • T = 0) :
    ∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      n • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace T).val -
        WeilDivisor.ofPoint (Place.infinity W)) := by
  rw [← coe_pointEquivDegreeOnePlace_zero]
  exact W.divisorSum_eq_zero_iff (D := n • ⟨_, W.ofPoint_sub_ofPoint_mem_ker_degree T .zero⟩) |>.1
    (by rw [map_zsmul, divisorSum_ofPoint_sub_ofPoint, ← Point.zero_def, sub_zero, hT])

open scoped Classical in
/-- **The function `f_T` of an `n`-torsion point `T`**: a function with divisor `n(T) - n(O)`
(`principal_torsionFunction`). It is chosen, and is determined by its divisor up to a nonzero
constant. When no function has this divisor, that is, when `n • T ≠ 0`, it is `1`
(`torsionFunction_eq_one`). -/
noncomputable def torsionFunction (n : ℤ) (T : W.Point) : W.FunctionFieldˣ :=
  if h : ∃ z : W.FunctionFieldˣ, Divisor.principal W.isFunctionField z =
      n • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace T).val -
        WeilDivisor.ofPoint (Place.infinity W)) then h.choose else 1

variable {W}

/-- **The divisor of `f_T`** at an `n`-torsion point `T` is `n(T) - n(O)`. -/
theorem principal_torsionFunction {n : ℤ} {T : W.Point} (hT : n • T = 0) :
    Divisor.principal W.isFunctionField (W.torsionFunction n T) =
      n • (WeilDivisor.ofPoint (W.pointEquivDegreeOnePlace T).val -
        WeilDivisor.ofPoint (Place.infinity W)) := by
  have h := W.exists_principal_eq_zsmul_ofPoint_sub_infinity hT
  rw [torsionFunction, dite_eq_left h]
  exact h.choose_spec

/-- If `n • T ≠ 0`, then no function has divisor `n(T) - n(O)`, and `f_T` is `1`. -/
theorem torsionFunction_eq_one {n : ℤ} {T : W.Point} (hT : n • T ≠ 0) :
    W.torsionFunction n T = 1 := by
  rw [torsionFunction, dite_eq_right]
  have h := W.exists_principal_eq_sum_zsmul_iff {()} (fun _ ↦ n) (fun _ ↦ T)
  rw [Finset.sum_singleton, Finset.sum_singleton] at h
  exact mt h.1 hT

omit [DecidableEq F] in
/-- The function `f_T` has neither a zero nor a pole away from `T` and the origin. -/
theorem ord_torsionFunction_eq_zero {n : ℤ} {T : W.Point} {Q : Place F W.FunctionField}
    (hQT : Q ≠ (W.pointEquivDegreeOnePlace T).val) (hQ : Q ≠ Place.infinity W) :
    Q.ord (W.torsionFunction n T : W.FunctionField) = 0 := by
  classical
  by_cases hT : n • T = 0
  swap
  · simp [torsionFunction_eq_one hT]
  rw [← Divisor.coeff_principal W.isFunctionField, principal_torsionFunction hT,
    WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQT,
    WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero, mul_zero]

end WeierstrassCurve.Affine

end

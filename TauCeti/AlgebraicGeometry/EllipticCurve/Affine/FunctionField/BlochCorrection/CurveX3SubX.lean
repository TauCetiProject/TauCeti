/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.BlochCorrection.Class
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
import Mathlib.Data.Rat.Lemmas
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Divisor.VerticalLine
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.GenericPoint.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.TwoTorsion

/-!
# Worked example: Bloch's construction for the two-torsion of `y² = x³ - x`

Over a field `K` of characteristic other than two, the points of order dividing two on
`y² = x³ - x` are the origin `O` and `T₀ = (0, 0)`, `T₁ = (1, 0)` and `T₋₁ = (-1, 0)`. For these
points the function `ρ` of Bloch's construction, with divisor `3(O) - (T₀) - (T₁) - (T₋₁)`, is
`1/y`, and the function attached to `T₀`, with divisor `2(T₀) - 2(O)`, is `x`.

The symbol `{1/y, x}` has tame value `-1` at `T₀` and at `T₋₁`, and `1` at every other place. The
candidate `2 {1/y, x} + {x, -1} + {x + 1, -1}` has tame value one at every place, so `2 {1/y, x}`
can be corrected by symbols with a constant entry. Over `ℚ` the symbol `{1/y, x}` itself cannot.
Indeed, if it could be, then the signs of its tame values would be the parities of the orders of one
function (`TauCeti.exists_forall_tameHom_eq_of_mem_constantEntrySymbols`). That function would have
odd order exactly at `T₀` and `T₋₁`, so `T₀ + T₋₁ = T₁` would be twice a rational point, and by the
duplication formula `2` would be a square.

This does not say that the class of `T₀` is nonzero: Bloch's classes for `C = 2` are all zero
(`WeierstrassCurve.Affine.blochClass_two_eq_zero`).

## Main definitions

* `TauCeti.CurveX3SubX.unitX`, `TauCeti.CurveX3SubX.unitY`, `TauCeti.CurveX3SubX.unitXAddOne`: the
  functions `x`, `y` and `x + 1`, as units of the function field.
* `TauCeti.CurveX3SubX.correctedSymbol`: the candidate `2 {1/y, x} + {x, -1} + {x + 1, -1}`.

## Main results

* `TauCeti.CurveX3SubX.principal_unitX` and `TauCeti.CurveX3SubX.principal_unitY_inv`: the divisors
  of `x` and `1/y`.
* `TauCeti.CurveX3SubX.tameValue_eq_ite`: the tame values of `{1/y, x}`.
* `TauCeti.CurveX3SubX.toK2_single_notMem_tameCorrectable_rat`: over `ℚ`, the symbol `{1/y, x}`
  cannot be corrected.
* `TauCeti.CurveX3SubX.tame_correctedSymbol`: the candidate `correctedSymbol` has tame value one at
  every place.
* `TauCeti.CurveX3SubX.toK2_single_two_mem_tameCorrectable`: `2 {1/y, x}` can be corrected.
* `TauCeti.CurveX3SubX.blochClass_pointZero`: Bloch's class of `T₀` is `1/2` times the class of
  `2 {1/y, x} + {x, -1} + {x + 1, -1}`.

## References

* S. Bloch, *Algebraic K-theory and zeta functions of elliptic curves*, Proceedings of the
  International Congress of Mathematicians (Helsinki, 1978), vol. 2, 1980, p. 514.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine TauCeti.AlgebraicGeometry TauCeti.SymbolCandidate

namespace TauCeti.CurveX3SubX

variable (K : Type*) [Field K]

/-- The coordinate function `x` of `y² = x³ - x`, as a unit of the function field. -/
noncomputable def unitX : (curve K).toAffine.FunctionFieldˣ :=
  .mk0 (genericX _) (by simpa using genericX_ne_algebraMap (curve K).toAffine 0)

/-- The coordinate function `y` of `y² = x³ - x`, as a unit of the function field. -/
noncomputable def unitY : (curve K).toAffine.FunctionFieldˣ :=
  .mk0 (genericY _) (genericY_ne_zero _)

/-- The function `x + 1` on `y² = x³ - x`, as a unit of the function field. -/
noncomputable def unitXAddOne : (curve K).toAffine.FunctionFieldˣ :=
  .mk0 (genericX _ + 1) (by
    simpa [← sub_neg_eq_add, sub_eq_zero] using genericX_ne_algebraMap (curve K).toAffine (-1))

@[simp]
theorem coe_unitX : (unitX K : (curve K).toAffine.FunctionField) = genericX _ := (rfl)

@[simp]
theorem coe_unitY : (unitY K : (curve K).toAffine.FunctionField) = genericY _ := (rfl)

@[simp]
theorem coe_unitXAddOne :
    (unitXAddOne K : (curve K).toAffine.FunctionField) = genericX _ + 1 := (rfl)

/-- The equation `y² = x³ - x` in the function field. -/
theorem unitY_sq : (unitY K : (curve K).toAffine.FunctionField) ^ 2 = unitX K ^ 3 - unitX K := by
  have h := (equation_baseChange_iff _ _ _).1 (equation_genericX_genericY (curve K).toAffine)
  simp only [curve_a₁, curve_a₂, curve_a₃, curve_a₄, curve_a₆, map_zero, map_neg, map_one] at h
  rw [coe_unitX, coe_unitY]
  linear_combination h

variable [NeZero (2 : K)]

/-- The divisor of `x - e` is `2(T) - 2(O)` for a point `T = (e, 0)`. -/
private theorem principal_eq_of_eq_sub {e : K} (he : e ^ 3 - e = 0)
    {z : (curve K).toAffine.FunctionFieldˣ}
    (hz : (z : (curve K).toAffine.FunctionField) = genericX _ - algebraMap K _ e) :
    Divisor.principal (isFunctionField _) z =
      (2 : ℤ) • (WeilDivisor.ofPoint (pointEquivDegreeOnePlace _
          (.some e 0 (equation_iff_nonsingular.1 ((equation_iff e 0).2 (by simp [he]))))).val -
        WeilDivisor.ofPoint (Place.infinity _)) := by
  have h : (curve K).toAffine.Nonsingular e 0 :=
    equation_iff_nonsingular.1 ((equation_iff e 0).2 (by simp [he]))
  rw [principal_eq_of_eq_genericX_sub_algebraMap _ h hz, smul_sub, two_zsmul, two_zsmul,
    Point.neg_some]
  simp [negY]

/-- **The divisor of `x`** on `y² = x³ - x` is `2(T₀) - 2(O)`. -/
theorem principal_unitX :
    Divisor.principal (isFunctionField _) (unitX K) =
      (2 : ℤ) • (WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointZero K)).val -
        WeilDivisor.ofPoint (Place.infinity _)) := by
  rw [principal_eq_of_eq_sub K (e := 0) (by simp) (by simp), pointZero_eq_some]

/-- **The divisor of `x + 1`** on `y² = x³ - x` is `2(T₋₁) - 2(O)`. -/
theorem principal_unitXAddOne :
    Divisor.principal (isFunctionField _) (unitXAddOne K) =
      (2 : ℤ) • (WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointNegOne K)).val -
        WeilDivisor.ofPoint (Place.infinity _)) := by
  rw [principal_eq_of_eq_sub K (e := -1) (by ring) (by simp), pointNegOne_eq_some]

/-- **The divisor of `y`** on `y² = x³ - x` is `(T₀) + (T₁) + (T₋₁) - 3(O)`. -/
theorem principal_unitY :
    Divisor.principal (isFunctionField _) (unitY K) =
      WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointZero K)).val +
        WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointOne K)).val +
        WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointNegOne K)).val -
        (3 : ℤ) • WeilDivisor.ofPoint (Place.infinity _) := by
  have h1 : (genericX (curve K).toAffine - 1) ≠ 0 := by
    simpa [sub_eq_zero] using genericX_ne_algebraMap (curve K).toAffine 1
  have hy : unitY K ^ (2 : ℤ) = unitX K * .mk0 _ h1 * unitXAddOne K := by
    ext
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, unitY_sq]
    simp only [Units.val_mul, Units.val_mk0, coe_unitX, coe_unitXAddOne]
    ring
  have h := congrArg (Divisor.principal (isFunctionField _)) hy
  rw [Divisor.principal_zpow, Divisor.principal_mul, Divisor.principal_mul, principal_unitX,
    principal_unitXAddOne, principal_eq_of_eq_sub K (e := 1) (by ring) (z := .mk0 _ h1) (by simp),
    ← pointOne_eq_some] at h
  ext Q
  have hQ := congrArg (WeilDivisor.coeff · Q) h
  simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_sub] at hQ ⊢
  omega

/-- **`1/y` has the divisor of Bloch's function `ρ`** for the points of order dividing two on
`y² = x³ - x`, namely `∑_{b ∈ E[2]} ((O) - (b)) = 3(O) - (T₀) - (T₁) - (T₋₁)`. -/
theorem principal_unitY_inv [DecidableEq K]
    [Fintype (AddSubgroup.torsionBy (curve K).toAffine.Point ((2 : ℕ) : ℤ))] :
    Divisor.principal (isFunctionField _) (unitY K)⁻¹ =
      ∑ b : AddSubgroup.torsionBy (curve K).toAffine.Point ((2 : ℕ) : ℤ),
        (WeilDivisor.ofPoint (Place.infinity _) -
          WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ b).val) := by
  classical
  have hs (T : (curve K).toAffine.Point) :
      T ∈ ({0, pointZero K, pointOne K, pointNegOne K} : Finset _) ↔
        T ∈ AddSubgroup.torsionBy (curve K).toAffine.Point ((2 : ℕ) : ℤ) := by
    rw [AddSubgroup.torsionBy.nsmul_iff, two_nsmul, ← neg_eq_iff_add_eq_zero, neg_eq_self_iff]
    simp
  rw [← Finset.sum_subtype _ hs (fun b ↦ WeilDivisor.ofPoint (Place.infinity _) -
    WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ b).val), Divisor.principal_inv,
    principal_unitY, Finset.sum_insert (by simp [eq_comm]), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton, Point.zero_def,
    coe_pointEquivDegreeOnePlace_zero]
  module

/-! ### The tame values of `{1/y, x}` -/

section TameValue

/-- The orders of `x`, from its divisor. -/
private theorem ord_unitX (Q : Place K (curve K).toAffine.FunctionField) :
    Q.ord (unitX K : (curve K).toAffine.FunctionField) =
      2 * ((WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointZero K)).val).coeff Q -
        (WeilDivisor.ofPoint (Place.infinity _)).coeff Q) := by
  rw [← Divisor.coeff_principal (isFunctionField _), principal_unitX, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sub]

/-- The orders of `1 / y`, from its divisor. -/
private theorem ord_unitY_inv (Q : Place K (curve K).toAffine.FunctionField) :
    Q.ord (((unitY K)⁻¹ : (curve K).toAffine.FunctionFieldˣ) : (curve K).toAffine.FunctionField) =
      3 * (WeilDivisor.ofPoint (Place.infinity _)).coeff Q -
        (WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointZero K)).val).coeff Q -
        (WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointOne K)).val).coeff Q -
        (WeilDivisor.ofPoint (pointEquivDegreeOnePlace _ (pointNegOne K)).val).coeff Q := by
  rw [← Divisor.coeff_principal (isFunctionField _), Divisor.principal_inv, principal_unitY]
  simp only [WeilDivisor.coeff_neg, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_sub]
  ring

omit [NeZero (2 : K)] in
/-- The tame value of `{1/y, x}` at a place where `1/y` has a simple pole and `x` takes the nonzero
constant value `c` is `c`. -/
private theorem tameValue_eq_of_ord_eq {Q : Place K (curve K).toAffine.FunctionField}
    (hY : Q.ord (((unitY K)⁻¹ : (curve K).toAffine.FunctionFieldˣ) :
      (curve K).toAffine.FunctionField) = -1) (c : Kˣ)
    (hc : Q.valuation (genericX (curve K).toAffine - algebraMap K _ (c : K)) < 1) :
    Q.tameValue (unitY K)⁻¹ (unitX K) =
      Units.map (algebraMap K Q.ResidueField : K →* Q.ResidueField) c := by
  have hX : Q.ord (unitX K : (curve K).toAffine.FunctionField) = 0 :=
    Q.ord_eq_zero_of_valuation_sub_algebraMap_lt_one c hc
  rw [Q.tameValue_of_ord_eq_zero_right _ hX, hY, neg_neg, zpow_one]
  exact (Q.residueUnit_eq_map_algebraMap_iff hX c).2 hc

/-- The tame value of `{1/y, x}` at `T₁ = (1, 0)` is `1`. -/
@[simp]
theorem tameValue_pointOne :
    (pointEquivDegreeOnePlace _ (pointOne K)).val.tameValue (unitY K)⁻¹ (unitX K) = 1 := by
  classical
  refine (tameValue_eq_of_ord_eq K ?_ 1 ?_).trans (map_one _)
  · rw [ord_unitY_inv, ← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def]
    simp [coeff_ofPoint_pointEquivDegreeOnePlace, pointZero_ne_pointOne.symm]
  · rw [pointOne_eq_some (equation_iff_nonsingular.1 ((equation_iff 1 0).2 (by simp))),
      coe_pointEquivDegreeOnePlace_some]
    exact valuation_pointPlace_genericX_sub_lt_one _ _

/-- The tame value of `{1/y, x}` at `T₋₁ = (-1, 0)` is `-1`. -/
@[simp]
theorem tameValue_pointNegOne :
    (pointEquivDegreeOnePlace _ (pointNegOne K)).val.tameValue (unitY K)⁻¹ (unitX K) = -1 := by
  classical
  refine (tameValue_eq_of_ord_eq K ?_ (-1) ?_).trans (Units.map_neg_one (algebraMap K _))
  · rw [ord_unitY_inv, ← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def]
    simp [coeff_ofPoint_pointEquivDegreeOnePlace, pointZero_ne_pointNegOne.symm,
      pointOne_ne_pointNegOne.symm]
  · rw [pointNegOne_eq_some (equation_iff_nonsingular.1 ((equation_iff (-1) 0).2 (by ring))),
      coe_pointEquivDegreeOnePlace_some]
    exact valuation_pointPlace_genericX_sub_lt_one _ _

/-- The tame value of `{1/y, x}` at `T₀ = (0, 0)` is `-1`. -/
@[simp]
theorem tameValue_pointZero :
    (pointEquivDegreeOnePlace _ (pointZero K)).val.tameValue (unitY K)⁻¹ (unitX K) = -1 := by
  classical
  have hX := ord_unitX K (pointEquivDegreeOnePlace _ (pointZero K)).val
  have hY := ord_unitY_inv K (pointEquivDegreeOnePlace _ (pointZero K)).val
  rw [← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def] at hX hY
  simp only [coeff_ofPoint_pointEquivDegreeOnePlace, pointZero_ne_zero, pointZero_ne_pointOne,
    pointZero_ne_pointNegOne, ite_true, ite_false] at hX hY
  generalize (pointEquivDegreeOnePlace _ (pointZero K)).val = Q at *
  -- `x = y² w⁻¹` with `w = x² - 1`, a unit at `(0, 0)` with residue `-1`
  have hw0 : (unitX K ^ 2 - 1 : (curve K).toAffine.FunctionField) ≠ 0 := fun h ↦
    pow_ne_zero 2 (unitY K).ne_zero (by linear_combination unitY_sq K + unitX K * h)
  let w := Units.mk0 _ hw0
  have hw : Q.valuation ((w : (curve K).toAffine.FunctionField) -
      algebraMap K _ ((-1 : Kˣ) : K)) < 1 := by
    have : Q.valuation (unitX K : (curve K).toAffine.FunctionField) < 1 :=
      Q.valuation_lt_one_iff_ord_pos (unitX K).ne_zero |>.2 (by omega)
    simpa [w] using pow_lt_one₀ zero_le this two_ne_zero
  have hw1 := Q.ord_eq_zero_of_valuation_sub_algebraMap_lt_one (-1) hw
  have hXw : unitX K = unitY K ^ (2 : ℤ) * w⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    ext
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, unitY_sq]
    simp only [w, Units.val_mul, Units.val_mk0]
    ring
  have hY' : Q.ord (unitY K : (curve K).toAffine.FunctionField) = 1 := by
    rw [Units.val_inv_eq_inv_val, Q.ord_inv] at hY
    omega
  have h := Q.tameValue_zpow_mul_zpow_mul hY' (-1) 2 (u := 1) (by simp) (Place.ord_inv_eq_zero hw1)
  rw [zpow_neg_one, mul_one, ← hXw] at h
  rw [h, Place.residueUnit_inv hw1, (Q.residueUnit_eq_map_algebraMap_iff hw1 (-1)).2 hw]
  simp

/-- The tame value of `{1/y, x}` at the origin is `1`. -/
@[simp]
theorem tameValue_infinity :
    (Place.infinity (curve K).toAffine).tameValue (unitY K)⁻¹ (unitX K) = 1 := by
  classical
  have hX := ord_unitX K (Place.infinity (curve K).toAffine)
  have hY := ord_unitY_inv K (Place.infinity (curve K).toAffine)
  rw [← coe_pointEquivDegreeOnePlace_zero, ← Point.zero_def] at hX hY ⊢
  simp only [coeff_ofPoint_pointEquivDegreeOnePlace, pointZero_ne_zero.symm, pointOne_ne_zero.symm,
    pointNegOne_ne_zero.symm, ite_true, ite_false] at hX hY
  generalize (pointEquivDegreeOnePlace _ (0 : (curve K).toAffine.Point)).val = Q at *
  -- with `t = x / y` and `v = 1 - x⁻²`, a unit at `O` with residue `1`,
  -- `x = t⁻² v⁻¹` and `1/y = t³ v`
  have hXinv : Q.valuation (unitX K : (curve K).toAffine.FunctionField)⁻¹ < 1 :=
    Q.valuation_lt_one_iff_ord_pos (inv_ne_zero (unitX K).ne_zero) |>.2 (by rw [Q.ord_inv]; omega)
  have hv0 : (1 - (unitX K : (curve K).toAffine.FunctionField)⁻¹ ^ 2) ≠ 0 := fun h ↦ by
    have := unitX K |>.ne_zero
    field_simp at h
    exact pow_ne_zero 2 (unitY K).ne_zero (by linear_combination unitY_sq K + unitX K * h)
  let v := Units.mk0 _ hv0
  have hv : Q.valuation ((v : (curve K).toAffine.FunctionField) -
      algebraMap K _ ((1 : Kˣ) : K)) < 1 := by
    simpa [v, Valuation.map_neg] using pow_lt_one₀ zero_le hXinv two_ne_zero
  have hv1 := Q.ord_eq_zero_of_valuation_sub_algebraMap_lt_one 1 hv
  have ht : Q.ord ((unitX K * (unitY K)⁻¹ : (curve K).toAffine.FunctionFieldˣ) :
      (curve K).toAffine.FunctionField) = 1 := by
    rw [Units.val_mul, Q.ord_mul (unitX K).ne_zero (Units.ne_zero _)]
    omega
  have key : v = unitY K ^ 2 / unitX K ^ 3 := by
    ext
    have := (unitX K).ne_zero
    simp only [v, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0, unitY_sq]
    field_simp
  have h := Q.tameValue_zpow_mul_zpow_mul ht 3 (-2) hv1 (Place.ord_inv_eq_zero hv1)
  have h1 : (unitX K * (unitY K)⁻¹) ^ (3 : ℤ) * v = (unitY K)⁻¹ := by
    rw [key]
    ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    have := (unitX K).ne_zero
    have := (unitY K).ne_zero
    field_simp
  have h2 : (unitX K * (unitY K)⁻¹) ^ (-2 : ℤ) * v⁻¹ = unitX K := by
    rw [key]
    ext
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    have := (unitX K).ne_zero
    have := (unitY K).ne_zero
    field_simp
  rw [h1, h2] at h
  rw [h, Place.residueUnit_inv hv1, (Q.residueUnit_eq_map_algebraMap_iff hv1 1).2 hv]
  simp [Even.neg_one_pow (by decide : Even 6)]

open scoped Classical in
/-- **The tame values of `{1/y, x}`** on `y² = x³ - x`: `-1` at `T₀` and `T₋₁`, and `1` at every
other place. -/
theorem tameValue_eq_ite (Q : Place K (curve K).toAffine.FunctionField) :
    Q.tameValue (unitY K)⁻¹ (unitX K) =
      if Q = (pointEquivDegreeOnePlace _ (pointZero K)).val ∨
        Q = (pointEquivDegreeOnePlace _ (pointNegOne K)).val then -1 else 1 := by
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · rw [not_or] at h
    rcases eq_or_ne Q (Place.infinity _) with rfl | hO
    · exact tameValue_infinity K
    rcases eq_or_ne Q (pointEquivDegreeOnePlace _ (pointOne K)).val with rfl | h1
    · exact tameValue_pointOne K
    refine Q.tameValue_of_ord_eq_zero ?_ ?_
    · rw [ord_unitY_inv, WeilDivisor.coeff_ofPoint_of_ne hO, WeilDivisor.coeff_ofPoint_of_ne h.1,
        WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_of_ne h.2]
      norm_num
    · rw [ord_unitX, WeilDivisor.coeff_ofPoint_of_ne hO, WeilDivisor.coeff_ofPoint_of_ne h.1,
        sub_zero, mul_zero]

end TameValue

/-! ### The factor two cannot be omitted -/

section Correctable

variable {K}

/-- `T₀ + T₋₁ = T₁` on `y² = x³ - x`. -/
theorem pointZero_add_pointNegOne [DecidableEq K] :
    pointZero K + pointNegOne K = pointOne K := by
  have h0 : (curve K).toAffine.Nonsingular 0 0 :=
    equation_iff_nonsingular.1 ((equation_iff 0 0).2 (by simp))
  have h1 : (curve K).toAffine.Nonsingular 1 0 :=
    equation_iff_nonsingular.1 ((equation_iff 1 0).2 (by simp))
  have h2 : (curve K).toAffine.Nonsingular (-1) 0 :=
    equation_iff_nonsingular.1 ((equation_iff (-1) 0).2 (by ring))
  have hne : (0 : K) ≠ -1 := by simp
  rw [pointZero_eq_some h0, pointNegOne_eq_some h2, pointOne_eq_some h1, Point.add_of_X_ne hne,
    Point.some.injEq]
  simp [addX, addY, negAddY, negY]

/-- If `2` is not a square in `K`, then `T₁ = (1, 0)` is not twice a point of `y² = x³ - x`. -/
theorem two_zsmul_ne_pointOne [DecidableEq K] (h2 : ¬IsSquare (2 : K))
    (P : (curve K).toAffine.Point) : (2 : ℤ) • P ≠ pointOne K := by
  intro hP
  rw [two_zsmul] at hP
  rcases P with _ | ⟨x, y, h⟩
  · exact pointOne_ne_zero (hP.symm.trans (add_zero 0))
  have hy : (curve K).toAffine.polynomialY.evalEval x y ≠ 0 := fun hy ↦ by
    rw [Point.add_self_of_Y_eq (evalEval_polynomialY_eq_zero_iff.1 hy)] at hP
    exact pointOne_ne_zero hP.symm
  -- the duplication formula at `(-1, 0)` exhibits `2` as a square
  have key := Point.xCoord_add_self_sub_mul_sq (e := -1) (t := 0)
    ((equation_iff (-1) 0).2 (by ring)) (by simp [evalEval_polynomialY]) h hy
  rw [hP, pointOne_eq_some (equation_iff_nonsingular.1 ((equation_iff 1 0).2 (by simp))),
    Point.xCoord_some] at key
  refine h2 ⟨((x - -1) ^ 2 + (curve K).toAffine.polynomialX.evalEval (-1) 0) /
    (curve K).toAffine.polynomialY.evalEval x y, ?_⟩
  field_simp
  linear_combination key

/-- There is no function on `y² = x³ - x` whose order is odd exactly at `T₀` and `T₋₁`, when `2` is
not a square in `K`: otherwise `T₀ + T₋₁ = T₁` would be twice a point. -/
private theorem not_forall_odd_ord_iff (h2 : ¬IsSquare (2 : K))
    (z : (curve K).toAffine.FunctionFieldˣ) :
    ¬∀ Q : Place K (curve K).toAffine.FunctionField,
      Odd (Q.ord (z : (curve K).toAffine.FunctionField)) ↔
        Q = (pointEquivDegreeOnePlace _ (pointZero K)).val ∨
          Q = (pointEquivDegreeOnePlace _ (pointNegOne K)).val := by
  classical
  intro hz
  obtain ⟨R, hR⟩ := exists_zsmul_eq_sum_zsmul_of_dvd (curve K).toAffine
    {pointZero K, pointNegOne K} (fun _ ↦ 1) id (n := 2) (z := z) fun Q ↦ by
      have hQ := hz Q
      rw [Finset.sum_pair pointZero_ne_pointNegOne, one_smul, one_smul, WeilDivisor.coeff_add,
        WeilDivisor.coeff_sub, WeilDivisor.coeff_sub, id, id]
      have hne : (pointEquivDegreeOnePlace _ (pointZero K)).val ≠
          (pointEquivDegreeOnePlace _ (pointNegOne K)).val := fun h ↦
        pointZero_ne_pointNegOne ((pointEquivDegreeOnePlace _).injective (Subtype.ext h))
      by_cases h0 : Q = (pointEquivDegreeOnePlace _ (pointZero K)).val
      · have := hQ.2 (.inl h0)
        rw [h0] at this ⊢
        rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne]
        grind
      by_cases h1 : Q = (pointEquivDegreeOnePlace _ (pointNegOne K)).val
      · have := hQ.2 (.inr h1)
        rw [h1] at this ⊢
        rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hne.symm]
        grind
      have := mt hQ.1 (by simp [h0, h1])
      rw [WeilDivisor.coeff_ofPoint_of_ne h0, WeilDivisor.coeff_ofPoint_of_ne h1]
      grind
  rw [Finset.sum_pair pointZero_ne_pointNegOne, one_smul, one_smul, id, id,
    pointZero_add_pointNegOne] at hR
  exact two_zsmul_ne_pointOne h2 R hR

omit [NeZero (2 : K)] in
/-- **The symbol `{1/y, x}` on `y² = x³ - x` cannot be corrected**: over an ordered field in which
`2` is not a square, no combination of symbols with a constant entry makes it unramified. -/
theorem toK2_single_notMem_tameCorrectable [LinearOrder K] [IsStrictOrderedRing K]
    (h2 : ¬IsSquare (2 : K)) :
    toK2 (Finsupp.single ((unitY K)⁻¹, unitX K) 1) ∉
      tameCorrectable K (curve K).toAffine.FunctionField := by
  intro h
  obtain ⟨u, hu, hx⟩ := mem_tameCorrectable_iff.1 h
  -- the sign character `Kˣ → {±1}`
  let χ : Kˣ →* ℤˣ := Units.map ((SignType.castHom : SignType →*₀ ℤ).toMonoidHom.comp
    (signHom : K →*₀ SignType).toMonoidHom)
  have hχ : χ (-1) = -1 := by
    ext
    simp [χ]
  obtain ⟨z, hz⟩ := exists_forall_tameHom_eq_of_mem_constantEntrySymbols χ hx
  refine not_forall_odd_ord_iff h2 z fun Q ↦ ?_
  obtain ⟨c, hc, hodd⟩ := hz Q
  have htame : Q.tameValue (unitY K)⁻¹ (unitX K) =
      Units.map (algebraMap K Q.ResidueField : K →* Q.ResidueField) c := by
    rw [map_sub, mem_tameKernel_iff.1 hu Q, sub_zero, Place.tameHom_toK2, tame_single,
      zpow_one] at hc
    exact Additive.ofMul.injective hc
  have hinj := Units.map_injective (f := (algebraMap K Q.ResidueField : K →* Q.ResidueField))
    (algebraMap K Q.ResidueField).injective
  rw [tameValue_eq_ite] at htame
  split_ifs at htame with hQ
  · obtain rfl : c = -1 := hinj (by rw [← htame, Units.map_neg_one])
    refine iff_of_true ?_ hQ
    by_contra h
    rw [hχ, (Int.not_odd_iff_even.1 h).neg_one_zpow] at hodd
    exact absurd hodd (by decide)
  · obtain rfl : c = 1 := hinj (by rw [← htame, map_one])
    refine iff_of_false (fun h ↦ ?_) hQ
    rw [map_one, h.neg_one_zpow] at hodd
    exact absurd hodd (by decide)

variable (K) in
/-- The candidate `2 {1/y, x} + {x, -1} + {x + 1, -1}` on `y² = x³ - x`, a correction of
`2 {1/y, x}` by symbols with a constant entry. -/
noncomputable def correctedSymbol : SymbolCandidate (curve K).toAffine.FunctionField :=
  Finsupp.single ((unitY K)⁻¹, unitX K) 2 + Finsupp.single (unitX K, -1) 1 +
    Finsupp.single (unitXAddOne K, -1) 1

omit [NeZero (2 : K)] in
variable (K) in
/-- The defining formula for `correctedSymbol`. -/
theorem correctedSymbol_def :
    correctedSymbol K = Finsupp.single ((unitY K)⁻¹, unitX K) 2 + Finsupp.single (unitX K, -1) 1 +
      Finsupp.single (unitXAddOne K, -1) 1 :=
  (rfl)

/-- **The candidate `2 {1/y, x} + {x, -1} + {x + 1, -1}` has tame value one at every place** of
`y² = x³ - x`. -/
@[simp]
theorem tame_correctedSymbol (Q : Place K (curve K).toAffine.FunctionField) :
    tame Q (correctedSymbol K) = 1 := by
  have hx : Even (Q.ord (unitX K : (curve K).toAffine.FunctionField)) := by
    rw [ord_unitX]
    exact even_two_mul _
  have hx1 : Even (Q.ord (unitXAddOne K : (curve K).toAffine.FunctionField)) := by
    rw [← Divisor.coeff_principal (isFunctionField _), principal_unitXAddOne,
      WeilDivisor.coeff_zsmul]
    exact even_two_mul _
  rw [correctedSymbol_def, tame_add, tame_add, tame_single, tame_single, tame_single,
    tameValue_eq_ite, Place.tameValue_neg_one_right, Place.tameValue_neg_one_right, hx.neg_one_zpow,
    hx1.neg_one_zpow]
  split_ifs <;> simp

omit [NeZero (2 : K)] in
/-- The corrected symbol differs from `2 {1/y, x}` by symbols with a constant entry. -/
theorem toK2_correctedSymbol_sub_mem_constantEntrySymbols :
    toK2 (correctedSymbol K) - toK2 (Finsupp.single ((unitY K)⁻¹, unitX K) 2) ∈
      constantEntrySymbols K (curve K).toAffine.FunctionField := by
  have h (z : (curve K).toAffine.FunctionFieldˣ) : toK2 (Finsupp.single (z, -1) 1) ∈
      constantEntrySymbols K (curve K).toAffine.FunctionField := by
    simpa using toK2_single_map_algebraMap_right_mem_constantEntrySymbols z (-1 : Kˣ) 1
  rw [correctedSymbol_def, map_add, map_add, add_assoc, add_sub_cancel_left]
  exact add_mem (h _) (h _)

/-- **Twice the symbol `{1/y, x}` on `y² = x³ - x` can be corrected.** -/
theorem toK2_single_two_mem_tameCorrectable :
    toK2 (Finsupp.single ((unitY K)⁻¹, unitX K) 2) ∈
      tameCorrectable K (curve K).toAffine.FunctionField :=
  mem_tameCorrectable_iff.2 ⟨_, toK2_mem_tameKernel_iff.2 tame_correctedSymbol,
    by simpa using neg_mem toK2_correctedSymbol_sub_mem_constantEntrySymbols⟩

omit [NeZero (2 : K)] in
/-- `T₀ = (0, 0)` is killed by two. -/
theorem pointZero_mem_torsionBy_two [DecidableEq K] :
    pointZero K ∈ AddSubgroup.torsionBy (curve K).toAffine.Point ((2 : ℕ) : ℤ) := by
  rw [AddSubgroup.torsionBy.nsmul_iff, ← addOrderOf_pointZero (K := K)]
  exact addOrderOf_nsmul_eq_zero _

open TensorProduct in
/-- **Bloch's class of `T₀ = (0, 0)` for `C = 2`** on `y² = x³ - x` is `1/2` times the class of
`2 {1/y, x} + {x, -1} + {x + 1, -1}`. -/
theorem blochClass_pointZero [DecidableEq K]
    [Fintype (AddSubgroup.torsionBy (curve K).toAffine.Point ((2 : ℕ) : ℤ))] :
    blochClass (curve K).toAffine 2 ⟨pointZero K, pointZero_mem_torsionBy_two⟩ =
      IsLocalization.Away.invSelf ((2 : ℕ) : ℤ) ⊗ₜ
      ((⟨_, toK2_mem_tameKernel_iff.2 tame_correctedSymbol⟩ :
        tameKernel K (curve K).toAffine.FunctionField) :
        tameKernel K (curve K).toAffine.FunctionField ⧸
          tameKernel.constantsSupTorsion K (curve K).toAffine.FunctionField) :=
  blochClass_eq_tmul_mk _ (principal_unitY_inv K) (principal_unitX K)
    toK2_correctedSymbol_sub_mem_constantEntrySymbols

end Correctable

/-- **Over `ℚ` the factor `2` in Bloch's construction is needed**: on `y² = x³ - x`, no combination
of symbols with a constant entry makes `{1/y, x}` unramified, while `2 {1/y, x}` can be corrected
(`toK2_single_two_mem_tameCorrectable`). -/
theorem toK2_single_notMem_tameCorrectable_rat :
    toK2 (Finsupp.single ((unitY ℚ)⁻¹, unitX ℚ) 1) ∉
      tameCorrectable ℚ (curve ℚ).toAffine.FunctionField :=
  toK2_single_notMem_tameCorrectable (mt Rat.isSquare_ofNat_iff.1 Nat.prime_two.prime.not_isSquare)

end TauCeti.CurveX3SubX

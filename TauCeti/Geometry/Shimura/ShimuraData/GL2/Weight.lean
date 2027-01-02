/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Torus
public import TauCeti.Geometry.Shimura.ShimuraData.GL2.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Weight
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Points
import TauCeti.Analysis.Normed.Ring.Finite

/-!
# The weight of the datum of the modular curves

The weight of the datum `gl2` of the modular curves is the cocharacter `t ↦ t⁻¹ • 1` of `GL₂`, which
is defined over `ℚ`.

## Main results

* `TauCeti.Shimura.PureDatum.gl2.weightCocharacter_hom`: the weight of the datum of the modular
  curves is `t ↦ t⁻¹ • 1`.
* `TauCeti.Shimura.PureDatum.gl2.hasRationalWeight`: the datum of the modular curves has rational
  weight.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5.
-/

public section

open CategoryTheory WithConv TauCeti.DeligneTorus

namespace TauCeti.Shimura.PureDatum.gl2

/-- **The weight of the datum of the modular curves** is the cocharacter `t ↦ t⁻¹ • 1` of `GL₂`. -/
theorem weightCocharacter_hom : gl2.weightCocharacter.hom =
    (GeneralLinear.weightCocharacter (R := ℚ) (N := 2) fun _ ↦ -1).baseChangeCocharacter ℝ := by
  let w := GeneralLinear.weightCocharacter (R := ℚ) (N := 2) fun _ ↦ -1
  let e := (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℚ 2) (R := ℝ)).symm
  rw [← comp_weightCocharacter gl2.point, CommHopfAlgCat.hom_comp, CommHopfAlgCat.hom_ofHom]
  -- Both sides are `t⁻¹ • 1` at the real point `t = 2`.
  let u : ℝˣ := Units.mk0 2 two_ne_zero
  refine (BialgHom.eq_of_pointsHom_eq (u := u) (algebraMap ℝ ℝ).injective
    (Units.not_isOfFinOrder_of_norm_ne_one (by norm_num [u])) <|
    e.injective <| (GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℝ) 2).injective ?_).symm
  have hw : e (Cocharacter.pointsHom ℝ (w.baseChangeCocharacter ℝ) u) =
      Cocharacter.pointsHom ℝ w u := by
    rw [← Cocharacter.baseChangePointsMulEquiv_pointsHom, MulEquiv.symm_apply_apply]
  have hh : Cocharacter.pointsHom ℝ (DeligneTorus.weightCocharacter.comp gl2.point.val.hom) u =
      BialgHom.mapDomain standardHomRat.hom (weight ℝ u) := by
    rw [gl2.coe_point]
    -- The group of `gl2` is `GL₂` only by definition (`gl2_G`).
    exact pointsHom_weightCocharacter_comp _ u
  refine (congrArg _ hw).trans
    (Eq.trans ?_ (congrArg (fun p ↦ GeneralLinear.pointsMulEquiv (R := ℚ) 2 (e p)) hh).symm)
  rw [pointsMulEquiv_baseChangePointsMulEquiv_symm_standardHomRat]
  ext i j
  rw [GeneralLinear.pointsMulEquiv_pointsHom_weightCocharacter_const, coe_standardMatrix_real,
    coe_realPointsMulEquiv_weight]
  fin_cases i <;> fin_cases j <;> simp [← Complex.ofReal_inv]

/-- **The datum of the modular curves has rational weight.** -/
@[simp]
theorem hasRationalWeight : gl2.HasRationalWeight :=
  hasRationalWeight_def.2 ⟨GeneralLinear.weightCocharacter fun _ ↦ -1, weightCocharacter_hom.symm⟩

end TauCeti.Shimura.PureDatum.gl2

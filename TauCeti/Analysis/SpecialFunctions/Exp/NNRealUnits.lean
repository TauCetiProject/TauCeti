/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The exponential as an isomorphism onto the units of `ℝ≥0`

The unit group `ℝ≥0ˣ` is the group of positive real numbers. The exponential is an isomorphism of
topological groups from the additive group of `ℝ`, written multiplicatively, to `ℝ≥0ˣ`, with the
logarithm as its inverse. It is also an isomorphism of ordered groups.

## Main declarations

* `NNReal.expUnits`: the isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`.
* `NNReal.expUnitsOrderMonoidIso`: the same map as an isomorphism `Multiplicative ℝ ≃*o ℝ≥0ˣ` of
  ordered groups.
-/

public section

open scoped NNReal

namespace NNReal

/-- The exponential, as an isomorphism of topological groups from the additive group of `ℝ` to the
group `ℝ≥0ˣ` of positive real numbers. -/
noncomputable def expUnits : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ :=
  let e : Multiplicative ℝ ≃ₜ ℝ≥0ˣ := Homeomorph.ofAdd.symm.trans <|
    Real.expOrderIso.toHomeomorph.trans (Nonneg.unitsHomeomorphPos ℝ).symm
  -- A term and not a rewrite, for the reason given in `coe_expUnits`.
  have he (r : Multiplicative ℝ) : ((e r : ℝ≥0) : ℝ) = Real.exp r.toAdd :=
    Nonneg.val_unitsHomeomorphPos_symm_apply_val ℝ (Real.expOrderIso r.toAdd)
  { e with
    map_mul' r s := by
      simp only [Equiv.toFun_as_coe, Homeomorph.coe_toEquiv]
      refine Units.ext (NNReal.coe_injective ?_)
      rw [Units.val_mul, NNReal.coe_mul, he, he, he, toAdd_mul, Real.exp_add] }

/-- The underlying real number of `expUnits r` is `exp r`. -/
@[simp]
theorem coe_expUnits (r : Multiplicative ℝ) : ((expUnits r : ℝ≥0) : ℝ) = Real.exp r.toAdd := by
  -- `expUnits` is `Real.expOrderIso` followed by `(Nonneg.unitsHomeomorphPos ℝ).symm`. The lemma on
  -- the latter is stated for the units of `Nonneg ℝ`, which is `ℝ≥0` by definition, so it is given
  -- as a term and not used to rewrite.
  have h : ((expUnits r : ℝ≥0) : ℝ) = Real.expOrderIso r.toAdd :=
    Nonneg.val_unitsHomeomorphPos_symm_apply_val ℝ (Real.expOrderIso r.toAdd)
  rw [h, Real.coe_expOrderIso_apply]

/-- The inverse of `expUnits` is the logarithm. -/
@[simp]
theorem expUnits_symm_apply (u : ℝ≥0ˣ) : expUnits.symm u = .ofAdd (Real.log (u : ℝ≥0)) := by
  refine (ContinuousMulEquiv.symm_apply_eq _).2 (Units.ext (NNReal.coe_injective ?_))
  rw [coe_expUnits, toAdd_ofAdd, Real.exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 u.ne_zero))]

/-- The exponential, as an isomorphism of ordered groups from the additive group of `ℝ` to the group
`ℝ≥0ˣ` of positive real numbers. -/
noncomputable def expUnitsOrderMonoidIso : Multiplicative ℝ ≃*o ℝ≥0ˣ where
  toMulEquiv := expUnits.toMulEquiv
  map_le_map_iff' {x y} := by
    simp only [ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, MulEquiv.coe_toMulEquiv]
    rw [← Units.val_le_val, ← NNReal.coe_le_coe, coe_expUnits, coe_expUnits, Real.exp_le_exp,
      Multiplicative.toAdd_le]

/-- `expUnitsOrderMonoidIso` and `expUnits` are the same map. -/
@[simp]
theorem expUnitsOrderMonoidIso_apply (x : Multiplicative ℝ) :
    expUnitsOrderMonoidIso x = expUnits x :=
  (rfl)

/-- The inverses of `expUnitsOrderMonoidIso` and `expUnits` are the same map. -/
@[simp]
theorem expUnitsOrderMonoidIso_symm_apply (u : ℝ≥0ˣ) :
    expUnitsOrderMonoidIso.symm u = expUnits.symm u :=
  (rfl)

end NNReal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.Doubling
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.LinearAlgebra.Alternating.TopDegree
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.RingTheory.Valuation.Integers

/-!
# Non-archimedean good reduction of the quartic doubling forms

Over a field `K` equipped with a valuation `v` (and in particular over any ultrametric normed
field `K`), if `c⁴ - 64` is a unit (`v (c⁴ - 64) = 1`), then `c` is automatically integral and the
quartic doubling forms `WeierstrassCurve.orderTwoFormDoubling c` raise the maximum valuation (or
norm) of a pair to the fourth power (`WeierstrassCurve.max_valuation_orderTwoFormDoubling`,
`WeierstrassCurve.norm_orderTwoFormDoubling`), hence the `k`-th iterates raise it to the power
`4 ^ k` (`WeierstrassCurve.norm_iterate_orderTwoFormDoubling`). Moreover, if `c` is integral and
`j` iterates of `orderTwoFormDoubling c` send two integral pairs `w, w'` (with `w'` primitive) to
`(0, *)` of valuation `1` and `(*, 0)` respectively, then their determinant
`w.1 * w'.2 - w.2 * w'.1` is a unit (`Valuation.det_eq_one_of_iterate_orderTwoFormDoubling`,
`WeierstrassCurve.norm_det_eq_one_of_iterate_orderTwoFormDoubling`). In addition, over an
ultrametric seminormed commutative ring with multiplicative seminorm, any point `(x, y)` on
`orderTwoForm a` with `‖a‖ ≤ 1` and `‖x‖ ≤ 1` has `‖y‖ ≤ 1`
(`WeierstrassCurve.norm_y_le_one_of_orderTwoForm_equation`).

## Provenance

Adapted and generalized from `New.norm_doublingForms` and
`New.norm_det_eq_one_of_iterate_doublingForms` in `grh-lean`
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
file `grh/src/Lib/CM/Integrality/Doubling.lean`), generalized from `ℂ_[p]` to arbitrary valuations
`Valuation K Γ₀` and arbitrary ultrametric normed fields.

## References

* J. Silverman, *The Arithmetic of Dynamical Systems*, GTM 241, Springer, 2007, Chapters 2 and 6.
-/

public section

open IsLocalRing

namespace WeierstrassCurve

section Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

private theorem max_valuation_orderTwoFormDoubling_eq_one {c : K} (hdisc : v (c ^ 4 - 64) = 1)
    {w : K × K} (hw : max (v w.1) (v w.2) = 1) :
    max (v (orderTwoFormDoubling c w).1) (v (orderTwoFormDoubling c w).2) = 1 := by
  lift c to v.integer using
    v.map_le_one_of_map_pow_sub_le_one four_ne_zero hdisc.le (ofNat_mem v.integer 64)
  have hres : residue v.integer c ^ 4 - 64 ≠ 0 := by
    have hval : v ((c ^ 4 - 64 : v.integer) : K) = 1 := by exact_mod_cast hdisc
    simpa only [map_sub, map_pow, map_ofNat] using
      mt (Valuation.integer.residue_eq_zero_iff_valuation_lt_one v).mp hval.not_lt
  let u : v.integer × v.integer :=
    (⟨w.1, (le_max_left _ _).trans hw.le⟩, ⟨w.2, (le_max_right _ _).trans hw.le⟩)
  have hw_eq : w = Prod.map v.integer.subtype v.integer.subtype u := rfl
  replace hw : max (v (u.1 : K)) (v (u.2 : K)) = 1 := hw
  rw [Valuation.integer.max_valuation_eq_one_iff_prodMap_residue_ne_zero] at hw
  rw [hw_eq, ← Subring.subtype_apply c, ← map_orderTwoFormDoubling]
  simp only [Prod.map_fst, Prod.map_snd, Subring.subtype_apply]
  rw [Valuation.integer.max_valuation_eq_one_iff_prodMap_residue_ne_zero, map_orderTwoFormDoubling]
  exact mt (eq_zero_of_orderTwoFormDoubling_eq_zero hres) hw

/-- If `c⁴ - 64` is a unit for a valuation `v`, then `orderTwoFormDoubling c` raises the maximum
valuation of a pair to the fourth power. -/
theorem max_valuation_orderTwoFormDoubling {c : K} (hdisc : v (c ^ 4 - 64) = 1) (w : K × K) :
    max (v (orderTwoFormDoubling c w).1) (v (orderTwoFormDoubling c w).2) =
      max (v w.1) (v w.2) ^ 4 := by
  obtain ⟨a, ha⟩ : ∃ a : K, max (v w.1) (v w.2) = v a :=
    (max_choice (v w.1) (v w.2)).elim (fun h ↦ ⟨w.1, h⟩) (fun h ↦ ⟨w.2, h⟩)
  obtain rfl | ha_ne := eq_or_ne a 0
  · have h0 : w = 0 := by
      rw [map_zero] at ha
      ext
      · exact v.zero_iff.mp (le_antisymm ((le_max_left _ _).trans ha.le) zero_le)
      · exact v.zero_iff.mp (le_antisymm ((le_max_right _ _).trans ha.le) zero_le)
    simp [h0]
  · have hva : v a ≠ 0 := mt v.zero_iff.mp ha_ne
    have hunit : max (v (a⁻¹ • w).1) (v (a⁻¹ • w).2) = 1 := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, map_inv₀,
        ← mul_max, ha, inv_mul_cancel₀ hva]
    have hsmul : orderTwoFormDoubling c w = a ^ 4 • orderTwoFormDoubling c (a⁻¹ • w) := by
      rw [← orderTwoFormDoubling_smul, smul_inv_smul₀ ha_ne]
    rw [hsmul]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, map_pow,
      ← mul_max, max_valuation_orderTwoFormDoubling_eq_one v hdisc hunit, mul_one, ha]

/-- Projective separation criterion for `orderTwoFormDoubling`: if `c` is `v`-integral, `w` and
`w'` are `v`-integral pairs with `w'` primitive (`max (v w'.1) (v w'.2) = 1`), and `j` iterates of
`orderTwoFormDoubling c` send `w` to a primitive pair `(0, *)` and `w'` to a pair `(*, 0)`, then
the determinant `w.1 * w'.2 - w.2 * w'.1` is a `v`-unit. -/
theorem _root_.Valuation.det_eq_one_of_iterate_orderTwoFormDoubling {c : K} (hc : v c ≤ 1)
    {w w' : K × K} (hw : max (v w.1) (v w.2) ≤ 1) (hw' : max (v w'.1) (v w'.2) = 1) {j : ℕ}
    (hval : max (v ((orderTwoFormDoubling c)^[j] w).1)
      (v ((orderTwoFormDoubling c)^[j] w).2) = 1)
    (hfst : ((orderTwoFormDoubling c)^[j] w).1 = 0)
    (hsnd : ((orderTwoFormDoubling c)^[j] w').2 = 0) :
    v (w.1 * w'.2 - w.2 * w'.1) = 1 := by
  lift c to v.integer using hc
  let red : v.integer × v.integer → ResidueField v.integer × ResidueField v.integer :=
    Prod.map (residue v.integer) (residue v.integer)
  let u : v.integer × v.integer :=
    (⟨w.1, (le_max_left _ _).trans hw⟩, ⟨w.2, (le_max_right _ _).trans hw⟩)
  let u' : v.integer × v.integer :=
    (⟨w'.1, (le_max_left _ _).trans hw'.le⟩, ⟨w'.2, (le_max_right _ _).trans hw'.le⟩)
  have hu : w = Prod.map v.integer.subtype v.integer.subtype u := rfl
  have hu' : w' = Prod.map v.integer.subtype v.integer.subtype u' := rfl
  rw [hu, ← Subring.subtype_apply c, ← map_iterate_orderTwoFormDoubling] at hval hfst
  rw [hu', ← Subring.subtype_apply c, ← map_iterate_orderTwoFormDoubling] at hsnd
  let d : v.integer := u.1 * u'.2 - u.2 * u'.1
  have hd : (d : K) = w.1 * w'.2 - w.2 * w'.1 := rfl
  rw [← hd]
  refine le_antisymm d.property (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨a, ha⟩ : ∃ a : ResidueField v.integer, a • red u' = red u := by
    refine (AlternatingMap.map_eq_zero_iff_exists_smul_eq (by simp [Module.finrank_prod])
      (Module.Basis.finTwoProd (ResidueField v.integer)).det_ne_zero
      ((Valuation.integer.max_valuation_eq_one_iff_prodMap_residue_ne_zero v).mp hw') _).mp ?_
    rw [Module.Basis.det_finTwoProd_apply]
    have hd0 : residue v.integer d = 0 :=
      (Valuation.integer.residue_eq_zero_iff_valuation_lt_one v).mpr hlt
    have hneg : (red u').1 * (red u).2 - (red u').2 * (red u).1 = -(residue v.integer d) := by
      simp only [red, d, Prod.map_fst, Prod.map_snd, map_sub, map_mul]
      ring
    rw [hneg, hd0, neg_zero]
  have hiter : red ((orderTwoFormDoubling c)^[j] u) =
      a ^ (4 ^ j) • red ((orderTwoFormDoubling c)^[j] u') := by
    simp only [red, map_iterate_orderTwoFormDoubling] at ha ⊢
    rw [← ha, iterate_orderTwoFormDoubling_smul]
  have hzero : red ((orderTwoFormDoubling c)^[j] u) = 0 := by
    simp only [Prod.map_fst, Prod.map_snd, Subring.subtype_apply, ZeroMemClass.coe_eq_zero]
      at hfst hsnd
    ext
    · simp [red, hfst]
    · simp [hiter, red, hsnd]
  exact (Valuation.integer.max_valuation_eq_one_iff_prodMap_residue_ne_zero v).mp
    (by simpa using hval) hzero

end Valuation

section SeminormedCommRing

/-- Over an ultrametric seminormed commutative ring with multiplicative seminorm, any point `(x, y)`
on `orderTwoForm a` (`y² + a x y = x³ + x`) with `‖a‖ ≤ 1` and `‖x‖ ≤ 1` satisfies `‖y‖ ≤ 1`. -/
theorem norm_y_le_one_of_orderTwoForm_equation {R : Type*} [SeminormedCommRing R]
    [NormMulClass R] [IsUltrametricDist R] {a x y : R} (ha : ‖a‖ ≤ 1) (hx : ‖x‖ ≤ 1)
    (hE : (orderTwoForm a).toAffine.Equation x y) : ‖y‖ ≤ 1 := by
  have hcurve : y ^ 2 = -(a * x) * y + (x ^ 3 + x) := by
    have heq := (orderTwoForm_equation_iff a x y).mp hE
    linear_combination heq
  by_contra! hlt
  have hlin : ‖-(a * x) * y‖ ≤ ‖y‖ := by
    rw [norm_mul, norm_neg, norm_mul]
    calc ‖a‖ * ‖x‖ * ‖y‖ ≤ 1 * 1 * ‖y‖ := by gcongr
      _ = ‖y‖ := by ring
  have hcube : ‖x ^ 3‖ ≤ 1 := by
    rw [show x ^ 3 = x * (x * x) by ring, norm_mul, norm_mul]
    calc ‖x‖ * (‖x‖ * ‖x‖) ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by ring
  have hconst : ‖x ^ 3 + x‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hcube hx)
  have hsq : ‖y‖ ^ 2 ≤ ‖y‖ := by
    rw [sq, ← norm_mul, ← sq, hcurve]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hlin (hconst.trans hlt.le))
  exact (lt_self_pow₀ hlt one_lt_two).not_ge hsq

end SeminormedCommRing

section NormedField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Over an ultrametric normed field, if `c⁴ - 64` is a unit (`‖c⁴ - 64‖ = 1`), then
`orderTwoFormDoubling c` raises the maximum norm of a pair to the fourth power. -/
theorem norm_orderTwoFormDoubling {c : K} (hdisc : ‖c ^ 4 - 64‖ = 1) (w : K × K) :
    ‖orderTwoFormDoubling c w‖ = ‖w‖ ^ 4 := by
  have h := max_valuation_orderTwoFormDoubling (NormedField.valuation (K := K))
    (NNReal.coe_inj.mp (by simpa only [NormedField.valuation_apply, coe_nnNorm, NNReal.coe_one]
      using hdisc)) w
  simpa only [NormedField.valuation_apply, ← Prod.nnNorm_def, NNReal.coe_pow, coe_nnNorm]
    using congrArg NNReal.toReal h

/-- Over an ultrametric normed field, if `‖c⁴ - 64‖ = 1`, then the `k`-th iterate of
`orderTwoFormDoubling c` raises the maximum norm of a pair to the power `4 ^ k`. -/
theorem norm_iterate_orderTwoFormDoubling {c : K} (hdisc : ‖c ^ 4 - 64‖ = 1) (w : K × K)
    (k : ℕ) : ‖(orderTwoFormDoubling c)^[k] w‖ = ‖w‖ ^ 4 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', norm_orderTwoFormDoubling hdisc, ih, ← pow_mul, ← pow_succ]

/-- Over an ultrametric normed field, if `c` is integral (`‖c‖ ≤ 1`), `w` and `w'` are integral
pairs with `‖w'‖ = 1`, and `j` iterates of `orderTwoFormDoubling c` send `w` to a pair `(0, *)` of
norm `1` and `w'` to a pair `(*, 0)`, then `‖w.1 * w'.2 - w.2 * w'.1‖ = 1`. -/
theorem norm_det_eq_one_of_iterate_orderTwoFormDoubling {c : K} (hc : ‖c‖ ≤ 1) {w w' : K × K}
    (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ = 1) {j : ℕ} (hnorm : ‖(orderTwoFormDoubling c)^[j] w‖ = 1)
    (hfst : ((orderTwoFormDoubling c)^[j] w).1 = 0)
    (hsnd : ((orderTwoFormDoubling c)^[j] w').2 = 0) :
    ‖w.1 * w'.2 - w.2 * w'.1‖ = 1 := by
  have h := (NormedField.valuation (K := K)).det_eq_one_of_iterate_orderTwoFormDoubling
    (by rwa [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one])
    (by rwa [NormedField.valuation_apply, NormedField.valuation_apply, ← Prod.nnNorm_def,
      ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one])
    (by rwa [NormedField.valuation_apply, NormedField.valuation_apply, ← Prod.nnNorm_def,
      ← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one])
    (by rwa [NormedField.valuation_apply, NormedField.valuation_apply, ← Prod.nnNorm_def,
      ← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one])
    hfst hsnd
  simpa only [NormedField.valuation_apply, coe_nnNorm, NNReal.coe_one] using
    congrArg NNReal.toReal h

end NormedField

end WeierstrassCurve

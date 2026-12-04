/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.OrderTwoForm.Doubling
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# Non-archimedean good reduction of the quartic doubling forms

Over a field `K` equipped with a valuation `v` (and in particular over any ultrametric normed
field `K`), if `c⁴ - 64` is a unit (`v (c⁴ - 64) = 1`), then `c` is automatically integral and the
quartic doubling forms `WeierstrassCurve.orderTwoFormDoubling c` raise the maximum valuation (or
norm) of a pair to the fourth power (`WeierstrassCurve.max_valuation_orderTwoFormDoubling`,
`WeierstrassCurve.norm_orderTwoFormDoubling`).

## Provenance

Adapted and generalized from `New.norm_doublingForms` in `grh-lean`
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

private theorem residue_eq_zero_iff_lt_one {a : v.integer} :
    residue v.integer a = 0 ↔ v a < 1 := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
    Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers v),
    a.property.lt_iff_ne]
  exact Iff.rfl

private theorem map_residue_eq_zero_iff {u : v.integer × v.integer} :
    Prod.map (residue v.integer) (residue v.integer) u = 0 ↔ max (v u.1) (v u.2) < 1 := by
  simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, Prod.fst_zero, Prod.snd_zero,
    residue_eq_zero_iff_lt_one, max_lt_iff]

private theorem exists_eq_map_subtype {w : K × K} (hw : max (v w.1) (v w.2) ≤ 1) :
    ∃ u : v.integer × v.integer, w = Prod.map v.integer.subtype v.integer.subtype u :=
  ⟨(⟨w.1, (le_max_left _ _).trans hw⟩, ⟨w.2, (le_max_right _ _).trans hw⟩), rfl⟩

private theorem max_valuation_map_subtype_eq_one_iff {u : v.integer × v.integer} :
    max (v (Prod.map v.integer.subtype v.integer.subtype u).1)
        (v (Prod.map v.integer.subtype v.integer.subtype u).2) = 1 ↔
      Prod.map (residue v.integer) (residue v.integer) u ≠ 0 := by
  have hle : max (v u.1) (v u.2) ≤ 1 := max_le u.1.property u.2.property
  have h : max (v u.1) (v u.2) = 1 ↔ Prod.map (residue v.integer) (residue v.integer) u ≠ 0 := by
    rw [Ne, map_residue_eq_zero_iff, hle.lt_iff_ne, not_not]
  simpa only [Prod.map_fst, Prod.map_snd, Subring.subtype_apply] using h

private theorem valuation_le_one_of_disc_eq_one {c : K} (hdisc : v (c ^ 4 - 64) = 1) :
    v c ≤ 1 := by
  have hpow : v c ^ 4 ≤ 1 := by
    calc v c ^ 4 = v ((c ^ 4 - 64) + 64) := by rw [← map_pow, sub_add_cancel]
      _ ≤ max (v (c ^ 4 - 64)) (v (64 : K)) := v.map_add _ _
      _ ≤ 1 := max_le hdisc.le (ofNat_mem v.integer 64)
  exact le_of_not_gt fun hgt ↦ (one_lt_pow₀ hgt (by decide : 4 ≠ 0)).not_ge hpow

private theorem max_valuation_orderTwoFormDoubling_eq_one {c : K} (hdisc : v (c ^ 4 - 64) = 1)
    {w : K × K} (hw : max (v w.1) (v w.2) = 1) :
    max (v (orderTwoFormDoubling c w).1) (v (orderTwoFormDoubling c w).2) = 1 := by
  lift c to v.integer using valuation_le_one_of_disc_eq_one v hdisc
  have hres : residue v.integer c ^ 4 - 64 ≠ 0 := by
    have hval : v ((c ^ 4 - 64 : v.integer) : K) = 1 := by exact_mod_cast hdisc
    simpa only [map_sub, map_pow, map_ofNat] using
      mt (residue_eq_zero_iff_lt_one v).mp hval.not_lt
  obtain ⟨u, rfl⟩ := exists_eq_map_subtype v hw.le
  rw [max_valuation_map_subtype_eq_one_iff] at hw
  rw [← Subring.subtype_apply c, ← map_orderTwoFormDoubling,
    max_valuation_map_subtype_eq_one_iff, map_orderTwoFormDoubling]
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
    have hmono (x : Γ₀) : Monotone (x * ·) := fun _ _ h ↦ mul_le_mul_right h x
    have hunit : max (v (a⁻¹ • w).1) (v (a⁻¹ • w).2) = 1 := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, map_inv₀,
        ← (hmono (v a)⁻¹).map_max, ha, inv_mul_cancel₀ hva]
    have hsmul : orderTwoFormDoubling c w = a ^ 4 • orderTwoFormDoubling c (a⁻¹ • w) := by
      rw [← orderTwoFormDoubling_smul, smul_inv_smul₀ ha_ne]
    rw [hsmul]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, map_pow,
      ← (hmono (v a ^ 4)).map_max, max_valuation_orderTwoFormDoubling_eq_one v hdisc hunit,
      mul_one, ha]

end Valuation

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

end NormedField

end WeierstrassCurve

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung.Lattice
public import TauCeti.NumberTheory.NumberField.TotallyPositive

import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.NumberTheory.NumberField.Quadratic.Basic

/-!
# Totally positive multiplier units of a lattice in a real quadratic field

For a subgroup `M` of a field `F`, the **totally positive multiplier units** of `M` are the totally
positive `u ∈ Fˣ` with `u M = M`. When `F` is a real quadratic field and `M` is the translation
lattice of a cusp of a Hilbert modular surface, the stabilizer of the cusp acts on `M` through a
subgroup of finite index in this group.

This file computes them from the Hirzebruch–Jung continued fraction. If `M = ℤx + ℤy` with `x / y`
reduced, then the product `w₁ ⋯ w_d` of the complete quotients of `x / y` over one period is
greater than `1` at the first embedding and generates the group of totally positive multiplier
units of `M`. In particular this group is infinite cyclic.

## Main definitions

* `Submodule.multiplierUnits`: the subgroup of totally positive `u ∈ Fˣ` with `u M = M`.

## Main statements

* `Submodule.multiplierUnits_smul`: the totally positive multiplier units of `a M` and `M` agree.
* `TauCeti.HirzebruchJung.IsReduced.mem_periodicPts_of_finrank_eq_two`: in a quadratic field every
  reduced element is periodic.
* `TauCeti.HirzebruchJung.IsReduced.multiplierUnits_span_eq_zpowers`: the product of the complete
  quotients over one period generates the totally positive multiplier units.
* `TauCeti.HirzebruchJung.IsOriented.exists_isReduced_span_eq_of_finrank_eq_two` and
  `TauCeti.HirzebruchJung.IsOriented.isRotated_hjPeriod_of_finrank_eq_two`: every lattice in a real
  quadratic field has an oriented basis with reduced quotient, and the period of that quotient
  depends only on the lattice up to cyclic rotation.

## References

* F. Hirzebruch, *Hilbert modular surfaces*, Enseign. Math. 19 (1973), 183–281, §2.5.
* G. van der Geer, *Hilbert Modular Surfaces*, Springer, 1988, Chapter II, §2.
-/

public section

open Function Module NumberField Submodule
open scoped Pointwise

namespace Submodule

variable {F : Type*} [Field F]

/-- The **totally positive multiplier units** of an additive subgroup `M` of a field `F`: the
totally positive `u ∈ Fˣ` with `u M = M`. For a lattice `M` in a totally real field these are the
totally positive units of the ring `{a | a M ⊆ M}` of multipliers of `M`. -/
noncomputable def multiplierUnits (M : Submodule ℤ F) : Subgroup Fˣ :=
  totallyPositiveUnits ⊓ MulAction.stabilizer Fˣ M

theorem mem_multiplierUnits_iff_smul_eq {M : Submodule ℤ F} {u : Fˣ} :
    u ∈ M.multiplierUnits ↔ IsTotallyPositive (u : F) ∧ u • M = M := by
  rw [multiplierUnits, Subgroup.mem_inf, mem_totallyPositiveUnits, MulAction.mem_stabilizer_iff]

@[simp]
theorem mem_multiplierUnits {M : Submodule ℤ F} {u : Fˣ} :
    u ∈ M.multiplierUnits ↔ IsTotallyPositive (u : F) ∧ ∀ m : F, m ∈ M ↔ (u : F) * m ∈ M := by
  rw [multiplierUnits, Subgroup.mem_inf, mem_totallyPositiveUnits, mem_stabilizer_units_iff]
  refine and_congr_right fun _ => ⟨fun h m => ⟨h.1 m, fun hm => ?_⟩,
    fun h => ⟨fun m hm => (h m).1 hm, fun m hm => (h _).2 (by simpa using hm)⟩⟩
  simpa using h.2 _ hm

/-- Scaling a lattice does not change its totally positive multiplier units. -/
@[simp]
theorem multiplierUnits_smul (a : Fˣ) (M : Submodule ℤ F) :
    (a • M).multiplierUnits = M.multiplierUnits := by
  rw [multiplierUnits, multiplierUnits, MulAction.stabilizer_smul_eq_right]

end Submodule

namespace TauCeti.HirzebruchJung

variable {F : Type*} [Field F] [NumberField F] {v₁ v₂ : F →+* ℝ} {w x y x' y' : F}

/-- In a quadratic field, the Hirzebruch–Jung stream of every reduced element is purely
periodic. -/
theorem IsReduced.mem_periodicPts_of_finrank_eq_two (h : IsReduced v₁ v₂ w)
    (hF : finrank ℚ F = 2) : w ∈ periodicPts (hjStep v₁) := by
  obtain ⟨A, B, C, hA, hw⟩ := exists_int_mul_sq_add_mul_add_eq_zero hF w
  exact h.mem_periodicPts hA hw

omit [NumberField F] in
private theorem units_smul_span_pair (u : Fˣ) (x y : F) :
    u • span ℤ {x, y} = span ℤ {(u : F) * x, (u : F) * y} := by
  rw [Units.smul_def, smul_span, Set.smul_set_insert, Set.smul_set_singleton, smul_eq_mul,
    smul_eq_mul]

/-- The case `y = 1` of `TauCeti.HirzebruchJung.IsReduced.multiplierUnits_span_eq_zpowers`. -/
private theorem multiplierUnits_span_pair_one (hF : finrank ℚ F = 2)
    (h : IsReduced v₁ v₂ (w / 1)) :
    (span ℤ {w, 1}).multiplierUnits = Subgroup.zpowers h.periodUnit := by
  have hv : v₁ ≠ v₂ := fun hv => h.map_ne (by rw [hv])
  have hper := h.mem_periodicPts_of_finrank_eq_two hF
  refine le_antisymm (fun u hu => ?_) ?_
  · -- A multiplier unit `u` carries the reduced basis `(w, 1)` to the reduced basis `(u w, u)`.
    obtain ⟨hpos, hstab⟩ := mem_multiplierUnits_iff_smul_eq.1 hu
    obtain ⟨hu₁, hu₂⟩ := (isTotallyPositive_iff_of_finrank_eq_two hF hv).1 hpos
    have hquot : (u : F) * w / (u * 1) = w / 1 := mul_div_mul_left _ _ u.ne_zero
    rw [units_smul_span_pair] at hstab
    obtain ⟨j, n, hj, hun⟩ := h.exists_hjStream_eq_of_span_eq (by simp) (by simp) hper
      (by rwa [hquot]) (by rwa [mul_one]) (by rwa [mul_one]) hstab
    -- The quotient is unchanged, so `j` is a multiple of the period and `u` is a power of `ε`.
    rw [hquot, hjStream_eq_iterate] at hj
    obtain ⟨k, rfl⟩ := IsPeriodicPt.minimalPeriod_dvd (f := hjStep v₁) (n := j) hj.symm
    rw [← length_hjPeriod, mul_comm _ k, hjQuotientProd_mul_length_hjPeriod, ← h.val_periodUnit,
      mul_one, mul_one] at hun
    refine Subgroup.mem_zpowers_iff.2 ⟨(n : ℤ) - k, Units.ext ?_⟩
    rw [hun, zpow_sub, zpow_natCast, zpow_natCast, ← div_eq_mul_inv, Units.val_div_eq_div_val,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  · rw [Subgroup.zpowers_le, mem_multiplierUnits_iff_smul_eq, units_smul_span_pair,
      isTotallyPositive_iff_of_finrank_eq_two hF hv]
    exact ⟨⟨zero_lt_one.trans (h.one_lt_map_periodUnit hper), h.map_periodUnit_pos⟩,
      by simpa using h.span_periodUnit_pow_mul 1⟩

/-- **The fundamental multiplier of a Hirzebruch–Jung period.** Let `x / y` be a reduced element
of a quadratic field. The product of the complete quotients of `x / y` over one period generates
the group of totally positive units `u` with `u M = M`, for the lattice `M = ℤx + ℤy`. By
`TauCeti.HirzebruchJung.IsReduced.one_lt_map_periodUnit` it is the generator that is greater than
`1` at `v₁`. -/
theorem IsReduced.multiplierUnits_span_eq_zpowers (h : IsReduced v₁ v₂ (x / y))
    (hF : finrank ℚ F = 2) :
    (span ℤ {x, y}).multiplierUnits = Subgroup.zpowers h.periodUnit := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact h.notMem_range_ratCast ⟨0, by simp⟩
  have h₁ : IsReduced v₁ v₂ (x / y / 1) := by rwa [div_one]
  have hunit : h₁.periodUnit = h.periodUnit := Units.ext (by simp)
  have hspan : span ℤ {x, y} = Units.mk0 y hy • span ℤ {x / y, 1} := by
    rw [units_smul_span_pair, Units.val_mk0, mul_div_cancel₀ x hy, mul_one]
  rw [hspan, multiplierUnits_smul, multiplierUnits_span_pair_one hF h₁, hunit]

/-- **Existence of reduced bases in a quadratic field.** Every oriented pair generates the same
subgroup as an oriented pair with reduced quotient. -/
theorem IsOriented.exists_isReduced_span_eq_of_finrank_eq_two (h : IsOriented v₁ v₂ x y)
    (hF : finrank ℚ F = 2) :
    ∃ x' y', IsOriented v₁ v₂ x' y' ∧ IsReduced v₁ v₂ (x' / y') ∧
      span ℤ {x', y'} = span ℤ {x, y} := by
  obtain ⟨A, B, C, hA, hw⟩ := exists_int_mul_sq_add_mul_add_eq_zero hF (x / y)
  exact h.exists_isReduced_span_eq hA hw

/-- **The period of a lattice in a quadratic field.** Two oriented bases of the same lattice with
reduced quotients have the same Hirzebruch–Jung period up to cyclic rotation. -/
theorem IsOriented.isRotated_hjPeriod_of_finrank_eq_two (ho : IsOriented v₁ v₂ x y)
    (h : IsReduced v₁ v₂ (x / y)) (ho' : IsOriented v₁ v₂ x' y')
    (h' : IsReduced v₁ v₂ (x' / y')) (hspan : span ℤ {x', y'} = span ℤ {x, y})
    (hF : finrank ℚ F = 2) : hjPeriod v₁ (x / y) ~r hjPeriod v₁ (x' / y') :=
  ho.isRotated_hjPeriod h (h.mem_periodicPts_of_finrank_eq_two hF) ho' h' hspan

end TauCeti.HirzebruchJung

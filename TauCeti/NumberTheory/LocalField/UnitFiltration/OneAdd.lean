/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RingTheory.Valuation.ValuativeRel.Basic
/-! # The depth of `1 + t ^ n` for a uniformizer `t` and positive `n` -/
public section
open ValuativeRel
namespace TauCeti.IsUniformizer
/-- For a uniformizer `t` and positive `n`, the unit `1 + t ^ n` has depth exactly `n`. -/
theorem one_add_pow_mem_unitFiltration_iff {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {t : Kˣ} (ht : IsUniformizer K t)
    {n i : ℕ} (hn : n ≠ 0) :
    Units.mk0 _ (one_add_pow_ne_zero_of_valuation_lt_one
      (ht.valuation_eq.trans_lt uniformizer_lt_one) hn) ∈ unitFiltration K i ↔ i ≤ n := by
  obtain ⟨π, hπ, he⟩ := (isUniformizer_iff_exists_irreducible K t).mp ht
  have hv : valuation K ((t : K) ^ n) < 1 := by
    rw [map_pow, ht.valuation_eq]
    exact pow_lt_one₀ zero_le uniformizer_lt_one hn
  rw [mem_unitFiltration_iff_valuation_le hπ, Units.val_mk0, (valuation K).map_one_add_of_lt hv,
    and_iff_right rfl, add_sub_cancel_left, map_pow, he, ht.valuation_eq,
    pow_le_pow_iff_right_of_lt_one₀ uniformizer_pos uniformizer_lt_one]
end TauCeti.IsUniformizer

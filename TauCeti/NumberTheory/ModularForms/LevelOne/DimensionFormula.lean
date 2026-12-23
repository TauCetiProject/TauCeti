/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Level-one forms: odd-weight vanishing, the dimension formula and `E₄`

Mathlib's `Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula` proves that every level-one
modular form of odd weight vanishes (`ModularForm.levelOne_odd_weight_eq_zero`), and computes the
dimension of the space of level-one modular forms of even weight
(`ModularForm.dimension_level_one`). This file records the `CuspForm` companions: the first via the
injective inclusion `CuspForm.toModularFormₗ`, the second from the decomposition
`dim M_k = 1 + dim S_k` (`ModularForm.rank_eq_one_add_rank_cuspForm`) in weight `k ≥ 3`. It also
records that the Eisenstein series `E₄` spans the modular forms of weight `4`, which form a line
(`ModularForm.levelOne_weight_four_rank_one`).

## Main results

* `CuspForm.levelOne_odd_weight_eq_zero`: every cusp form of odd weight on `SL(2, ℤ)` is zero.
* `CuspForm.dimension_level_one`: for even `k`, `dim S_k(SL(2, ℤ))` is `⌊k / 12⌋ - 1` if
  `k ≡ 2 (mod 12)` and `⌊k / 12⌋` otherwise.
* `ModularForm.span_singleton_E₄_eq_top`: `E₄` spans the modular forms of weight `4` on
  `SL(2, ℤ)`.
* `TauCeti.subsingleton_cuspForm_Gamma1_of_eq_one`: when there are no nonzero cusp forms of weight
  `k` on `SL(2, ℤ)`, there are none on `Γ₁(M)` for any level `M` equal to `1`.
-/

public section

open Module CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace CuspForm

/-- A level-one cusp form of odd weight is zero, the `CuspForm` companion to
`ModularForm.levelOne_odd_weight_eq_zero`. -/
theorem levelOne_odd_weight_eq_zero {k : ℤ} (hk : Odd k) (f : CuspForm 𝒮ℒ k) : f = 0 :=
  toModularFormₗ_injective (ModularForm.levelOne_odd_weight_eq_zero hk f)

/-- **The dimension formula for level-one cusp forms of even weight**: `dim S_k(SL(2, ℤ))` is
`⌊k / 12⌋ - 1` if `k ≡ 2 (mod 12)` and `⌊k / 12⌋` otherwise. This is the `CuspForm` companion to
`ModularForm.dimension_level_one`; in weights below `12` both sides vanish. -/
theorem dimension_level_one (k : ℕ) (hk2 : Even k) :
    finrank ℂ (CuspForm 𝒮ℒ k) = if k ≡ 2 [MOD 12] then k / 12 - 1 else k / 12 := by
  rcases lt_or_ge k 12 with hk | hk
  · -- below weight twelve there are no cusp forms
    rw [finrank_eq_zero_of_rank_eq_zero (rank_eq_zero_of_weight_lt_twelve (by exact_mod_cast hk)),
      Nat.div_eq_of_lt hk]
    simp
  · -- `dim M_k = 1 + dim S_k`, with `dim M_k` given by `ModularForm.dimension_level_one`
    have : FiniteDimensional ℂ (CuspForm 𝒮ℒ k) := .of_injective _ toModularFormₗ_injective
    have hMS := ModularForm.rank_eq_one_add_rank_cuspForm (k := k) (by omega) hk2
    rw [← finrank_eq_rank, ← finrank_eq_rank] at hMS
    norm_cast at hMS
    have hM := finrank_eq_of_rank_eq (ModularForm.dimension_level_one k hk2)
    split_ifs at hM ⊢ <;> omega

end CuspForm

namespace ModularForm

/-- **`E₄` spans the modular forms of weight `4` and level one**: they form a line
(`ModularForm.levelOne_weight_four_rank_one`), and `E₄` is not zero. -/
theorem span_singleton_E₄_eq_top : ℂ ∙ E₄ = ⊤ :=
  (Submodule.span_singleton_eq_top_iff _ _).2 <|
    (finrank_eq_one_iff_of_ne_zero' _ (EisensteinSeries.E_ne_zero _ ⟨2, rfl⟩)).1
      (rank_eq_one_iff_finrank_eq_one.1 levelOne_weight_four_rank_one)

end ModularForm

namespace TauCeti

/-- **Level-one vanishing on `Γ₁(M)` with `M = 1`.** The image of `Γ₁(1)` in `GL(2, ℝ)` is
`SL(2, ℤ)` (`TauCeti.Gamma1_one_map_eq_SL`), so the cusp forms on it vanish whenever those on
`SL(2, ℤ)` do. The level is a variable equal to `1`, rather than `1` itself, so that the statement
applies to a level such as `N / N` that is `1` only propositionally. -/
theorem subsingleton_cuspForm_Gamma1_of_eq_one {k : ℤ} [Subsingleton (CuspForm 𝒮ℒ k)] {M : ℕ}
    (hM : M = 1) : Subsingleton (CuspForm ((Gamma1 M).map (mapGL ℝ)) k) := by
  subst hM
  rw [Gamma1_one_map_eq_SL]
  infer_instance

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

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
* `CuspForm.twelve_le_weight_of_ne_zero`: a nonzero cusp form on `SL(2, ℤ)` has weight at least
  `12`.
* `CuspForm.dimension_level_one`: for even `k`, `dim S_k(SL(2, ℤ))` is `⌊k / 12⌋ - 1` if
  `k ≡ 2 (mod 12)` and `⌊k / 12⌋` otherwise.
* `CuspForm.subsingleton_weight_fourteen`: there are no nonzero cusp forms of weight `14` on
  `SL(2, ℤ)`.
* `ModularForm.eq_coeff_zero_smul`, `ModularForm.eq_smul_E`: in a weight without nonzero cusp
  forms, every modular form on `SL(2, ℤ)` is its constant term times any given form with constant
  term `1`, for example the normalized Eisenstein series in weight `k ≥ 3`.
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

/-- A nonzero level-one cusp form has weight at least `12`, since `S_k(SL(2, ℤ)) = 0` for
`k < 12` (`CuspForm.rank_eq_zero_of_weight_lt_twelve`). -/
theorem twelve_le_weight_of_ne_zero {k : ℤ} {f : CuspForm 𝒮ℒ k} (hf : f ≠ 0) : 12 ≤ k := by
  by_contra! hk
  exact hf (rank_zero_iff_forall_zero.mp (rank_eq_zero_of_weight_lt_twelve hk) f)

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

/-- There are no nonzero cusp forms of weight `14` and level one: division by the discriminant
identifies them with the modular forms of weight `2`. -/
theorem subsingleton_weight_fourteen : Subsingleton (CuspForm 𝒮ℒ 14) :=
  rank_zero_iff.1 (discriminantEquiv.rank_eq.trans ModularForm.levelOne_weight_two_rank_zero)

end CuspForm

namespace ModularForm

/-- **`E₄` spans the modular forms of weight `4` and level one**: they form a line
(`ModularForm.levelOne_weight_four_rank_one`), and `E₄` is not zero. -/
theorem span_singleton_E₄_eq_top : ℂ ∙ E₄ = ⊤ :=
  (Submodule.span_singleton_eq_top_iff _ _).2 <|
    (finrank_eq_one_iff_of_ne_zero' _ (EisensteinSeries.E_ne_zero _ ⟨2, rfl⟩)).1
      (rank_eq_one_iff_finrank_eq_one.1 levelOne_weight_four_rank_one)

open UpperHalfPlane in
/-- **Weights without cusp forms**: if there are no nonzero cusp forms of weight `k` on `SL(2, ℤ)`
and `g` is a modular form of weight `k` whose `q`-expansion has constant term `1`, then every
modular form `f` of weight `k` is `a₀(f) g`, where `a₀(f)` is the constant term of its
`q`-expansion. -/
theorem eq_coeff_zero_smul {k : ℤ} [Subsingleton (CuspForm 𝒮ℒ k)] (f g : ModularForm 𝒮ℒ k)
    (hg : (qExpansion 1 g).coeff 0 = 1) : f = (qExpansion 1 f).coeff 0 • g := by
  obtain ⟨h, hh⟩ := sub_smul_isCuspForm f g hg
  rw [Subsingleton.elim h 0, map_zero] at hh
  exact sub_eq_zero.1 hh.symm

open UpperHalfPlane in
/-- If there are no nonzero cusp forms of weight `k ≥ 3` on `SL(2, ℤ)`, then every modular form `f`
of weight `k` is `a₀(f) E_k`, where `a₀(f)` is the constant term of its `q`-expansion and `E_k` is
the normalized Eisenstein series. This applies in weights `4`, `6`, `8`, `10` and `14`; in odd
weights both sides vanish. -/
theorem eq_smul_E {k : ℕ} (hk : 3 ≤ k) [Subsingleton (CuspForm 𝒮ℒ k)]
    (f : ModularForm 𝒮ℒ k) : f = (qExpansion 1 f).coeff 0 • E hk := by
  rcases Nat.even_or_odd k with hk2 | hk2
  · exact eq_coeff_zero_smul f (E hk) (EisensteinSeries.E_qExpansion_coeff_zero hk hk2)
  · rw [levelOne_odd_weight_eq_zero hk2.natCast (E hk), smul_zero]
    exact levelOne_odd_weight_eq_zero hk2.natCast f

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

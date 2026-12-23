/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Exceptional pairs under change of width or modulus

At a fixed modulus `q`, `IsExceptionalPair.mono_width` widens the window because
`Real.log q` is nonnegative. For `k : ℕ`, `IsExceptionalPair.cutoff_lt_of_le_pow` shows that
the zero `β` of a width-`c` pair satisfies `1 - c₁ / log X < β` whenever `1 < X ≤ q ^ k`
and `c ≤ c₁ / k`.

When a progression is refined from modulus `m` to a multiple `M`, a real zero at level `m`
lying in the narrower exceptional window at level `M` must give an exceptional pair at `M`
whose character descends to `m`. If no pair at `M` descends, the exceptional zero at `m`
cannot deplete the scale-dependent lower bound for the coarse progression once
`log U ≥ log M / c`.

The exceptional term and its role in the relative prime-counting estimates are described by
P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970), 329–339.
For its use in quadratic twist selection, see Levent Alpöge's formalization of Dirichlet GRH
(<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

namespace DirichletCharacter

open Real

/-- A real zero `β` of a nonprincipal quadratic character `χ` in the exceptional window
`(1 - c / log q, 1)` for its modulus `q`. -/
structure IsExceptionalPair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (c β : ℝ) : Prop where
  /-- The character is not principal. -/
  ne_one : χ ≠ 1
  /-- The character is quadratic. -/
  sq_eq_one : χ ^ 2 = 1
  /-- The zero is above the lower endpoint of the window. -/
  cutoff_lt : 1 - c / log q < β
  /-- The continued L-function vanishes at `β`. -/
  LFunction_eq_zero : χ.LFunction β = 0

/-- An exceptional pair at width `c` remains exceptional at any width `c' ≥ c`. -/
theorem IsExceptionalPair.mono_width {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {c c' β : ℝ} (h : χ.IsExceptionalPair c β) (hc : c ≤ c') : χ.IsExceptionalPair c' β := by
  have hcutoff : 1 - c' / log (q : ℝ) ≤ 1 - c / log (q : ℝ) := by gcongr
  exact { h with cutoff_lt := hcutoff.trans_lt h.cutoff_lt }

/-- The real zero of an exceptional pair is strictly below one. -/
theorem IsExceptionalPair.lt_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {c β : ℝ}
    (h : χ.IsExceptionalPair c β) : β < 1 := by
  by_contra! hβ
  exact LFunction_ne_zero_of_one_le_re χ (.inl h.ne_one) (by simpa using hβ) h.LFunction_eq_zero

/-- An exceptional pair exists only at positive width. -/
theorem IsExceptionalPair.width_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {c β : ℝ}
    (h : χ.IsExceptionalPair c β) : 0 < c := by
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast three_le_level_of_ne_one h.ne_one
  have hlog : 0 < log (q : ℝ) := log_pos (by linarith)
  have : 0 < c / log (q : ℝ) := by linarith [h.cutoff_lt, h.lt_one]
  exact (div_pos_iff_of_pos_right hlog).mp this

/-- A zero in an exceptional window of width at most `log q` is positive. -/
theorem IsExceptionalPair.pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {c β : ℝ}
    (h : χ.IsExceptionalPair c β) (hc : c ≤ log q) : 0 < β := by
  have hdiv : c / log (q : ℝ) ≤ 1 := (div_le_iff₀ (h.width_pos.trans_le hc)).mpr (by simpa)
  linarith [h.cutoff_lt]

/-- For a width-`c` exceptional pair at level `q`, the zero `β` lies above `1 - c₁ / log X`
for every real `X` with `1 < X ≤ q ^ k` and every width `c₁` with `c ≤ c₁ / k`. -/
theorem IsExceptionalPair.cutoff_lt_of_le_pow {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {c c₁ β X : ℝ} {k : ℕ} (h : χ.IsExceptionalPair c β) (hc : c ≤ c₁ / k) (hX₁ : 1 < X)
    (hX : X ≤ (q : ℝ) ^ k) : 1 - c₁ / log X < β := by
  have hq : (3 : ℝ) ≤ q := by exact_mod_cast three_le_level_of_ne_one h.ne_one
  have hlogq : 0 < log (q : ℝ) := log_pos (by linarith)
  have hlogX : 0 < log X := log_pos hX₁
  have hlog_le : log X ≤ k * log (q : ℝ) := by
    rw [← log_pow]
    exact log_le_log (by linarith) hX
  have hk : 0 < (k : ℝ) := pos_of_mul_pos_left (hlogX.trans_le hlog_le) hlogq.le
  have hdiv : c / log (q : ℝ) ≤ c₁ / log X := by
    rw [div_le_div_iff₀ hlogq hlogX]
    calc c * log X ≤ c * (k * log (q : ℝ)) := mul_le_mul_of_nonneg_left hlog_le h.width_pos.le
      _ = c * k * log (q : ℝ) := (mul_assoc _ _ _).symm
      _ ≤ c₁ * log (q : ℝ) := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mp hc) hlogq.le
  exact lt_of_le_of_lt (sub_le_sub_left hdiv 1) h.cutoff_lt

/-- A coarse exceptional pair lifts to the finer modulus if its zero is in the finer window. -/
theorem IsExceptionalPair.changeLevel {m M : ℕ} [NeZero m] [NeZero M]
    {χ : DirichletCharacter ℂ m} {c β : ℝ} (h : χ.IsExceptionalPair c β) (hm : m ∣ M)
    (hβ : 1 - c / log M < β) : (χ.changeLevel hm).IsExceptionalPair c β := by
  refine ⟨fun he ↦ h.ne_one ((changeLevel_eq_one_iff hm).mp he), ?_, hβ, ?_⟩
  · rw [← map_pow, h.sq_eq_one, map_one]
  · rw [LFunction_changeLevel hm χ (.inl h.ne_one), h.LFunction_eq_zero, zero_mul]

/-- A nonzero exceptional zero of a lifted character gives an exceptional pair for the
original character, at the same width. -/
theorem IsExceptionalPair.of_changeLevel {m M : ℕ} [NeZero m] [NeZero M]
    {χ : DirichletCharacter ℂ m} {c β : ℝ} {hm : m ∣ M}
    (h : (χ.changeLevel hm).IsExceptionalPair c β) (hβ : β ≠ 0) : χ.IsExceptionalPair c β := by
  have hχ : χ ≠ 1 := fun he ↦ h.ne_one ((changeLevel_eq_one_iff hm).mpr he)
  have hm₃ : (3 : ℝ) ≤ m := by exact_mod_cast three_le_level_of_ne_one hχ
  have hmM : (m : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd (NeZero.pos M) hm
  have hlog : log (m : ℝ) ≤ log M := log_le_log (by linarith) hmM
  have hlm : 0 < log (m : ℝ) := log_pos (by linarith)
  have hdiv := div_le_div_of_nonneg_left h.width_pos.le hlm hlog
  refine ⟨hχ, changeLevel_injective hm ?_, by linarith [h.cutoff_lt], ?_⟩
  · rw [map_pow, map_one, h.sq_eq_one]
  · exact (LFunction_changeLevel_eq_zero_iff χ hm (by simpa using hβ) (.inl hχ)).mp
      h.LFunction_eq_zero

/-- At a nonzero `β`, a fine exceptional pair descends if and only if there is a coarse
exceptional pair at `β` and `β` clears the fine cutoff. -/
theorem exists_isExceptionalPair_factorsThrough_iff {m M : ℕ} [NeZero m] [NeZero M]
    (hm : m ∣ M) {c β : ℝ} (hβ₀ : β ≠ 0) :
    (∃ ψ : DirichletCharacter ℂ M, ψ.IsExceptionalPair c β ∧ ψ.FactorsThrough m) ↔
      (∃ χ : DirichletCharacter ℂ m, χ.IsExceptionalPair c β) ∧ 1 - c / log M < β := by
  constructor
  · rintro ⟨ψ, hψ, ⟨hd, χ, rfl⟩⟩
    exact ⟨⟨χ, hψ.of_changeLevel hβ₀⟩, hψ.cutoff_lt⟩
  · rintro ⟨⟨χ, hχ⟩, hβ⟩
    exact ⟨χ.changeLevel hm, hχ.changeLevel hm hβ, changeLevel_factorsThrough χ hm⟩

/-- If no fine-level exceptional pair with the same zero descends to `m`, the coarse zero
is at or below the fine cutoff. -/
theorem IsExceptionalPair.le_cutoff_of_no_descending_pair {m M : ℕ} [NeZero m] [NeZero M]
    {χ : DirichletCharacter ℂ m} {c β : ℝ} (h : χ.IsExceptionalPair c β) (hm : m ∣ M)
    (hM : ∀ ψ : DirichletCharacter ℂ M, ψ.IsExceptionalPair c β → ¬ ψ.FactorsThrough m) :
    β ≤ 1 - c / log M := by
  by_contra! hβ
  exact hM _ (h.changeLevel hm hβ) (changeLevel_factorsThrough χ hm)

/-- The depletion factor in the lower bound for the coarse progression is one if no fine
exceptional pair with the same zero descends and `log U ≥ log M / c`. -/
theorem IsExceptionalPair.min_one_gap_mul_log_eq_one {m M : ℕ} [NeZero m] [NeZero M]
    {χ : DirichletCharacter ℂ m} {c β U : ℝ} (h : χ.IsExceptionalPair c β) (hm : m ∣ M)
    (hM : ∀ ψ : DirichletCharacter ℂ M, ψ.IsExceptionalPair c β → ¬ ψ.FactorsThrough m)
    (hU : log M / c ≤ log U) : min 1 ((1 - β) * log U) = 1 := by
  have hc := h.width_pos
  have hm₃ : (3 : ℝ) ≤ m := by exact_mod_cast three_le_level_of_ne_one h.ne_one
  have hmM : (m : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd (NeZero.pos M) hm
  have hlogM : 0 < log (M : ℝ) := log_pos (by linarith)
  have hgap : c / log M ≤ 1 - β := by linarith [h.le_cutoff_of_no_descending_pair hm hM]
  apply min_eq_left
  calc
    1 = c / log M * (log M / c) := by field_simp
    _ ≤ (1 - β) * log U :=
      mul_le_mul hgap hU (div_nonneg hlogM.le hc.le) (sub_nonneg.mpr h.lt_one.le)

end DirichletCharacter

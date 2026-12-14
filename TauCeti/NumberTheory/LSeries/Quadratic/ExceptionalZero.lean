/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.DirichletCharacter.Primitive.Bundle
public import TauCeti.NumberTheory.LFunctions.Data.AnalyticConductor.Basic
public import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Modulus.Refinement
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Realization
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.DerivBound
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Dirichlet
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.LandauPage
import TauCeti.NumberTheory.LSeries.Quadratic.LandauSiegel

/-!
# Exceptional real zeros, conductor repulsion, and uniform quadratic zero gaps

For a positive width parameter `c > 0`, a real number `β` is a `c`-exceptional real zero of a
Dirichlet character `χ` of level `N` (`DirichletCharacter.IsExceptionalRealZero χ c β`) when
`1 < N`, `χ` is primitive, nonprincipal, and quadratic, `L(β, χ) = 0`, and
`1 - c / log N < β < 1`. A natural number `N` is a `c`-exceptional conductor
(`TauCeti.IsExceptionalConductor c N`) when some primitive nonprincipal quadratic character of
conductor `N` admits a `c`-exceptional real zero.

This file develops four families of results around the predicate:

* **Basic properties and boundary checks**: monotonicity in the width `c`, exclusion of `β = 1`,
  `β = 1 - c / log N`, `c ≤ 0`, `N ≤ 2`, and the principal character, together with the
  equivalence between `IsExceptionalRealZero` and primitive `DirichletCharacter.IsExceptionalPair`.
* **Comparison with the analytic conductor and classical zero-free region**: for a primitive
  character `χ` of conductor `N ≥ 2`, the analytic conductor at `0` satisfies
  `Q_an(χ, 0) ≤ 4 N` and `log Q_an(χ, 0) ≤ 3 log N`. Hence for `0 < c ≤ min (c₁ / 3) (log 3 / 2)`,
  a `c`-exceptional real zero lies in `(1 / 2, 1)`, falls inside the classical zero-free window
  for `Q_an(χ, 0)` and for `N * (|Im β| + 3)`, has positive analytic order for the entire
  completion, and inherits simplicity and uniqueness from
  `TauCeti.LFunctions.dirichletLFunction_zeroFreeRegion`.
* **Repulsion of exceptional conductors and unconditional emptiness**: from the Landau–Page
  two-real-zero inequality (`TauCeti.LFunctions.exists_min_lt_one_sub_div_log_of_real_zeros`),
  two distinct `c`-exceptional conductors `N₁ < N₂` at any width `c ≤ c₀ / 3` satisfy
  `N₁ ^ 2 < N₂` (`TauCeti.sq_lt_of_isExceptionalConductor_of_two_real_zero`). Independently,
  the uniform exclusion of Landau–Siegel zeros (`TauCeti.landau_siegel_exclusion`) implies that
  at width `c ≤ c_LS` no `c`-exceptional real zero or exceptional conductor exists at all.
* **Uniform quadratic real-zero gap**: dividing `TauCeti.landau_siegel_exclusion` and
  `TauCeti.exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero` by `log q` and applying the
  elementary inequality `log x ≤ x ^ ε / (e ε)` gives uniform gaps `c / log q ≤ 1 - β` and
  `c_ε q ^ (-ε) ≤ 1 - β` for primitive, arbitrary-level, and fundamental-discriminant quadratic
  characters.

## Main results

* `DirichletCharacter.IsExceptionalRealZero`, `TauCeti.IsExceptionalConductor`: the `c`-exceptional
  real zero and conductor predicates.
* `TauCeti.log_dirichletData_analyticConductorAt_zero_le_three_mul_log` and
  `TauCeti.exists_pos_meromorphicOrderAt_eq_one_and_subsingleton_isExceptionalRealZero`:
  analytic-conductor comparison, simplicity, and uniqueness in the classical zero-free window.
* `TauCeti.exists_pos_not_isExceptionalRealZero`, `TauCeti.exists_pos_not_isExceptionalConductor`:
  unconditional emptiness below the Landau–Siegel exclusion constant.
* `TauCeti.sq_lt_of_isExceptionalConductor_of_two_real_zero` and
  `TauCeti.exists_pos_sq_lt_of_isExceptionalConductor`: Landau–Page repulsion `N₁ ^ 2 < N₂` of
  distinct exceptional conductors.
* `TauCeti.exists_pos_div_log_le_one_sub_of_primitive_LFunction_eq_zero`,
  `TauCeti.exists_pos_mul_rpow_neg_le_one_sub_of_primitive_LFunction_eq_zero`, and their
  general-level and fundamental-discriminant counterparts: uniform logarithmic and `q ^ (-ε)`
  separation of real zeros of quadratic Dirichlet `L`-functions.

## References

* E. Bombieri, *Le grand crible dans la théorie analytique des nombres*, Astérisque 18 (1974),
  Section 7, Proposition 7.1 and equation (25), pp. 373–374.
* D. Koukoulopoulos, *The Distribution of Prime Numbers*, Lemma 11.2 and (12.11)–(12.12).
* OpenAI, *Uniform exclusion of Landau–Siegel zeros*, OpenAI mathematics release of
  1 October 2026, Theorem 1.
-/

public section

open Complex Real

namespace DirichletCharacter

/-! ### The `c`-exceptional real zero predicate -/

/-- A real number `β` is a `c`-exceptional real zero of a Dirichlet character `χ` of level `N`
when `0 < c`, `1 < N`, `χ` is primitive, nonprincipal, and quadratic, `L(β, χ) = 0`, and
`1 - c / log N < β < 1`. -/
structure IsExceptionalRealZero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (c β : ℝ) : Prop where
  /-- The width parameter is positive. -/
  width_pos : 0 < c
  /-- The conductor exceeds one, so `log N > 0`. -/
  one_lt_level : 1 < N
  /-- The character is primitive, so `N` is its conductor. -/
  isPrimitive : χ.IsPrimitive
  /-- The character is nonprincipal. -/
  ne_one : χ ≠ 1
  /-- The character is quadratic (`χ ^ 2 = 1`). -/
  isQuadratic : χ.IsQuadratic
  /-- The continued `L`-function vanishes at `β`. -/
  LFunction_eq_zero : χ.LFunction β = 0
  /-- The zero lies strictly above the logarithmic cutoff `1 - c / log N`. -/
  cutoff_lt : 1 - c / Real.log N < β
  /-- The zero lies strictly below `1`. -/
  lt_one : β < 1

/-- Characterisation of `IsExceptionalRealZero` as an explicit conjunction of its conditions. -/
theorem isExceptionalRealZero_iff {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {c β : ℝ} :
    χ.IsExceptionalRealZero c β ↔
      0 < c ∧ 1 < N ∧ χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.IsQuadratic ∧
        χ.LFunction β = 0 ∧ 1 - c / Real.log N < β ∧ β < 1 := by
  constructor
  · intro h
    exact ⟨h.width_pos, h.one_lt_level, h.isPrimitive, h.ne_one, h.isQuadratic,
      h.LFunction_eq_zero, h.cutoff_lt, h.lt_one⟩
  · rintro ⟨hc, hN, hprim, hne, hquad, hzero, hcut, hlt⟩
    exact ⟨hc, hN, hprim, hne, hquad, hzero, hcut, hlt⟩

namespace IsExceptionalRealZero

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {c β : ℝ}

/-- The conductor of a character with an exceptional real zero equals its ambient level. -/
theorem conductor_eq (h : χ.IsExceptionalRealZero c β) : χ.conductor = N :=
  (isPrimitive_def χ).mp h.isPrimitive

/-- A character with an exceptional real zero has conductor at least `3`. -/
theorem three_le_level (h : χ.IsExceptionalRealZero c β) : 3 ≤ N :=
  three_le_level_of_ne_one h.ne_one

/-- The logarithm of the conductor of a character with an exceptional real zero is positive. -/
theorem log_level_pos (h : χ.IsExceptionalRealZero c β) : 0 < Real.log (N : ℝ) :=
  Real.log_pos (by exact_mod_cast h.one_lt_level)

/-- Monotonicity in the width parameter: a `c`-exceptional real zero is `c'`-exceptional for
every `c' ≥ c`. -/
theorem mono_width (h : χ.IsExceptionalRealZero c β) {c' : ℝ} (hc : c ≤ c') :
    χ.IsExceptionalRealZero c' β := by
  have hcut : 1 - c' / Real.log (N : ℝ) ≤ 1 - c / Real.log (N : ℝ) := by gcongr
  exact { h with
    width_pos := h.width_pos.trans_le hc
    cutoff_lt := hcut.trans_lt h.cutoff_lt }

/-- A `c`-exceptional real zero gives an exceptional pair in the sense of
`DirichletCharacter.IsExceptionalPair`. -/
theorem toIsExceptionalPair (h : χ.IsExceptionalRealZero c β) : χ.IsExceptionalPair c β :=
  ⟨h.ne_one, MulChar.isQuadratic_iff_sq_eq_one.mp h.isQuadratic, h.cutoff_lt, h.LFunction_eq_zero⟩

/-- If `c ≤ log N / 2`, then every `c`-exceptional real zero satisfies `1 / 2 < β`. -/
theorem one_half_lt (h : χ.IsExceptionalRealZero c β) (hc : c ≤ Real.log (N : ℝ) / 2) :
    (1 / 2 : ℝ) < β := by
  have hdiv : c / Real.log (N : ℝ) ≤ 1 / 2 := (div_le_iff₀ h.log_level_pos).mpr (by linarith)
  linarith [h.cutoff_lt]

/-- A `c`-exceptional real zero has positive meromorphic order for `χ.LFunction`. -/
theorem meromorphicOrderAt_LFunction_pos (h : χ.IsExceptionalRealZero c β) :
    0 < meromorphicOrderAt χ.LFunction (β : ℂ) :=
  χ.meromorphicOrderAt_LFunction_pos_iff.mpr ⟨h.LFunction_eq_zero, .inr h.ne_one⟩

end IsExceptionalRealZero

/-- A `c`-exceptional real zero is equivalent to a primitive `c`-exceptional pair. -/
theorem isExceptionalRealZero_iff_isPrimitive_and_isExceptionalPair
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {c β : ℝ} :
    χ.IsExceptionalRealZero c β ↔ χ.IsPrimitive ∧ χ.IsExceptionalPair c β := by
  refine ⟨fun h ↦ ⟨h.isPrimitive, h.toIsExceptionalPair⟩, fun ⟨hprim, hp⟩ ↦ ?_⟩
  have h3 : 3 ≤ N := three_le_level_of_ne_one hp.ne_one
  exact ⟨hp.width_pos, by omega, hprim, hp.ne_one,
    MulChar.isQuadratic_iff_sq_eq_one.mpr hp.sq_eq_one,
    hp.LFunction_eq_zero, hp.cutoff_lt, hp.lt_one⟩

/-- The principal character has no `c`-exceptional real zero. -/
theorem not_isExceptionalRealZero_one {N : ℕ} [NeZero N] (c β : ℝ) :
    ¬ (1 : DirichletCharacter ℂ N).IsExceptionalRealZero c β :=
  fun h ↦ h.ne_one rfl

/-- No character of level `1` has a `c`-exceptional real zero. -/
theorem not_isExceptionalRealZero_of_level_eq_one (χ : DirichletCharacter ℂ 1) (c β : ℝ) :
    ¬ χ.IsExceptionalRealZero c β :=
  fun h ↦ lt_irrefl 1 h.one_lt_level

/-- `β = 1` is never a `c`-exceptional real zero. -/
theorem not_isExceptionalRealZero_at_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (c : ℝ) : ¬ χ.IsExceptionalRealZero c 1 :=
  fun h ↦ lt_irrefl (1 : ℝ) h.lt_one

/-- The lower boundary point `1 - c / log N` is excluded by the strict inequality. -/
theorem not_isExceptionalRealZero_at_cutoff {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (c : ℝ) : ¬ χ.IsExceptionalRealZero c (1 - c / Real.log N) :=
  fun h ↦ lt_irrefl _ h.cutoff_lt

/-- No `c`-exceptional real zero exists when `c ≤ 0`. -/
theorem not_isExceptionalRealZero_of_nonpos {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {c : ℝ} (hc : c ≤ 0) (β : ℝ) : ¬ χ.IsExceptionalRealZero c β :=
  fun h ↦ not_lt_of_ge hc h.width_pos

end DirichletCharacter

namespace TauCeti

open _root_.DirichletCharacter LFunctions

/-! ### Exceptional conductors -/

/-- A natural number `N` is a `c`-exceptional conductor if some primitive nonprincipal quadratic
Dirichlet character of conductor `N` has a `c`-exceptional real zero. -/
def IsExceptionalConductor (c : ℝ) (N : ℕ) : Prop :=
  ∃ (_ : NeZero N) (χ : DirichletCharacter ℂ N) (β : ℝ), χ.IsExceptionalRealZero c β

namespace IsExceptionalConductor

/-- Monotonicity of exceptional conductors in the width parameter `c`. -/
theorem mono_width {c c' : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) (hc : c ≤ c') :
    IsExceptionalConductor c' N := by
  obtain ⟨hN, χ, β, hβ⟩ := h
  exact ⟨hN, χ, β, hβ.mono_width hc⟩

/-- Every `c`-exceptional conductor is at least `3`. -/
theorem three_le {c : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) : 3 ≤ N := by
  obtain ⟨_, _, _, hβ⟩ := h
  exact hβ.three_le_level

/-- A `c`-exceptional conductor can exist only at positive width `c > 0`. -/
theorem width_pos {c : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) : 0 < c := by
  obtain ⟨_, _, _, hβ⟩ := h
  exact hβ.width_pos

end IsExceptionalConductor

/-- Integers at most `2` are never `c`-exceptional conductors. -/
theorem not_isExceptionalConductor_of_le_two {c : ℝ} {N : ℕ} (hN : N ≤ 2) :
    ¬ IsExceptionalConductor c N :=
  fun h ↦ by have := h.three_le; omega

/-! ### Comparison with the analytic conductor and classical zero-free region -/

/-- At `s = 0`, the analytic conductor of a primitive Dirichlet character of conductor `N` is at
most `4 N` (its archimedean factor at `0` is `3` for even characters and `4` for odd ones). -/
theorem dirichletData_analyticConductorAt_zero_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    (dirichletData χ hχ).analyticConductorAt 0 ≤ 4 * (N : ℝ) := by
  classical
  simp only [AnalyticLFunctionData.analyticConductorAt_def, dirichletData_conductor,
    dirichletData_gammaR, dirichletData_gammaC, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.map_zero, Multiset.prod_zero, mul_one, PNat.mk_coe, zero_add]
  split_ifs <;> simp only [norm_zero, norm_one] <;> linarith [Nat.cast_nonneg (α := ℝ) N]

/-- For a primitive Dirichlet character of conductor `N ≥ 2`, the logarithm of its analytic
conductor at `0` satisfies `log Q_an(χ, 0) ≤ 3 log N`. -/
theorem log_dirichletData_analyticConductorAt_zero_le_three_mul_log {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) (hN : 2 ≤ N) :
    Real.log ((dirichletData χ hχ).analyticConductorAt 0) ≤ 3 * Real.log (N : ℝ) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h4N : (4 : ℝ) * N ≤ (N : ℝ) ^ 3 :=
    calc (4 : ℝ) * N ≤ (N : ℝ) ^ 2 * N := by nlinarith
      _ = (N : ℝ) ^ 3 := by ring
  have hpos : 0 < (dirichletData χ hχ).analyticConductorAt 0 :=
    (dirichletData χ hχ).analyticConductorAt_pos 0
  calc Real.log ((dirichletData χ hχ).analyticConductorAt 0)
      ≤ Real.log ((N : ℝ) ^ 3) :=
        Real.log_le_log hpos ((dirichletData_analyticConductorAt_zero_le χ hχ).trans h4N)
    _ = 3 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num

/-- At width `c ≤ c₁ / 3`, a `c`-exceptional real zero lies strictly above the analytic-conductor
cutoff `1 - c₁ / log Q_an(χ, 0)`. -/
theorem analyticConductor_cutoff_lt_of_isExceptionalRealZero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {c c₁ β : ℝ} (h : χ.IsExceptionalRealZero c β)
    (hc : c ≤ c₁ / 3) :
    1 - c₁ / Real.log ((dirichletData χ h.isPrimitive).analyticConductorAt 0) < β := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast h.three_le_level
  have hQ_ge : (9 : ℝ) ≤ (dirichletData χ h.isPrimitive).analyticConductorAt 0 := by
    have hdeg := (dirichletData χ h.isPrimitive).conductor_mul_three_pow_degree_le 0
    simp only [dirichletData_conductor, dirichletData_degree, PNat.mk_coe, pow_one] at hdeg
    linarith
  have hlogQ_pos : 0 < Real.log ((dirichletData χ h.isPrimitive).analyticConductorAt 0) :=
    Real.log_pos (by linarith)
  have hlogQ_le : Real.log ((dirichletData χ h.isPrimitive).analyticConductorAt 0) ≤
      3 * Real.log (N : ℝ) :=
    log_dirichletData_analyticConductorAt_zero_le_three_mul_log χ h.isPrimitive
      (by have := h.three_le_level; omega)
  have hc₁ : 0 < c₁ := by linarith [h.width_pos]
  have hdiv : c / Real.log (N : ℝ) ≤
      c₁ / Real.log ((dirichletData χ h.isPrimitive).analyticConductorAt 0) := by
    calc c / Real.log (N : ℝ)
        ≤ (c₁ / 3) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right hc h.log_level_pos.le
      _ = c₁ / (3 * Real.log (N : ℝ)) := by ring
      _ ≤ c₁ / Real.log ((dirichletData χ h.isPrimitive).analyticConductorAt 0) :=
          div_le_div_of_nonneg_left hc₁.le hlogQ_pos hlogQ_le
  linarith [h.cutoff_lt]

/-- At width `c ≤ c₁ / 3`, a `c`-exceptional real zero lies strictly inside the classical
zero-free window `1 - c₁ / log (N (|Im β| + 3)) < β`. -/
theorem classical_cutoff_lt_of_isExceptionalRealZero {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {c c₁ β : ℝ} (h : χ.IsExceptionalRealZero c β)
    (hc : c ≤ c₁ / 3) :
    1 - c₁ / Real.log ((N : ℝ) * (|(β : ℂ).im| + 3)) < β := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast h.three_le_level
  have hN3_le : (N : ℝ) * (|(β : ℂ).im| + 3) ≤ (N : ℝ) ^ 3 := by
    simp only [ofReal_im, abs_zero, zero_add]
    calc (N : ℝ) * 3 ≤ (N : ℝ) * (N : ℝ) ^ 2 := by nlinarith
      _ = (N : ℝ) ^ 3 := by ring
  have hN3_gt : (1 : ℝ) < (N : ℝ) * (|(β : ℂ).im| + 3) := by
    simp only [ofReal_im, abs_zero, zero_add]
    linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) * (|(β : ℂ).im| + 3)) := Real.log_pos hN3_gt
  have hlog_le : Real.log ((N : ℝ) * (|(β : ℂ).im| + 3)) ≤ 3 * Real.log (N : ℝ) := by
    calc Real.log ((N : ℝ) * (|(β : ℂ).im| + 3))
        ≤ Real.log ((N : ℝ) ^ 3) := Real.log_le_log (by linarith) hN3_le
      _ = 3 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hc₁ : 0 < c₁ := by linarith [h.width_pos]
  have hdiv : c / Real.log (N : ℝ) ≤ c₁ / Real.log ((N : ℝ) * (|(β : ℂ).im| + 3)) := by
    calc c / Real.log (N : ℝ)
        ≤ (c₁ / 3) / Real.log (N : ℝ) := div_le_div_of_nonneg_right hc h.log_level_pos.le
      _ = c₁ / (3 * Real.log (N : ℝ)) := by ring
      _ ≤ c₁ / Real.log ((N : ℝ) * (|(β : ℂ).im| + 3)) :=
          div_le_div_of_nonneg_left hc₁.le hlog_pos hlog_le
  linarith [h.cutoff_lt]

/-- At the supplier comparison width `c₀ = min (c₁ / 3) (log 3 / 2)` from
`TauCeti.LFunctions.dirichletLFunction_zeroFreeRegion`, every `c`-exceptional real zero
(`c ≤ c₀`) lies in `(1 / 2, 1)`, is a simple zero of `χ.LFunction` and of its entire completion,
and is unique for `χ`. -/
theorem exists_pos_meromorphicOrderAt_eq_one_and_subsingleton_isExceptionalRealZero :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ Real.log 3 / 2 ∧
      ∀ {c : ℝ}, c ≤ c₀ → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        (∀ {β : ℝ} (h : χ.IsExceptionalRealZero c β),
          (1 / 2 : ℝ) < β ∧
          meromorphicOrderAt χ.LFunction (β : ℂ) = 1 ∧
          analyticOrderAt (dirichletData χ h.isPrimitive).entireCompletion (β : ℂ) = 1) ∧
        Set.Subsingleton {β : ℝ | χ.IsExceptionalRealZero c β} := by
  obtain ⟨c₁, hc₁, _, hreg⟩ := dirichletLFunction_zeroFreeRegion
  refine ⟨min (c₁ / 3) (Real.log 3 / 2), by positivity, min_le_right _ _, fun {c} hc N _ χ ↦ ?_⟩
  have hc_c₁ : c ≤ c₁ / 3 := hc.trans (min_le_left _ _)
  have hc_log3 : c ≤ Real.log 3 / 2 := hc.trans (min_le_right _ _)
  refine ⟨fun {β} h ↦ ?_, fun β₁ h₁ β₂ h₂ ↦ ?_⟩
  · have hcut := (classical_cutoff_lt_of_isExceptionalRealZero h hc_c₁).le
    have hord := ((hreg N χ).1 (β : ℂ) (by simpa using hcut)
      h.meromorphicOrderAt_LFunction_pos).2.2.2
    have hana : analyticOrderAt χ.LFunction (β : ℂ) = 1 := by
      have ha := χ.analyticAt_LFunction (.inr h.ne_one) (s := (β : ℂ))
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (χ.analyticOrderAt_LFunction_ne_top (β : ℂ))
      rw [ha.meromorphicOrderAt_eq, ← hn, ENat.map_natCast] at hord
      have hn1 : n = 1 := by exact_mod_cast WithTop.coe_inj.mp hord
      rw [← hn, hn1]
      rfl
    have hhalf : (1 / 2 : ℝ) < β := h.one_half_lt <| hc_log3.trans <|
      div_le_div_of_nonneg_right
        (Real.log_le_log (by norm_num) (by exact_mod_cast h.three_le_level)) (by norm_num)
    refine ⟨hhalf, hord, ?_⟩
    rw [analyticOrderAt_dirichletData_entireCompletion_eq_LFunction χ h.isPrimitive
      (by simp only [ofReal_re]; linarith), hana]
  · have hcut₁ := (classical_cutoff_lt_of_isExceptionalRealZero h₁ hc_c₁).le
    have hcut₂ := (classical_cutoff_lt_of_isExceptionalRealZero h₂ hc_c₁).le
    have heq := (hreg N χ).2 (β₁ : ℂ) (β₂ : ℂ) (by simpa using hcut₁) (by simpa using hcut₂)
      h₁.meromorphicOrderAt_LFunction_pos h₂.meromorphicOrderAt_LFunction_pos
    exact Complex.ofReal_injective heq

/-! ### Unconditional emptiness from uniform Landau–Siegel exclusion -/

/-- Any lower bound `c ≤ (1 - β) log N` rules out `β` as a `c`-exceptional real zero of `χ`. -/
theorem not_isExceptionalRealZero_of_le_one_sub_mul_log {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {c β : ℝ}
    (hbound : c ≤ (1 - β) * Real.log (N : ℝ)) : ¬ χ.IsExceptionalRealZero c β := by
  intro h
  have hdiv : c / Real.log (N : ℝ) ≤ 1 - β := (div_le_iff₀ h.log_level_pos).mpr hbound
  linarith [h.cutoff_lt]

/-- **Unconditional emptiness of the `c`-exceptional predicate.** There is an absolute constant
`c_LS > 0` such that no primitive nonprincipal quadratic Dirichlet character has a `c`-exceptional
real zero for any `c ≤ c_LS`. -/
theorem exists_pos_not_isExceptionalRealZero :
    ∃ c_LS : ℝ, 0 < c_LS ∧ ∀ {c : ℝ}, c ≤ c_LS →
      ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (β : ℝ),
        ¬ χ.IsExceptionalRealZero c β := by
  obtain ⟨c_LS, hc_LS, hexcl⟩ := landau_siegel_exclusion
  refine ⟨c_LS, hc_LS, fun {c} hc N _ χ β h ↦ ?_⟩
  exact not_isExceptionalRealZero_of_le_one_sub_mul_log
    (hc.trans (hexcl N χ h.isPrimitive h.isQuadratic h.ne_one β h.LFunction_eq_zero)) h

/-- **Unconditional emptiness of exceptional conductors.** There is an absolute constant
`c_LS > 0` such that no natural number is a `c`-exceptional conductor for any `c ≤ c_LS`. -/
theorem exists_pos_not_isExceptionalConductor :
    ∃ c_LS : ℝ, 0 < c_LS ∧ ∀ {c : ℝ}, c ≤ c_LS → ∀ N : ℕ, ¬ IsExceptionalConductor c N := by
  obtain ⟨c_LS, hc_LS, hno⟩ := exists_pos_not_isExceptionalRealZero
  exact ⟨c_LS, hc_LS, fun hc N ⟨_, χ, β, hβ⟩ ↦ hno hc N χ β hβ⟩

/-! ### Repulsion of exceptional conductors -/

/-- Helper for conductor repulsion: if `1 < x`, `1 ≤ y`, and `x * y ≤ x ^ 3`, then for any
`0 < c₀` and `c ≤ c₀ / 3`, `c / log x ≤ c₀ / log (x * y)`. -/
private lemma div_log_le_div_log_mul_of_mul_le_cube {x y c c₀ : ℝ} (hx : 1 < x) (hy : 1 ≤ y)
    (hc₀ : 0 < c₀) (hc : c ≤ c₀ / 3) (hcube : x * y ≤ x ^ 3) :
    c / Real.log x ≤ c₀ / Real.log (x * y) := by
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hxy : 1 < x * y := by nlinarith
  have hlogxy : 0 < Real.log (x * y) := Real.log_pos hxy
  have hlog_le : Real.log (x * y) ≤ 3 * Real.log x := by
    calc Real.log (x * y) ≤ Real.log (x ^ 3) := Real.log_le_log (by linarith) hcube
      _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  calc c / Real.log x ≤ (c₀ / 3) / Real.log x := div_le_div_of_nonneg_right hc hlogx.le
    _ = c₀ / (3 * Real.log x) := by ring
    _ ≤ c₀ / Real.log (x * y) := div_le_div_of_nonneg_left hc₀.le hlogxy hlog_le

/-- **Landau–Page repulsion of exceptional conductors (parametric form).** If `c₀ > 0` is any
two-real-zero constant and `c ≤ c₀ / 3`, then any two `c`-exceptional conductors `N₁ < N₂`
satisfy `N₁ ^ 2 < N₂`. The proof uses only the two-real-zero inequality via
`log (N₁ N₂) ≤ 3 log N₁`. -/
theorem sq_lt_of_isExceptionalConductor_of_two_real_zero {c₀ c : ℝ} {N₁ N₂ : ℕ}
    (htwo : ∀ {χ ψ : PrimitiveDirichletCharacter}, χ ≠ ψ →
      ψ.character.IsQuadratic → ∀ {β γ : ℝ},
        0 < meromorphicOrderAt χ.character.LFunction (β : ℂ) →
        0 < meromorphicOrderAt ψ.character.LFunction (γ : ℂ) →
        min β γ < 1 - c₀ / Real.log ((χ.level : ℝ) * (ψ.level : ℝ)))
    (hc : c ≤ c₀ / 3) (h₁ : IsExceptionalConductor c N₁) (h₂ : IsExceptionalConductor c N₂)
    (hN : N₁ < N₂) : N₁ ^ 2 < N₂ := by
  obtain ⟨hN₁, χ₁, β₁, hβ₁⟩ := h₁
  obtain ⟨hN₂, χ₂, β₂, hβ₂⟩ := h₂
  by_contra! hle
  let p₁ : PrimitiveDirichletCharacter := ⟨⟨N₁, NeZero.pos N₁⟩, χ₁, hβ₁.isPrimitive⟩
  let p₂ : PrimitiveDirichletCharacter := ⟨⟨N₂, NeZero.pos N₂⟩, χ₂, hβ₂.isPrimitive⟩
  have hp_ne : p₁ ≠ p₂ := fun he ↦ by
    have : N₁ = N₂ := congrArg (fun p : PrimitiveDirichletCharacter ↦ (p.level : ℕ)) he
    omega
  have hmin := htwo hp_ne hβ₂.isQuadratic
    hβ₁.meromorphicOrderAt_LFunction_pos hβ₂.meromorphicOrderAt_LFunction_pos
  have h1 : (1 : ℝ) < N₁ := by exact_mod_cast hβ₁.one_lt_level
  have h2 : (1 : ℝ) < N₂ := by exact_mod_cast hβ₂.one_lt_level
  have hc₀_pos : 0 < c₀ := by linarith [hβ₁.width_pos]
  have hcube₁ : (N₁ : ℝ) * (N₂ : ℝ) ≤ (N₁ : ℝ) ^ 3 :=
    calc (N₁ : ℝ) * (N₂ : ℝ) ≤ (N₁ : ℝ) * (N₁ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by linarith)
      _ = (N₁ : ℝ) ^ 3 := by ring
  have hcube₂ : (N₂ : ℝ) * (N₁ : ℝ) ≤ (N₂ : ℝ) ^ 3 :=
    calc (N₂ : ℝ) * (N₁ : ℝ) ≤ (N₂ : ℝ) * (N₂ : ℝ) ^ 2 := by
          have : (N₁ : ℝ) < N₂ := by exact_mod_cast hN
          nlinarith
      _ = (N₂ : ℝ) ^ 3 := by ring
  have hdiv₁ := div_log_le_div_log_mul_of_mul_le_cube h1 h2.le hc₀_pos hc hcube₁
  have hdiv₂ : c / Real.log (N₂ : ℝ) ≤ c₀ / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) := by
    simpa [mul_comm] using div_log_le_div_log_mul_of_mul_le_cube h2 h1.le hc₀_pos hc hcube₂
  have hlt_min : 1 - c₀ / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) < min β₁ β₂ :=
    lt_min (by linarith [hβ₁.cutoff_lt]) (by linarith [hβ₂.cutoff_lt])
  exact not_lt_of_ge hlt_min.le (by simpa [p₁, p₂] using hmin)

/-- **Repulsion of exceptional conductors.** There is an absolute constant `c_star > 0` such that
at every width `c ≤ c_star`, any two distinct `c`-exceptional conductors `N₁ < N₂` satisfy
`N₁ ^ 2 < N₂`. -/
theorem exists_pos_sq_lt_of_isExceptionalConductor :
    ∃ c_star : ℝ, 0 < c_star ∧ ∀ {c : ℝ}, c ≤ c_star →
      ∀ {N₁ N₂ : ℕ}, IsExceptionalConductor c N₁ → IsExceptionalConductor c N₂ →
        N₁ < N₂ → N₁ ^ 2 < N₂ := by
  obtain ⟨c₀, hc₀, htwo⟩ := exists_min_lt_one_sub_div_log_of_real_zeros
  exact ⟨c₀ / 3, by positivity, fun {_} hc {_ _} h₁ h₂ hN ↦
    sq_lt_of_isExceptionalConductor_of_two_real_zero htwo hc h₁ h₂ hN⟩

/-- Combined width constant `c_star > 0` simultaneously enjoying the supplier-region comparison
(`c_star ≤ log 3 / 2`, simplicity and uniqueness), Landau–Page conductor repulsion
(`N₁ < N₂ → N₁ ^ 2 < N₂`), and unconditional emptiness from `TauCeti.landau_siegel_exclusion`. -/
theorem exists_pos_exceptional_width_properties :
    ∃ c_star : ℝ, 0 < c_star ∧ c_star ≤ Real.log 3 / 2 ∧
      (∀ {c : ℝ}, c ≤ c_star → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
        Set.Subsingleton {β : ℝ | χ.IsExceptionalRealZero c β}) ∧
      (∀ {c : ℝ}, c ≤ c_star → ∀ {N₁ N₂ : ℕ},
        IsExceptionalConductor c N₁ → IsExceptionalConductor c N₂ → N₁ < N₂ → N₁ ^ 2 < N₂) ∧
      (∀ {c : ℝ}, c ≤ c_star → ∀ N : ℕ, ¬ IsExceptionalConductor c N) := by
  obtain ⟨c₀, hc₀, hc₀_log3, huniq⟩ :=
    exists_pos_meromorphicOrderAt_eq_one_and_subsingleton_isExceptionalRealZero
  obtain ⟨c_rep, hc_rep, hrep⟩ := exists_pos_sq_lt_of_isExceptionalConductor
  obtain ⟨c_LS, hc_LS, hempty⟩ := exists_pos_not_isExceptionalConductor
  refine ⟨min c₀ (min c_rep c_LS), by positivity, (min_le_left _ _).trans hc₀_log3,
    fun {_} hc N _ χ ↦ (huniq (hc.trans (min_le_left _ _)) N χ).2,
    fun {_} hc {_ _} h₁ h₂ hN ↦
      hrep (hc.trans ((min_le_right _ _).trans (min_le_left _ _))) h₁ h₂ hN,
    fun {_} hc N ↦ hempty (hc.trans ((min_le_right _ _).trans (min_le_right _ _))) N⟩

/-! ### Uniform quadratic real-zero separation -/

/-- Elementary logarithm-to-power comparison: `log x ≤ x ^ ε / (e ε)` for all `x ≥ 0` and
`ε > 0`. -/
private lemma log_le_rpow_div_exp_mul {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / (Real.exp 1 * ε) := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [Real.zero_rpow hε.ne']
  have hexp : ε * Real.log x ≤ Real.exp (ε * Real.log x - 1) := by
    linarith [Real.add_one_le_exp (ε * Real.log x - 1)]
  rw [Real.exp_sub, mul_comm ε (Real.log x), ← Real.rpow_def_of_pos hx' ε] at hexp
  have hdiv : Real.log x ≤ x ^ ε / Real.exp 1 / ε :=
    (le_div_iff₀' hε).mpr (by rwa [mul_comm])
  rwa [div_div] at hdiv

/-- Converting a logarithmic gap `c / log x` into a power gap `(e ε c) x ^ (-ε)` for `x > 1`,
`c ≥ 0`, and `ε > 0`. -/
private lemma mul_rpow_neg_le_div_log {x c ε : ℝ} (hx : 1 < x) (hc : 0 ≤ c) (hε : 0 < ε) :
    Real.exp 1 * ε * c * x ^ (-ε) ≤ c / Real.log x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog_pos : 0 < Real.log x := Real.log_pos hx
  have hlog : Real.log x ≤ x ^ ε / (Real.exp 1 * ε) := log_le_rpow_div_exp_mul hx0.le hε
  have hinv : Real.exp 1 * ε * x ^ (-ε) ≤ (Real.log x)⁻¹ := by
    rw [Real.rpow_neg hx0.le, le_inv_comm₀ (by positivity) hlog_pos]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hlog
  calc Real.exp 1 * ε * c * x ^ (-ε)
      = c * (Real.exp 1 * ε * x ^ (-ε)) := by ring
    _ ≤ c * (Real.log x)⁻¹ := mul_le_mul_of_nonneg_left hinv hc
    _ = c / Real.log x := (div_eq_mul_inv c (Real.log x)).symm

/-- **Uniform logarithmic zero gap for primitive quadratic characters.** There is an absolute
constant `c > 0` such that every real zero `β` of `L(s, χ)`, for every primitive nonprincipal
quadratic character `χ` of conductor `q`, satisfies `c / log q ≤ 1 - β`. -/
theorem exists_pos_div_log_le_one_sub_of_primitive_LFunction_eq_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction β = 0 → c / Real.log q ≤ 1 - β := by
  obtain ⟨c, hc, hexcl⟩ := landau_siegel_exclusion
  refine ⟨c, hc, fun q _ χ hprim hquad hne β hzero ↦ ?_⟩
  have hlog : 0 < Real.log (q : ℝ) := zero_lt_one.trans (one_lt_log_level_of_ne_one hne)
  exact (div_le_iff₀ hlog).mpr (hexcl q χ hprim hquad hne β hzero)

/-- **Uniform logarithmic zero gap at arbitrary level.** There is an absolute constant `c > 0`
such that every real zero `β` of `L(s, χ)`, for every nonprincipal quadratic character `χ` of
nonzero level `N`, satisfies `c / log N ≤ 1 - β`. -/
theorem exists_pos_div_log_le_one_sub_of_LFunction_eq_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsQuadratic → χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction β = 0 → c / Real.log N ≤ 1 - β := by
  obtain ⟨c, hc, hexcl⟩ := exists_pos_le_one_sub_mul_log_of_LFunction_eq_zero
  refine ⟨c, hc, fun N _ χ hquad hne β hzero ↦ ?_⟩
  have hlog : 0 < Real.log (N : ℝ) := zero_lt_one.trans (one_lt_log_level_of_ne_one hne)
  exact (div_le_iff₀ hlog).mpr (hexcl N χ hquad hne β hzero)

/-- **Uniform `q ^ (-ε)` real-zero gap for primitive quadratic characters.** For every `ε > 0`,
there is an effective constant `c_ε > 0` such that every real zero `β` of `L(s, χ)`, for every
primitive nonprincipal quadratic character `χ` of conductor `q`, satisfies
`c_ε q ^ (-ε) ≤ 1 - β`. -/
theorem exists_pos_mul_rpow_neg_le_one_sub_of_primitive_LFunction_eq_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction β = 0 → c * (q : ℝ) ^ (-ε) ≤ 1 - β := by
  obtain ⟨c₀, hc₀, hgap⟩ := exists_pos_div_log_le_one_sub_of_primitive_LFunction_eq_zero
  refine ⟨Real.exp 1 * ε * c₀, by positivity, fun q _ χ hprim hquad hne β hzero ↦ ?_⟩
  have hq : (1 : ℝ) < q := by
    have := three_le_level_of_ne_one hne
    exact_mod_cast (by omega : 1 < q)
  exact (mul_rpow_neg_le_div_log hq hc₀.le hε).trans (hgap q χ hprim hquad hne β hzero)

/-- **Uniform `N ^ (-ε)` real-zero gap at arbitrary level.** For every `ε > 0`, there is an
effective constant `c_ε > 0` such that every real zero `β` of `L(s, χ)`, for every nonprincipal
quadratic character `χ` of nonzero level `N`, satisfies `c_ε N ^ (-ε) ≤ 1 - β`. -/
theorem exists_pos_mul_rpow_neg_le_one_sub_of_LFunction_eq_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsQuadratic → χ ≠ 1 →
      ∀ β : ℝ, χ.LFunction β = 0 → c * (N : ℝ) ^ (-ε) ≤ 1 - β := by
  obtain ⟨c₀, hc₀, hgap⟩ := exists_pos_div_log_le_one_sub_of_LFunction_eq_zero
  refine ⟨Real.exp 1 * ε * c₀, by positivity, fun N _ χ hquad hne β hzero ↦ ?_⟩
  have hN : (1 : ℝ) < N := by
    have := three_le_level_of_ne_one hne
    exact_mod_cast (by omega : 1 < N)
  exact (mul_rpow_neg_le_div_log hN hc₀.le hε).trans (hgap N χ hquad hne β hzero)

/-- **Uniform logarithmic zero gap for fundamental-discriminant characters.** There is an absolute
constant `c > 0` such that for every fundamental discriminant `D ≠ 1`, every real zero `β` of
`L(s, χ_D)` satisfies `c / log |D| ≤ 1 - β`. -/
theorem exists_pos_div_log_le_one_sub_of_fundamentalDiscriminant_LFunction_eq_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D), D ≠ 1 →
      ∀ β : ℝ, (Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction β = 0 →
        c / Real.log |(D : ℝ)| ≤ 1 - β := by
  obtain ⟨c, hc, hgap⟩ := exists_pos_div_log_le_one_sub_of_primitive_LFunction_eq_zero
  refine ⟨c, hc, fun D _ hD hD1 β hzero ↦ ?_⟩
  have hne : Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD ≠ 1 :=
    fun h ↦ hD1 ((Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff hD).mp h)
  have h := hgap D.natAbs (Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD)
    (Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD)
    (Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD) hne β hzero
  simpa [Nat.cast_natAbs, Int.cast_abs] using h

/-- **Uniform `|D| ^ (-ε)` real-zero gap for fundamental-discriminant characters.** For every
`ε > 0`, there is an effective constant `c_ε > 0` such that for every fundamental discriminant
`D ≠ 1`, every real zero `β` of `L(s, χ_D)` satisfies `c_ε |D| ^ (-ε) ≤ 1 - β`. -/
theorem exists_pos_mul_rpow_neg_le_one_sub_of_fundamentalDiscriminant_LFunction_eq_zero
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (D : ℤ) [NeZero D.natAbs] (hD : Int.IsFundamentalDiscr D), D ≠ 1 →
      ∀ β : ℝ, (Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD).LFunction β = 0 →
        c * |(D : ℝ)| ^ (-ε) ≤ 1 - β := by
  obtain ⟨c, hc, hgap⟩ := exists_pos_mul_rpow_neg_le_one_sub_of_primitive_LFunction_eq_zero hε
  refine ⟨c, hc, fun D _ hD hD1 β hzero ↦ ?_⟩
  have hne : Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD ≠ 1 :=
    fun h ↦ hD1 ((Multiquadratic.fundamentalDiscriminantCharCast_eq_one_iff hD).mp h)
  have h := hgap D.natAbs (Multiquadratic.fundamentalDiscriminantCharCast ℂ D hD)
    (Multiquadratic.isPrimitive_fundamentalDiscriminantCharCast hD)
    (Multiquadratic.fundamentalDiscriminantCharCast_isQuadratic hD) hne β hzero
  simpa [Nat.cast_natAbs, Int.cast_abs] using h

end TauCeti

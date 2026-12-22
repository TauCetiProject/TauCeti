/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.Modulus.Refinement
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.ExceptionFree

/-!
# Exceptional conductors and their repulsion

For a width parameter `c`, `DirichletCharacter.IsExceptionalPair χ c β` records a real zero `β` of
a nonprincipal quadratic character `χ` of level `N` lying in `(1 - c / log N, 1)`. A natural
number `N` is a `c`-exceptional conductor (`TauCeti.LFunctions.IsExceptionalConductor c N`) when `N`
is nonzero and some primitive character of conductor `N` forms a `c`-exceptional pair `(χ, β)`.

The predicate is monotone in `c` (`TauCeti.LFunctions.IsExceptionalConductor.mono_width`).
It implies `3 ≤ N` (`TauCeti.LFunctions.IsExceptionalConductor.three_le`) and
`0 < c` (`TauCeti.LFunctions.IsExceptionalConductor.width_pos`).
The absence of exceptional pairs at widths `c ≤ c_LS`
(`TauCeti.LFunctions.exists_pos_forall_not_isExceptionalPair`) rules out exceptional conductors
at those widths (`TauCeti.LFunctions.exists_pos_forall_not_isExceptionalConductor`).

Suppose a constant `c₀` bounds the smaller real zero by
`1 - c₀ / log (N₁ * N₂)` for every pair of primitive `c`-exceptional characters at these levels.
If both conductors are `c`-exceptional and `c ≤ c₀ / 3`, then the square of the smaller
conductor is less than the larger one. For distinct levels, the Landau–Page estimate
`TauCeti.LFunctions.exists_min_lt_one_sub_div_log_of_real_zeros` supplies such a bound.
The repulsion theorem below takes the bound as a hypothesis.

## Main results

* `TauCeti.LFunctions.IsExceptionalConductor`, `TauCeti.LFunctions.isExceptionalConductor_iff`, and
  `DirichletCharacter.IsExceptionalPair.isExceptionalConductor`: the `c`-exceptional conductor
  predicate and its introduction/characterization API.
* `TauCeti.LFunctions.exists_pos_forall_not_isExceptionalConductor`: unconditional emptiness of
  exceptional conductors below the Landau–Siegel exclusion constant.
* `TauCeti.LFunctions.min_sq_lt_max_of_two_real_zero_of_isExceptionalConductor`: given the two-zero
  bound above and `c ≤ c₀ / 3`, two `c`-exceptional conductors satisfy
  `min N₁ N₂ ^ 2 < max N₁ N₂`.

## References

* M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
  sums*, Ann. of Math. (2) 191 (2020), 355–392, §7, Proposition 7.1, (23)–(24), and the repulsion
  (25), pp. 373–374. Their fixed width corresponds to `c` here, with `c₀` three times
  that width. The theorem here allows a non-strict upper bound on the smaller zero.
* OpenAI, *Uniform exclusion of Landau–Siegel zeros*, OpenAI mathematics release of
  1 October 2026, Theorem 1. The conductor exclusion here uses the corresponding result
  for exceptional pairs.
-/

public section

namespace TauCeti.LFunctions

open _root_.DirichletCharacter

/-! ### Exceptional conductors -/

/-- A natural number `N` is a `c`-exceptional conductor if `N` is nonzero and some primitive
nonprincipal quadratic Dirichlet character of conductor `N` forms a `c`-exceptional pair
`(χ, β)`. -/
def IsExceptionalConductor (c : ℝ) (N : ℕ) : Prop :=
  ∃ (_ : NeZero N) (χ : DirichletCharacter ℂ N) (β : ℝ),
    χ.IsPrimitive ∧ χ.IsExceptionalPair c β

/-- A natural number `N` is a `c`-exceptional conductor if and only if `N` is nonzero and some
primitive Dirichlet character modulo `N` forms a `c`-exceptional pair. -/
theorem isExceptionalConductor_iff {c : ℝ} {N : ℕ} :
    IsExceptionalConductor c N ↔
      ∃ (_ : NeZero N) (χ : DirichletCharacter ℂ N) (β : ℝ),
        χ.IsPrimitive ∧ χ.IsExceptionalPair c β :=
  (Iff.rfl)

/-- A primitive `c`-exceptional pair at nonzero level `N` witnesses that `N` is a `c`-exceptional
conductor. -/
theorem _root_.DirichletCharacter.IsExceptionalPair.isExceptionalConductor {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {c β : ℝ} (h : χ.IsExceptionalPair c β)
    (hprim : χ.IsPrimitive) :
    IsExceptionalConductor c N :=
  ⟨inferInstance, χ, β, hprim, h⟩

namespace IsExceptionalConductor

/-- If `N` is a `c`-exceptional conductor and `c ≤ c'`, then `N` is a `c'`-exceptional
conductor. -/
theorem mono_width {c c' : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) (hc : c ≤ c') :
    IsExceptionalConductor c' N := by
  obtain ⟨hN, χ, β, hprim, hβ⟩ := h
  exact ⟨hN, χ, β, hprim, hβ.mono_width hc⟩

/-- Every `c`-exceptional conductor is at least `3`. -/
theorem three_le {c : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) : 3 ≤ N := by
  obtain ⟨_, _, _, _, hβ⟩ := h
  exact three_le_level_of_ne_one hβ.ne_one

/-- Every `c`-exceptional conductor has positive width `0 < c`. -/
theorem width_pos {c : ℝ} {N : ℕ} (h : IsExceptionalConductor c N) : 0 < c := by
  obtain ⟨_, _, _, _, hβ⟩ := h
  exact hβ.width_pos

end IsExceptionalConductor

/-- No natural number `N ≤ 2` is a `c`-exceptional conductor. -/
theorem not_isExceptionalConductor_of_le_two {c : ℝ} {N : ℕ} (hN : N ≤ 2) :
    ¬ IsExceptionalConductor c N :=
  fun h ↦ Nat.not_succ_le_self 2 (h.three_le.trans hN)

/-! ### Unconditional emptiness from uniform Landau–Siegel exclusion -/

/-- **Unconditional emptiness of exceptional conductors.** There is an absolute constant
`c_LS > 0` such that for every `c ≤ c_LS`, no natural number is a `c`-exceptional conductor. -/
theorem exists_pos_forall_not_isExceptionalConductor :
    ∃ c_LS : ℝ, 0 < c_LS ∧ ∀ {c : ℝ}, c ≤ c_LS → ∀ N : ℕ, ¬ IsExceptionalConductor c N := by
  obtain ⟨c_LS, hc_LS, hno⟩ := exists_pos_forall_not_isExceptionalPair
  exact ⟨c_LS, hc_LS, fun hc N ⟨_, χ, β, _, hβ⟩ ↦ hno _ hc N χ β hβ⟩

/-! ### Repulsion of exceptional conductors -/

/-- **Landau–Page repulsion of exceptional conductors (parametric form).** At width
`c ≤ c₀ / 3`, the square of the smaller conductor is less than the larger one, provided the
two-real-zero bound with constant `c₀` holds for the exceptional pairs at these two levels. -/
theorem min_sq_lt_max_of_two_real_zero_of_isExceptionalConductor {c₀ c : ℝ} {N₁ N₂ : ℕ}
    (htwo : ∀ [NeZero N₁] [NeZero N₂] {χ : DirichletCharacter ℂ N₁}
        {ψ : DirichletCharacter ℂ N₂} {β γ : ℝ}, χ.IsPrimitive → ψ.IsPrimitive →
        χ.IsExceptionalPair c β → ψ.IsExceptionalPair c γ →
        min β γ ≤ 1 - c₀ / Real.log ((N₁ : ℝ) * (N₂ : ℝ)))
    (hc : c ≤ c₀ / 3) (h₁ : IsExceptionalConductor c N₁) (h₂ : IsExceptionalConductor c N₂) :
    min N₁ N₂ ^ 2 < max N₁ N₂ := by
  have h1 : (3 : ℝ) ≤ N₁ := by exact_mod_cast h₁.three_le
  have h2 : (3 : ℝ) ≤ N₂ := by exact_mod_cast h₂.three_le
  obtain ⟨hN₁, χ₁, β₁, hprim₁, hβ₁⟩ := h₁
  obtain ⟨hN₂, χ₂, β₂, hprim₂, hβ₂⟩ := h₂
  by_contra! hle
  have hprod : 1 < (N₁ : ℝ) * (N₂ : ℝ) := by nlinarith
  have hcube {m n : ℕ} (h : n ≤ m ^ 2) : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) ^ 3 := by
    rw [pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Nat.cast_nonneg _)
  have hcube₁ : (N₁ : ℝ) * (N₂ : ℝ) ≤ (N₁ : ℝ) ^ 3 :=
    hcube ((le_max_right _ _).trans (hle.trans (Nat.pow_le_pow_left (min_le_left _ _) 2)))
  have hcube₂ : (N₁ : ℝ) * (N₂ : ℝ) ≤ (N₂ : ℝ) ^ 3 := by
    rw [mul_comm]
    exact hcube ((le_max_left _ _).trans (hle.trans (Nat.pow_le_pow_left (min_le_right _ _) 2)))
  have hc' : c ≤ c₀ / (↑(3 : ℕ) : ℝ) := by exact_mod_cast hc
  have hcut₁ : 1 - c₀ / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) < β₁ :=
    hβ₁.cutoff_lt_of_le_pow (k := 3) hc' hprod hcube₁
  have hcut₂ : 1 - c₀ / Real.log ((N₁ : ℝ) * (N₂ : ℝ)) < β₂ :=
    hβ₂.cutoff_lt_of_le_pow (k := 3) hc' hprod hcube₂
  exact not_le_of_gt (lt_min hcut₁ hcut₂) (htwo hprim₁ hprim₂ hβ₁ hβ₂)

end TauCeti.LFunctions

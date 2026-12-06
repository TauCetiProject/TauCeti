/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Order.Field.Power

/-!
# Root strings from Tadić's classification of the unramified unitary dual

In Tadić's classification of the unramified unitary dual of `GL_N` over a non-Archimedean local
field with residue cardinality `q`, the roots of the spherical Hecke polynomial `P` of an
irreducible unramified unitary representation decompose into *strings*
`{c, c q⁻¹, …, c q^{1 - m}}` of length `m ≥ 1` with top `c` of two kinds:

1. **Unitary (Speh) strings**: `‖c‖ ^ 2 = q ^ (N + m - 2)`.
2. **Complementary-series strings**: `q ^ (N + m - 3) < ‖c‖ ^ 2 < q ^ (N + m - 1)` and
   `‖c‖ ^ 2 ≠ q ^ (N + m - 2)`.

This file proves the two root-chain consequences of such a string decomposition:

* Every root `c` whose upward translate `q * c` is not a root is the top of its string and
  satisfies the strict lower bound `q ^ (N - 2) < ‖c‖ ^ 2`.
* Every root `c` satisfying `‖c‖ ^ 2 * q ^ k = q ^ N` must lie in a unitary string and generates
  the upward root chain `c, c * q, …, c * q ^ (k - 1)`.

## Main declarations

* `TauCeti.rootString` and `TauCeti.mem_rootString_iff`: the finite set `{c * q ^ (-i) | i < m}`
  and its membership characterization.
* `TauCeti.IsUnitaryRootString` and `TauCeti.isUnitaryRootString_iff`: the Speh-string norm
  condition `‖c‖ ^ 2 = q ^ (N + m - 2)` and its characterization.
* `TauCeti.IsComplementaryRootString` and `TauCeti.isComplementaryRootString_iff`: the
  complementary-series norm condition `q ^ (N + m - 3) < ‖c‖ ^ 2 < q ^ (N + m - 1)` with
  `‖c‖ ^ 2 ≠ q ^ (N + m - 2)` and its characterization.
* `TauCeti.eq_top_of_mem_rootString_of_mul_notMem`: an element of a string whose `q`-multiple
  leaves the string is its top.
* `TauCeti.zpow_lt_norm_sq_of_mem_rootString_of_mul_notMem`: strict lower bound
  `q ^ (N - 2) < ‖c‖ ^ 2` for a top element of a unitary or complementary-series string.
* `TauCeti.mul_pow_mem_rootString_of_norm_sq_mul_pow_eq`: upward root chain
  `c * q ^ j ∈ rootString q c₀ m` for `j < k` when `‖c‖ ^ 2 * q ^ k = q ^ N`.
* `TauCeti.HasTadicStringDecomposition` and `TauCeti.hasTadicStringDecomposition_iff`: the
  predicate that every root of a complex polynomial lies in a unitary or complementary-series
  string of roots of that polynomial, and its characterization.
* `TauCeti.zpow_lt_norm_sq_of_isRoot_of_not_isRoot_mul`: polynomial version of the strict top-root
  lower bound.
* `TauCeti.isRoot_mul_pow_of_norm_sq_mul_pow_eq`: polynomial version of the upward root chain.

## References

* J. Bernstein, *P-invariant distributions on GL(N) and the classification of unitary
  representations of GL(N) (non-Archimedean case)*, Lecture Notes in Math. 1041, Springer, 1984,
  pp. 50–102.
* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. Éc. Norm. Supér. (4) 19 (1986), 335–382,
  Theorem D.
-/

public section

open Polynomial

namespace TauCeti

/-- The string `{c, c * q⁻¹, …, c * q^{1 - m}}` of length `m` with top `c` and scale `q`. -/
noncomputable def rootString (q : ℝ) (c : ℂ) (m : ℕ) : Finset ℂ :=
  (Finset.range m).image fun i : ℕ => c * (q : ℂ) ^ (-(i : ℤ))

/-- Membership in `rootString q c m`. -/
@[simp]
theorem mem_rootString_iff {q : ℝ} {c x : ℂ} {m : ℕ} :
    x ∈ rootString q c m ↔ ∃ i < m, c * (q : ℂ) ^ (-(i : ℤ)) = x := by
  simp [rootString]

/-- A string of length `m` with top `c` is a *unitary* (Speh) string for `(q, N)` when
`‖c‖ ^ 2 = q ^ (N + m - 2)`. -/
def IsUnitaryRootString (q : ℝ) (N : ℤ) (c : ℂ) (m : ℕ) : Prop :=
  ‖c‖ ^ 2 = q ^ (N + (m : ℤ) - 2)

/-- Characterization of `IsUnitaryRootString`. -/
theorem isUnitaryRootString_iff {q : ℝ} {N : ℤ} {c : ℂ} {m : ℕ} :
    IsUnitaryRootString q N c m ↔ ‖c‖ ^ 2 = q ^ (N + (m : ℤ) - 2) :=
  Iff.rfl

/-- A string of length `m` with top `c` is a *complementary-series* string for `(q, N)` when
`q ^ (N + m - 3) < ‖c‖ ^ 2 < q ^ (N + m - 1)` and `‖c‖ ^ 2 ≠ q ^ (N + m - 2)`. -/
def IsComplementaryRootString (q : ℝ) (N : ℤ) (c : ℂ) (m : ℕ) : Prop :=
  q ^ (N + (m : ℤ) - 3) < ‖c‖ ^ 2 ∧ ‖c‖ ^ 2 < q ^ (N + (m : ℤ) - 1) ∧
    ‖c‖ ^ 2 ≠ q ^ (N + (m : ℤ) - 2)

/-- Characterization of `IsComplementaryRootString`. -/
theorem isComplementaryRootString_iff {q : ℝ} {N : ℤ} {c : ℂ} {m : ℕ} :
    IsComplementaryRootString q N c m ↔
      q ^ (N + (m : ℤ) - 3) < ‖c‖ ^ 2 ∧ ‖c‖ ^ 2 < q ^ (N + (m : ℤ) - 1) ∧
        ‖c‖ ^ 2 ≠ q ^ (N + (m : ℤ) - 2) :=
  Iff.rfl

/-- An element of `rootString q c₀ m` whose upward `q`-translate leaves the string must be the
top `c₀`. -/
theorem eq_top_of_mem_rootString_of_mul_notMem {q : ℝ} {c c₀ : ℂ} {m : ℕ}
    (hc : c ∈ rootString q c₀ m) (hqc : (q : ℂ) * c ∉ rootString q c₀ m) :
    c = c₀ := by
  obtain ⟨i, hi, rfl⟩ := mem_rootString_iff.mp hc
  rcases i with _ | i
  · simp
  · exfalso
    apply hqc
    rcases eq_or_ne q 0 with rfl | hq
    · exact mem_rootString_iff.mpr
        ⟨i + 1, hi, by rw [Complex.ofReal_zero, zero_mul, zero_zpow _ (by omega), mul_zero]⟩
    · refine mem_rootString_iff.mpr ⟨i, by omega, ?_⟩
      rw [mul_left_comm, ← zpow_one_add₀ (Complex.ofReal_ne_zero.mpr hq)]
      congr 2
      omega

/-- **Strict top-root lower bound on a single string.** If `q > 1` and `c` is the top of a unitary
or complementary-series string for `(q, N)`, then `q ^ (N - 2) < ‖c‖ ^ 2`. -/
theorem zpow_lt_norm_sq_of_mem_rootString_of_mul_notMem {q : ℝ} (hq : 1 < q) {N : ℤ} {c c₀ : ℂ}
    {m : ℕ} (hc : c ∈ rootString q c₀ m) (hqc : (q : ℂ) * c ∉ rootString q c₀ m)
    (hs : IsUnitaryRootString q N c₀ m ∨ IsComplementaryRootString q N c₀ m) :
    q ^ (N - 2) < ‖c‖ ^ 2 := by
  have hm : 1 ≤ m := by
    obtain ⟨i, hi, _⟩ := mem_rootString_iff.mp hc
    omega
  obtain rfl : c = c₀ := eq_top_of_mem_rootString_of_mul_notMem hc hqc
  rcases hs with hU | ⟨hlo, _, _⟩
  · rw [hU]
    exact (zpow_lt_zpow_iff_right₀ hq).mpr (by omega)
  · exact lt_of_le_of_lt ((zpow_le_zpow_iff_right₀ hq).mpr (by omega)) hlo

/-- **Upward root chain on a single string.** If `0 < q`, `c` lies in a unitary or
complementary-series string for `(q, N)`, and `‖c‖ ^ 2 * q ^ k = q ^ N`, then every upward
translate `c * q ^ j` with `j < k` lies in the same string. -/
theorem mul_pow_mem_rootString_of_norm_sq_mul_pow_eq {q : ℝ} (hq : 0 < q) {N : ℤ} {c c₀ : ℂ}
    {m k : ℕ} (hc : c ∈ rootString q c₀ m)
    (hs : IsUnitaryRootString q N c₀ m ∨ IsComplementaryRootString q N c₀ m)
    (hnorm : ‖c‖ ^ 2 * q ^ k = q ^ N) {j : ℕ} (hj : j < k) :
    c * (q : ℂ) ^ j ∈ rootString q c₀ m := by
  rcases eq_or_ne q 1 with rfl | hq1
  · simpa using hc
  obtain ⟨i, hi, rfl⟩ := mem_rootString_iff.mp hc
  -- Express `‖c₀‖ ^ 2` as an integer power of `q`.
  have hq0 : q ≠ 0 := hq.ne'
  have hnorm_c₀ : ‖c₀‖ ^ 2 = q ^ (N - (k : ℤ) + 2 * (i : ℤ)) := by
    have h1 : ‖c₀ * (q : ℂ) ^ (-(i : ℤ))‖ ^ 2 = ‖c₀‖ ^ 2 * q ^ (-(2 * (i : ℤ))) := by
      rw [norm_mul, mul_pow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq.le,
        ← zpow_natCast (q ^ (-(i : ℤ))) 2, ← zpow_mul]
      congr 2
      omega
    have h2 : ‖c₀‖ ^ 2 * q ^ (-(2 * (i : ℤ)) + (k : ℤ)) = q ^ N := by
      rw [zpow_add₀ hq0, ← mul_assoc, ← h1, zpow_natCast]
      exact hnorm
    calc ‖c₀‖ ^ 2
        = ‖c₀‖ ^ 2 * q ^ (-(2 * (i : ℤ)) + (k : ℤ)) * q ^ (-(k : ℤ) + 2 * (i : ℤ)) := by
          rw [mul_assoc, ← zpow_add₀ hq0]
          have : -(2 * (i : ℤ)) + (k : ℤ) + (-(k : ℤ) + 2 * (i : ℤ)) = 0 := by omega
          rw [this, zpow_zero, mul_one]
      _ = q ^ N * q ^ (-(k : ℤ) + 2 * (i : ℤ)) := by rw [h2]
      _ = q ^ (N - (k : ℤ) + 2 * (i : ℤ)) := by rw [← zpow_add₀ hq0]; congr 1; omega
  -- A complementary-series string cannot have `‖c₀‖ ^ 2` equal to an integer power of `q`.
  have hU : IsUnitaryRootString q N c₀ m := by
    refine hs.resolve_right fun ⟨hlo, hhi, hne⟩ => ?_
    rcases lt_or_gt_of_ne hq1 with hlt | hgt
    · have := lt_trans hlo hhi
      rw [zpow_lt_zpow_iff_right_of_lt_one₀ hq hlt] at this
      omega
    · rw [hnorm_c₀] at hlo hhi hne
      have hlo' := (zpow_lt_zpow_iff_right₀ hgt).mp hlo
      have hhi' := (zpow_lt_zpow_iff_right₀ hgt).mp hhi
      exact hne (by congr 1; omega)
  -- Compare exponents of `q` to get `k ≤ i + 1`, so `i - j < m`.
  have hexp : N - (k : ℤ) + 2 * (i : ℤ) = N + (m : ℤ) - 2 := by
    have heq : q ^ (N - (k : ℤ) + 2 * (i : ℤ)) = q ^ (N + (m : ℤ) - 2) := hnorm_c₀.symm.trans hU
    exact zpow_right_injective₀ hq hq1 heq
  refine mem_rootString_iff.mpr ⟨i - j, by omega, ?_⟩
  rw [mul_assoc, ← zpow_natCast (q : ℂ) j, ← zpow_add₀ (Complex.ofReal_ne_zero.mpr hq0)]
  congr 2
  omega

/-- A complex polynomial `P` has a *Tadić string decomposition* for `(q, N)` when every root of `P`
lies in a unitary or complementary-series string whose elements are all roots of `P`. -/
def HasTadicStringDecomposition (q : ℝ) (N : ℤ) (P : Polynomial ℂ) : Prop :=
  ∀ z, P.IsRoot z → ∃ c₀ m, z ∈ rootString q c₀ m ∧
    (∀ w ∈ rootString q c₀ m, P.IsRoot w) ∧
    (IsUnitaryRootString q N c₀ m ∨ IsComplementaryRootString q N c₀ m)

/-- Characterization of `HasTadicStringDecomposition`. -/
theorem hasTadicStringDecomposition_iff {q : ℝ} {N : ℤ} {P : Polynomial ℂ} :
    HasTadicStringDecomposition q N P ↔
      ∀ z, P.IsRoot z → ∃ c₀ m, z ∈ rootString q c₀ m ∧
        (∀ w ∈ rootString q c₀ m, P.IsRoot w) ∧
        (IsUnitaryRootString q N c₀ m ∨ IsComplementaryRootString q N c₀ m) :=
  Iff.rfl

/-- **Strict top-root lower bound for a polynomial whose roots decompose into unitary and
complementary-series strings.** If `q > 1`, `P(c) = 0`, and `P(q * c) ≠ 0`, then
`q ^ (N - 2) < ‖c‖ ^ 2`. -/
theorem zpow_lt_norm_sq_of_isRoot_of_not_isRoot_mul {q : ℝ} (hq : 1 < q) {N : ℤ} {P : Polynomial ℂ}
    (hP : HasTadicStringDecomposition q N P) {c : ℂ} (hc : P.IsRoot c)
    (hqc : ¬ P.IsRoot ((q : ℂ) * c)) :
    q ^ (N - 2) < ‖c‖ ^ 2 := by
  obtain ⟨c₀, m, hcm, hsub, hs⟩ := hP c hc
  exact zpow_lt_norm_sq_of_mem_rootString_of_mul_notMem hq hcm (fun h => hqc (hsub _ h)) hs

/-- **Upward root chain for a polynomial whose roots decompose into unitary and
complementary-series strings.** If `0 < q`, `P(c) = 0`, and `‖c‖ ^ 2 * q ^ k = q ^ N`, then
`P(c * q ^ j) = 0` for every `j < k`. -/
theorem isRoot_mul_pow_of_norm_sq_mul_pow_eq {q : ℝ} (hq : 0 < q) {N : ℤ} {P : Polynomial ℂ}
    (hP : HasTadicStringDecomposition q N P) {c : ℂ} {k : ℕ} (hc : P.IsRoot c)
    (hnorm : ‖c‖ ^ 2 * q ^ k = q ^ N) {j : ℕ} (hj : j < k) :
    P.IsRoot (c * (q : ℂ) ^ j) := by
  obtain ⟨c₀, m, hcm, hsub, hs⟩ := hP c hc
  exact hsub _ (mul_pow_mem_rootString_of_norm_sq_mul_pow_eq hq hcm hs hnorm hj)

end TauCeti

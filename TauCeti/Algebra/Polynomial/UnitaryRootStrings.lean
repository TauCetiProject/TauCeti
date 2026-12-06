/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
public import TauCeti.Algebra.Polynomial.RootChain
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Root bounds and chains from unitary-dual geometric strings

In Tadić's classification of the unramified unitary dual of `GL_N(F)` over a non-archimedean local
field with residue cardinality `q > 1`, the roots of the Hecke polynomial `P ∈ ℂ[X]` of a
spherical eigenvector decompose into geometric strings `{c₀, c₀ q⁻¹, …, c₀ q^{1 - m}}` of length
`m ≥ 1` whose tops `c₀ ∈ ℂ` are of two kinds:

* **Standard (Speh) strings**: `‖c₀‖² = q ^ (N + m - 2)`.
* **Complementary-series strings**: `q ^ (N + m - 3) < ‖c₀‖² < q ^ (N + m - 1)` and
  `‖c₀‖² ≠ q ^ (N + m - 2)`.

This file formalizes the purely algebraic consequences of such a string covering of the roots of a
complex polynomial `P`:

* `TauCeti.geometricString`: the finite set `{c₀ * q ^ (-i) | 0 ≤ i < m}` of elements of a
  geometric string with top `c₀` and base `q`.
* `TauCeti.IsUnitaryStringTop`: the norm-squared condition on the top `c₀` of a unitary-dual
  string of length `m ≥ 1` at rank `N` and base `q`.
* `TauCeti.IsUnitaryStringTop.norm_sq_gt`: every unitary string top satisfies `q ^ (N - 2) < ‖c₀‖²`.
* `TauCeti.IsUnitaryStringTop.eq_of_norm_sq_eq_zpow`: if `‖c₀‖² = q ^ z` for an integer `z`, then
  the string is standard and `z = N + m - 2`.
* `TauCeti.norm_sq_gt_of_isRoot_of_not_isRoot_mul`: if `P(c) = 0` and `P(q * c) ≠ 0`, then
  `q ^ (N - 2) < ‖c‖²`.
* `TauCeti.isRoot_mul_pow_of_norm_sq_mul_pow_eq`: if `P(c) = 0` and `‖c‖² * q ^ k = q ^ N` with
  `k ≥ 1`, then `c, c * q, …, c * q ^ (k - 1)` are all roots of `P`.
* `TauCeti.hasRootChain_of_norm_sq_mul_pow_eq`: the corresponding divisibility form
  `P.HasRootChain (P.comp (C c * X)) (q : ℂ) c k` in the sense of
  `TauCeti.Algebra.Polynomial.RootChain`.

## References

* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. École Norm. Sup. **19** (1986), 335–382.
* Connects to the geometric root chains of `TauCeti.Algebra.Polynomial.RootChain`, adapted from
  `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/LocalGL/SphericalChainLemma.lean`.
-/

public section

open Polynomial

namespace TauCeti

/-- The geometric string `{c₀, c₀ * q⁻¹, …, c₀ * q ^ (1 - m)}` of length `m` with top `c₀` and
base `q`. -/
noncomputable def geometricString (q : ℝ) (c₀ : ℂ) (m : ℕ) : Finset ℂ :=
  (Finset.range m).image fun i : ℕ ↦ c₀ * (q : ℂ) ^ (-(i : ℤ))

/-- The geometric string of length `0` is empty. -/
@[simp]
theorem geometricString_zero (q : ℝ) (c₀ : ℂ) : geometricString q c₀ 0 = ∅ := by
  simp [geometricString]

/-- Membership in `geometricString q c₀ m`. -/
@[simp]
theorem mem_geometricString {q : ℝ} {c₀ z : ℂ} {m : ℕ} :
    z ∈ geometricString q c₀ m ↔ ∃ i < m, c₀ * (q : ℂ) ^ (-(i : ℤ)) = z := by
  simp [geometricString]

/-- For a non-top element `c₀ * q ^ (-i)` (`0 < i < m`) of a geometric string with `q ≠ 0`,
multiplying by `q` stays in the string. -/
theorem mul_mem_geometricString_of_pos {q : ℝ} (hq : q ≠ 0) (c₀ : ℂ) {m i : ℕ}
    (hi₀ : 0 < i) (him : i < m) :
    (q : ℂ) * (c₀ * (q : ℂ) ^ (-(i : ℤ))) ∈ geometricString q c₀ m := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  rw [mem_geometricString]
  refine ⟨i - 1, Nat.sub_lt_of_lt him, ?_⟩
  have hexp : -((i - 1 : ℕ) : ℤ) = 1 + -(i : ℤ) := by omega
  rw [hexp, zpow_add₀ hqC, zpow_one]
  ring

/-- For an element `c₀ * q ^ (-i)` (`i < m`) of a geometric string with `q ≠ 0`, multiplying by
`q ^ j` (`j ≤ i`) stays in the string. -/
theorem mul_pow_mem_geometricString {q : ℝ} (hq : q ≠ 0) (c₀ : ℂ) {m i j : ℕ}
    (him : i < m) (hji : j ≤ i) :
    (c₀ * (q : ℂ) ^ (-(i : ℤ))) * (q : ℂ) ^ j ∈ geometricString q c₀ m := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  rw [mem_geometricString]
  refine ⟨i - j, lt_of_le_of_lt (Nat.sub_le i j) him, ?_⟩
  have hexp : -((i - j : ℕ) : ℤ) = -(i : ℤ) + (j : ℤ) := by omega
  rw [hexp, zpow_add₀ hqC, zpow_natCast, mul_assoc]

/-- The norm-squared condition on the top `c₀` of a unitary-dual geometric string of length `m ≥ 1`
at rank `N` and base `q`: either a standard (Speh) string with `‖c₀‖² = q ^ (N + m - 2)`, or a
complementary-series string with `q ^ (N + m - 3) < ‖c₀‖² < q ^ (N + m - 1)` and
`‖c₀‖² ≠ q ^ (N + m - 2)`. -/
def IsUnitaryStringTop (q : ℝ) (N m : ℕ) (c₀ : ℂ) : Prop :=
  0 < m ∧
    (‖c₀‖ ^ 2 = q ^ ((N + m : ℤ) - 2) ∨
      (q ^ ((N + m : ℤ) - 3) < ‖c₀‖ ^ 2 ∧ ‖c₀‖ ^ 2 < q ^ ((N + m : ℤ) - 1) ∧
        ‖c₀‖ ^ 2 ≠ q ^ ((N + m : ℤ) - 2)))

/-- Every unitary-dual string top at rank `N` with base `q > 1` satisfies `q ^ (N - 2) < ‖c₀‖²`. -/
theorem IsUnitaryStringTop.norm_sq_gt {q : ℝ} (hq : 1 < q) {N m : ℕ} {c₀ : ℂ}
    (h : IsUnitaryStringTop q N m c₀) : q ^ ((N : ℤ) - 2) < ‖c₀‖ ^ 2 := by
  rcases h with ⟨hm, hstd | ⟨hlo, -, -⟩⟩
  · rw [hstd]
    exact zpow_lt_zpow_right₀ hq (by omega)
  · exact lt_of_le_of_lt (zpow_le_zpow_right₀ hq.le (by omega)) hlo

/-- If a unitary-dual string top `c₀` has `‖c₀‖² = q ^ z` for an integer `z` (`q > 1`), then the
string cannot belong to the complementary series, so `z = N + m - 2`. -/
theorem IsUnitaryStringTop.eq_of_norm_sq_eq_zpow {q : ℝ} (hq : 1 < q) {N m : ℕ} {c₀ : ℂ}
    (h : IsUnitaryStringTop q N m c₀) {z : ℤ} (hz : ‖c₀‖ ^ 2 = q ^ z) :
    z = (N + m : ℤ) - 2 := by
  rcases h with ⟨-, hstd | ⟨hlo, hhi, hne⟩⟩
  · exact (zpow_right_strictMono₀ hq).injective (hz.symm.trans hstd)
  · rw [hz] at hlo hhi hne
    have h1 : (N + m : ℤ) - 3 < z := (zpow_lt_zpow_iff_right₀ hq).mp hlo
    have h2 : z < (N + m : ℤ) - 1 := (zpow_lt_zpow_iff_right₀ hq).mp hhi
    have hzeq : z = (N + m : ℤ) - 2 := by omega
    exact absurd (congrArg (q ^ ·) hzeq) hne

/-- **Strict lower bound for maximal roots in a unitary-dual string covering.** If every root of
`P ∈ ℂ[X]` belongs to a unitary-dual geometric string contained in the roots of `P`, then any root
`c` with `P(q * c) ≠ 0` is the top of its string and satisfies `q ^ (N - 2) < ‖c‖²`. -/
theorem norm_sq_gt_of_isRoot_of_not_isRoot_mul {q : ℝ} (hq : 1 < q) {N : ℕ} {P : ℂ[X]}
    (hcover : ∀ c : ℂ, P.IsRoot c →
      ∃ c₀ m, IsUnitaryStringTop q N m c₀ ∧ c ∈ geometricString q c₀ m ∧
        ∀ z ∈ geometricString q c₀ m, P.IsRoot z)
    {c : ℂ} (hc : P.IsRoot c) (hqc : ¬ P.IsRoot ((q : ℂ) * c)) :
    q ^ ((N : ℤ) - 2) < ‖c‖ ^ 2 := by
  obtain ⟨c₀, m, htop, hmem, hsub⟩ := hcover c hc
  obtain ⟨i, him, rfl⟩ := mem_geometricString.mp hmem
  have hi₀ : i = 0 := by
    by_contra hne
    exact hqc (hsub _ (mul_mem_geometricString_of_pos (by linarith) c₀
      (Nat.pos_of_ne_zero hne) him))
  subst hi₀
  simpa using htop.norm_sq_gt hq

/-- **Upward root chains from a unitary-dual string covering.** If every root of `P ∈ ℂ[X]` belongs
to a unitary-dual geometric string contained in the roots of `P`, and a root `c` satisfies
`‖c‖² * q ^ k = q ^ N` with `1 ≤ k`, then `c, c * q, …, c * q ^ (k - 1)` are all roots of `P`. -/
theorem isRoot_mul_pow_of_norm_sq_mul_pow_eq {q : ℝ} (hq : 1 < q) {N k : ℕ} {P : ℂ[X]}
    (hcover : ∀ c : ℂ, P.IsRoot c →
      ∃ c₀ m, IsUnitaryStringTop q N m c₀ ∧ c ∈ geometricString q c₀ m ∧
        ∀ z ∈ geometricString q c₀ m, P.IsRoot z)
    {c : ℂ} (hc : P.IsRoot c) (hnorm : ‖c‖ ^ 2 * q ^ k = q ^ N) {j : ℕ} (hj : j < k) :
    P.IsRoot (c * (q : ℂ) ^ j) := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := hq0.ne'
  obtain ⟨c₀, m, htop, hmem, hsub⟩ := hcover c hc
  obtain ⟨i, him, rfl⟩ := mem_geometricString.mp hmem
  -- Express `‖c₀‖²` as an integral power `q ^ (N - k + 2 * i)`.
  have hnorm_c : ‖c₀ * (q : ℂ) ^ (-(i : ℤ))‖ ^ 2 = ‖c₀‖ ^ 2 * q ^ (-(2 * (i : ℤ))) := by
    have hexp : -(i : ℤ) * ((2 : ℕ) : ℤ) = -(2 * (i : ℤ)) := by push_cast; ring
    rw [norm_mul, mul_pow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le,
      ← zpow_natCast (q ^ (-(i : ℤ))), ← zpow_mul, hexp]
  have hnorm_c₀ : ‖c₀‖ ^ 2 = q ^ ((N : ℤ) - (k : ℤ) + 2 * (i : ℤ)) := by
    have hmul : ‖c₀‖ ^ 2 * q ^ (-(2 * (i : ℤ)) + (k : ℤ)) = q ^ (N : ℤ) := by
      rw [zpow_add₀ hqne, ← mul_assoc, ← hnorm_c, zpow_natCast, hnorm, zpow_natCast]
    have hmul' := congrArg (· * q ^ (2 * (i : ℤ) - (k : ℤ))) hmul
    simp only [mul_assoc, ← zpow_add₀ hqne] at hmul'
    have hzero : -(2 * (i : ℤ)) + (k : ℤ) + (2 * (i : ℤ) - (k : ℤ)) = 0 := by ring
    have hexp : (N : ℤ) + (2 * (i : ℤ) - (k : ℤ)) = (N : ℤ) - (k : ℤ) + 2 * (i : ℤ) := by ring
    rw [hzero, zpow_zero, mul_one, hexp] at hmul'
    exact hmul'
  -- The top norm is an integral power of `q`, forcing a standard string with `k = 2 * i + 2 - m`.
  have hz := htop.eq_of_norm_sq_eq_zpow hq hnorm_c₀
  have hji : j ≤ i := by omega
  exact hsub _ (mul_pow_mem_geometricString hqne c₀ him hji)

/-- **Divisibility form of upward root chains.** Under the hypotheses of
`isRoot_mul_pow_of_norm_sq_mul_pow_eq`, the distinct powers `(q : ℂ) ^ j` (`j < k`) are roots of
`P.comp (C c * X)`, yielding `P.HasRootChain (P.comp (C c * X)) (q : ℂ) c k`. -/
theorem hasRootChain_of_norm_sq_mul_pow_eq {q : ℝ} (hq : 1 < q) {N k : ℕ} {P : ℂ[X]}
    (hcover : ∀ c : ℂ, P.IsRoot c →
      ∃ c₀ m, IsUnitaryStringTop q N m c₀ ∧ c ∈ geometricString q c₀ m ∧
        ∀ z ∈ geometricString q c₀ m, P.IsRoot z)
    {c : ℂ} (hc : P.IsRoot c) (hnorm : ‖c‖ ^ 2 * q ^ k = q ^ N) :
    P.HasRootChain (P.comp (C c * X)) (q : ℂ) c k := by
  have hdvd : (∏ j ∈ Finset.range k, (X - C ((q : ℂ) ^ j))) ∣ P.comp (C c * X) := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) (fun j hj ↦ ?_)
    · refine isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr fun h ↦ hab ?_))
      have hreal : q ^ a = q ^ b := by exact_mod_cast h
      exact (pow_right_strictMono₀ hq).injective hreal
    · rw [dvd_iff_isRoot, IsRoot, eval_comp, eval_mul, eval_C, eval_X]
      exact isRoot_mul_pow_of_norm_sq_mul_pow_eq hq hcover hc hnorm (Finset.mem_range.mp hj)
  obtain ⟨S, hS⟩ := hdvd
  exact hasRootChain_iff.mpr
    ⟨S, hS, ⟨∏ j ∈ Finset.range k, (X - C ((q : ℂ) ^ j)), by rw [hS, mul_comm]⟩⟩

end TauCeti

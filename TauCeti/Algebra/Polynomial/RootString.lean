/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Algebra.Order.Field.Power

/-!
# Geometric root strings and Tadić's unramified unitary dual bounds

In Tadić's classification of the unramified unitary dual of `GL_N` over a non-archimedean local
field with residue cardinality `q > 1`, the roots of the Hecke polynomial `P` of an irreducible
unitary spherical representation decompose (counted with multiplicity) into geometric *strings*
`{c, q⁻¹ • c, …, q^(1 - m) • c}` of length `m ≥ 1` with top `c` of two types:

1. **Unitary (Speh) strings**: `‖c‖ ^ 2 = q ^ (N + m - 2)`.
2. **Complementary-series strings**: `q ^ (N + m - 3) < ‖c‖ ^ 2 < q ^ (N + m - 1)` with
   `‖c‖ ^ 2 ≠ q ^ (N + m - 2)`.

This file develops the abstract string decomposition over any normed `ℝ`-vector space (and normed
field `K` over `ℝ`, in particular `ℂ` where `q • c = (q : ℂ) * c`) and deduces the two root
properties from the unitary-dual string decomposition:

* **Top-of-string strict bound**: if `c` is a root of `P` and `q • c` is not a root of `P`, then
  `c` is the top of every string containing it, and hence `q ^ (N - 2) < ‖c‖ ^ 2`.
* **Integral-power root chain**: if `c` is a root of `P` and `‖c‖ ^ 2 * q ^ k = q ^ N`, then the
  string containing `c` must be a unitary string, and `(q ^ j) • c` is a root of `P` for every
  `j < k`.

## Main definitions

* `Polynomial.rootString`: the geometric string `{q ^ (-i) • c | i < m}` of length `m` with top `c`
  and ratio `q`, as a `Multiset`.
* `Polynomial.IsUnitaryRootString`: predicate for a unitary (Speh) string (`1 ≤ m` and
  `‖c‖ ^ 2 = q ^ (N + m - 2)`).
* `Polynomial.IsComplementaryRootString`: predicate for a complementary-series string (`1 ≤ m`,
  `q ^ (N + m - 3) < ‖c‖ ^ 2 < q ^ (N + m - 1)`, and `‖c‖ ^ 2 ≠ q ^ (N + m - 2)`).
* `Polynomial.IsUnitaryDualRootString`: disjunction of `IsUnitaryRootString` and
  `IsComplementaryRootString`.

## Main results

* `Polynomial.mem_rootString_iff`, `Polynomial.card_rootString`, `Polynomial.rootString_zero`,
  `Polynomial.top_mem_rootString`, `Polynomial.pow_smul_mem_rootString`: basic membership,
  cardinality, and upward-shift API for `Polynomial.rootString`.
* `Polynomial.lt_norm_sq_of_isUnitaryDualRootString`: every unitary-dual string top satisfies
  `q ^ (N - 2) < ‖c‖ ^ 2`.
* `Polynomial.isUnitaryRootString_and_le_of_norm_sq_mul_pow_eq`: a root `c = q ^ (-i) • c₀` in a
  unitary-dual string satisfying `‖c‖ ^ 2 * q ^ k = q ^ N` forces the string to be unitary and
  `k ≤ i + 1`.
* `Polynomial.lt_norm_sq_of_isRoot_of_not_isRoot_smul`: if `P.roots` is a multiset union of
  unitary-dual strings, `P.IsRoot c`, and `¬ P.IsRoot (q • c)`, then `q ^ (N - 2) < ‖c‖ ^ 2`.
* `Polynomial.isRoot_pow_smul_of_isRoot_of_norm_sq_mul_pow_eq`: if `P.roots` is a multiset union of
  unitary-dual strings, `P.IsRoot c`, and `‖c‖ ^ 2 * q ^ k = q ^ N`, then `P.IsRoot ((q ^ j) • c)`
  for all `j < k`.

## References

* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. École Norm. Sup. 19 (1986), Theorem D,
  pp. 338–339.
-/

public section

namespace Polynomial

section RootString

variable {K : Type*}

/-- The geometric root string `{c, q⁻¹ • c, …, q^(1 - m) • c}` of length `m` with top `c` and
ratio `q`, as a multiset. -/
noncomputable def rootString [SMul ℝ K] (q : ℝ) (c : K) (m : ℕ) : Multiset K :=
  (Finset.range m).val.map fun i : ℕ ↦ (q ^ (-(i : ℤ))) • c

/-- Membership characterization for `Polynomial.rootString`. -/
@[simp]
theorem mem_rootString_iff [SMul ℝ K] {q : ℝ} {c z : K} {m : ℕ} :
    z ∈ rootString q c m ↔ ∃ i < m, (q ^ (-(i : ℤ))) • c = z := by
  simp [rootString]

/-- A geometric root string of length `m` has cardinality `m`. -/
@[simp]
theorem card_rootString [SMul ℝ K] (q : ℝ) (c : K) (m : ℕ) :
    (rootString q c m).card = m := by
  simp [rootString]

/-- A geometric root string of length `0` is empty. -/
@[simp]
theorem rootString_zero [SMul ℝ K] (q : ℝ) (c : K) :
    rootString q c 0 = 0 := by
  simp [rootString]

/-- The top `c` lies in every nonempty geometric root string `rootString q c m`. -/
theorem top_mem_rootString [AddCommMonoid K] [Module ℝ K] {q : ℝ} {c : K} {m : ℕ} (hm : 1 ≤ m) :
    c ∈ rootString q c m :=
  mem_rootString_iff.mpr ⟨0, hm, by simp⟩

/-- Multiplying the `i`-th element of a geometric root string by `q ^ j` (`j ≤ i`) stays in the
string. -/
theorem pow_smul_mem_rootString [AddCommMonoid K] [Module ℝ K] {q : ℝ} (hq : q ≠ 0)
    {c : K} {m i j : ℕ} (hi : i < m) (hji : j ≤ i) :
    (q ^ j) • ((q ^ (-(i : ℤ))) • c) ∈ rootString q c m := by
  refine mem_rootString_iff.mpr ⟨i - j, lt_of_le_of_lt (Nat.sub_le i j) hi, ?_⟩
  rw [smul_smul, ← zpow_natCast q j, ← zpow_add₀ hq]
  congr 2
  omega

/-- A unitary (Speh) root string of length `m ≥ 1` with top `c` for rank `N` and parameter `q`:
`‖c‖ ^ 2 = q ^ (N + m - 2)`. -/
def IsUnitaryRootString [Norm K] (q : ℝ) (N : ℕ) (c : K) (m : ℕ) : Prop :=
  1 ≤ m ∧ ‖c‖ ^ 2 = q ^ ((N : ℤ) + m - 2)

/-- A complementary-series root string of length `m ≥ 1` with top `c` for rank `N` and parameter
`q`: `q ^ (N + m - 3) < ‖c‖ ^ 2 < q ^ (N + m - 1)` and `‖c‖ ^ 2 ≠ q ^ (N + m - 2)`. -/
def IsComplementaryRootString [Norm K] (q : ℝ) (N : ℕ) (c : K) (m : ℕ) : Prop :=
  1 ≤ m ∧ q ^ ((N : ℤ) + m - 3) < ‖c‖ ^ 2 ∧ ‖c‖ ^ 2 < q ^ ((N : ℤ) + m - 1) ∧
    ‖c‖ ^ 2 ≠ q ^ ((N : ℤ) + m - 2)

/-- A root string occurring in Tadić's classification of the unramified unitary dual of `GL_N`:
either a unitary (Speh) string or a complementary-series string. -/
def IsUnitaryDualRootString [Norm K] (q : ℝ) (N : ℕ) (c : K) (m : ℕ) : Prop :=
  IsUnitaryRootString q N c m ∨ IsComplementaryRootString q N c m

/-- Every unitary-dual root string top satisfies the strict lower bound `q ^ (N - 2) < ‖c‖ ^ 2`. -/
theorem lt_norm_sq_of_isUnitaryDualRootString [Norm K] {q : ℝ} (hq : 1 < q) {N m : ℕ} {c : K}
    (h : IsUnitaryDualRootString q N c m) :
    q ^ ((N : ℤ) - 2) < ‖c‖ ^ 2 := by
  rcases h with ⟨hm, hnorm⟩ | ⟨hm, hlo, -, -⟩
  · rw [hnorm]
    exact (zpow_lt_zpow_iff_right₀ hq).mpr (by omega)
  · exact lt_of_le_of_lt ((zpow_le_zpow_iff_right₀ hq).mpr (by omega)) hlo

/-- If an element `c = q ^ (-i) • c₀` of a unitary-dual root string satisfies
`‖c‖ ^ 2 * q ^ k = q ^ N`, then the string is unitary and `k ≤ i + 1`. -/
theorem isUnitaryRootString_and_le_of_norm_sq_mul_pow_eq [SeminormedAddCommGroup K]
    [NormedSpace ℝ K] {q : ℝ} (hq : 1 < q) {N m i k : ℕ} {c₀ c : K}
    (h : IsUnitaryDualRootString q N c₀ m) (hi : i < m)
    (hc : (q ^ (-(i : ℤ))) • c₀ = c) (hnorm : ‖c‖ ^ 2 * q ^ k = q ^ N) :
    IsUnitaryRootString q N c₀ m ∧ k ≤ i + 1 := by
  have hq0 : 0 < q := by linarith
  have hqne : q ≠ 0 := hq0.ne'
  have hc₀_norm : ‖c₀‖ ^ 2 = q ^ ((N : ℤ) - k + 2 * i) := by
    have hnorm_c : ‖c‖ ^ 2 = q ^ (-(2 * (i : ℤ))) * ‖c₀‖ ^ 2 := by
      rw [← hc, norm_smul, Real.norm_of_nonneg (zpow_nonneg hq0.le _), mul_pow, ← zpow_natCast,
        ← zpow_mul]
      congr 2
      push_cast
      ring
    have hmul : q ^ (-(2 * (i : ℤ))) * ‖c₀‖ ^ 2 * q ^ (k : ℤ) = q ^ (N : ℤ) := by
      simpa [hnorm_c] using hnorm
    refine mul_right_cancel₀ (zpow_ne_zero (-(2 * (i : ℤ)) + k) hqne) ?_
    calc
      ‖c₀‖ ^ 2 * q ^ (-(2 * (i : ℤ)) + k) =
          q ^ (-(2 * (i : ℤ))) * ‖c₀‖ ^ 2 * q ^ (k : ℤ) := by
        rw [zpow_add₀ hqne]; ring
      _ = q ^ (N : ℤ) := hmul
      _ = q ^ ((N : ℤ) - k + 2 * i) * q ^ (-(2 * (i : ℤ)) + k) := by
        rw [← zpow_add₀ hqne]; congr 1; ring
  rcases h with ⟨hm, hUnorm⟩ | ⟨-, hlo, hhi, hne⟩
  · refine ⟨⟨hm, hUnorm⟩, ?_⟩
    have hexp : (N : ℤ) - k + 2 * i = (N : ℤ) + m - 2 :=
      (zpow_right_strictMono₀ hq).injective (hc₀_norm.symm.trans hUnorm)
    omega
  · exfalso
    rw [hc₀_norm, zpow_lt_zpow_iff_right₀ hq] at hlo hhi
    exact hne (hc₀_norm.trans (congrArg (q ^ ·) (by omega)))

end RootString

section PolynomialRoots

variable {K : Type*} [NormedField K] [NormedSpace ℝ K]

/-- **Top-of-string strict bound**: if the roots of `P ≠ 0` form a multiset union of unitary-dual
root strings for `(q, N)` with `1 < q`, and `c` is a root of `P` such that `q • c` is not a root
of `P`, then `q ^ (N - 2) < ‖c‖ ^ 2`. -/
theorem lt_norm_sq_of_isRoot_of_not_isRoot_smul {P : K[X]} {q : ℝ} {N : ℕ} {c : K}
    (hq : 1 < q) {S : Multiset (K × ℕ)} (hS : ∀ s ∈ S, IsUnitaryDualRootString q N s.fst s.snd)
    (hP : P ≠ 0) (hroots : P.roots = S.bind fun s ↦ rootString q s.fst s.snd)
    (hc : P.IsRoot c) (hqc : ¬ P.IsRoot (q • c)) :
    q ^ ((N : ℤ) - 2) < ‖c‖ ^ 2 := by
  have hcmem : c ∈ S.bind fun s ↦ rootString q s.fst s.snd := by
    rw [← hroots, mem_roots hP]; exact hc
  obtain ⟨⟨c₀, m⟩, hs, i, hi, rfl⟩ := by
    simpa only [Multiset.mem_bind, mem_rootString_iff] using hcmem
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · simpa using lt_norm_sq_of_isUnitaryDualRootString hq (hS (c₀, m) hs)
  · exfalso
    apply hqc
    rw [← mem_roots hP, hroots, Multiset.mem_bind]
    refine ⟨(c₀, m), hs, ?_⟩
    simpa only [pow_one] using pow_smul_mem_rootString (by linarith) hi hipos

/-- **Integral-power root chain**: if the roots of `P ≠ 0` form a multiset union of unitary-dual
root strings for `(q, N)` with `1 < q`, and `c` is a root of `P` satisfying
`‖c‖ ^ 2 * q ^ k = q ^ N`, then `(q ^ j) • c` is a root of `P` for every `j < k`. -/
theorem isRoot_pow_smul_of_isRoot_of_norm_sq_mul_pow_eq {P : K[X]} {q : ℝ} {N k : ℕ} {c : K}
    (hq : 1 < q) {S : Multiset (K × ℕ)} (hS : ∀ s ∈ S, IsUnitaryDualRootString q N s.fst s.snd)
    (hP : P ≠ 0) (hroots : P.roots = S.bind fun s ↦ rootString q s.fst s.snd)
    (hc : P.IsRoot c) (hnorm : ‖c‖ ^ 2 * q ^ k = q ^ N) {j : ℕ} (hj : j < k) :
    P.IsRoot ((q ^ j) • c) := by
  have hcmem : c ∈ S.bind fun s ↦ rootString q s.fst s.snd := by
    rw [← hroots, mem_roots hP]; exact hc
  obtain ⟨⟨c₀, m⟩, hs, i, hi, hceq⟩ := by
    simpa only [Multiset.mem_bind, mem_rootString_iff] using hcmem
  obtain ⟨-, hki⟩ := isUnitaryRootString_and_le_of_norm_sq_mul_pow_eq hq (hS (c₀, m) hs) hi hceq
    hnorm
  rw [← mem_roots hP, hroots, Multiset.mem_bind]
  refine ⟨(c₀, m), hs, ?_⟩
  rw [← hceq]
  exact pow_smul_mem_rootString (by linarith) hi (by omega)

end PolynomialRoots

end Polynomial

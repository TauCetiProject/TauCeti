/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
import TauCeti.Algebra.Polynomial.BigOperators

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

* If `1 < q`, every root `c` of `P` whose upward translate `q * c` is not a root satisfies the
  strict lower bound `q ^ (N - 2) < ‖c‖ ^ 2`.
* If `0 < q`, every root `c` of `P` satisfying `‖c‖ ^ 2 * q ^ k = q ^ N` generates the upward
  root chain `P.IsRoot (c * q ^ j)` for every `j < k`.

## Main declarations

* `TauCeti.rootString` and `TauCeti.mem_rootString_iff`: the finite set `{c * q ^ (-i) | i < m}`
  and its membership characterization.
* `TauCeti.rootStringMultiset` counts each position of a string, including repeated roots.
* `TauCeti.IsUnitaryRootString` and `TauCeti.isUnitaryRootString_iff`: the Speh-string norm
  condition `‖c‖ ^ 2 = q ^ (N + m - 2)` and its characterization.
* `TauCeti.IsComplementaryRootString` and `TauCeti.isComplementaryRootString_iff`: the
  complementary-series norm condition `q ^ (N + m - 3) < ‖c‖ ^ 2 < q ^ (N + m - 1)` with
  `‖c‖ ^ 2 ≠ q ^ (N + m - 2)` and its characterization.
* `TauCeti.not_isComplementaryRootString_of_norm_sq_eq_zpow`: a complementary-series string
  cannot have `‖c₀‖ ^ 2` equal to an integer power of `q`.
* `TauCeti.eq_of_mem_rootString_of_mul_notMem`: an element of a string whose `q`-multiple
  leaves the string is its top.
* `TauCeti.zpow_lt_norm_sq_of_mem_rootString_of_mul_notMem`: strict lower bound
  `q ^ (N - 2) < ‖c‖ ^ 2` for a top element of a unitary or complementary-series string.
* `TauCeti.mul_pow_mem_rootString_of_norm_sq_mul_pow_eq`: upward root chain
  `c * q ^ j ∈ rootString q c₀ m` for `j < k` when `‖c‖ ^ 2 * q ^ k = q ^ N`.
* `TauCeti.HasTadicStringDecomposition` and `TauCeti.hasTadicStringDecomposition_iff`: the
  predicate that every root of a complex polynomial lies in a unitary or complementary-series
  string of roots of that polynomial, and its characterization.
* `TauCeti.hasTadicStringDecomposition_prod_X_sub_C`: a product of the linear factors of
  unitary and complementary strings has a Tadić string decomposition.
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

/-- The multiset of the `m` positions of a root string with top `c` and scale `q`. -/
noncomputable def rootStringMultiset (q : ℝ) (c : ℂ) (m : ℕ) : Multiset ℂ :=
  (Finset.range m).val.map fun j : ℕ ↦ c * (q : ℂ) ^ (-(j : ℤ))

/-- An empty string contributes no roots. -/
@[simp]
theorem rootStringMultiset_zero (q : ℝ) (c : ℂ) : rootStringMultiset q c 0 = 0 := by
  simp [rootStringMultiset]

/-- The cardinality of a root string counted with multiplicity is its length. -/
@[simp]
theorem card_rootStringMultiset (q : ℝ) (c : ℂ) (m : ℕ) :
    (rootStringMultiset q c m).card = m := by
  simp [rootStringMultiset]

/-- Forgetting multiplicities recovers the underlying root string. -/
@[simp]
theorem toFinset_rootStringMultiset (q : ℝ) (c : ℂ) (m : ℕ) :
    (rootStringMultiset q c m).toFinset = rootString q c m := by
  simp [rootStringMultiset, rootString, Multiset.toFinset_map]

/-- A root occurs in a string precisely when it is the root at some position. -/
@[simp]
theorem mem_rootStringMultiset_iff {q : ℝ} {c x : ℂ} {m : ℕ} :
    x ∈ rootStringMultiset q c m ↔ ∃ j : Fin m, c * (q : ℂ) ^ (-((j : ℕ) : ℤ)) = x := by
  rw [← Multiset.mem_toFinset, toFinset_rootStringMultiset, mem_rootString_iff]
  simp [Fin.exists_iff]

/-- The multiset of a string is the sum of the singleton roots indexed by its positions. -/
theorem rootStringMultiset_eq_sum (q : ℝ) (c : ℂ) (m : ℕ) :
    rootStringMultiset q c m = ∑ j : Fin m, {c * (q : ℂ) ^ (-((j : ℕ) : ℤ))} := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ({c * (q : ℂ) ^ (-(j : ℤ))} : Multiset ℂ)),
    rootStringMultiset, ← Multiset.sum_map_singleton (Multiset.map _ _), Multiset.map_map,
    Finset.sum_map_val]
  rfl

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

/-- Squared norm of a string element `c₀ * q ^ (-i)` for a real scale `q`. -/
private theorem norm_sq_mul_zpow_neg (q : ℝ) (c₀ : ℂ) (i : ℕ) :
    ‖c₀ * (q : ℂ) ^ (-(i : ℤ))‖ ^ 2 = ‖c₀‖ ^ 2 * q ^ (-(2 * (i : ℤ))) := by
  have h : (|q| ^ i) ^ 2 = q ^ (2 * (i : ℤ)) := by
    rw [← pow_mul, mul_comm i 2, pow_mul, sq_abs, ← pow_mul]
    norm_cast
  simp [mul_pow, h]

/-- A complementary-series string cannot have `‖c₀‖ ^ 2` equal to an integer power of `q`. -/
theorem not_isComplementaryRootString_of_norm_sq_eq_zpow {q : ℝ} {N e : ℤ} {c₀ : ℂ}
    {m : ℕ} (hnorm : ‖c₀‖ ^ 2 = q ^ e) :
    ¬ IsComplementaryRootString q N c₀ m := by
  rintro ⟨hlo, hhi, hne⟩
  have hsq : 0 ≤ q ^ e := hnorm ▸ sq_nonneg ‖c₀‖
  rw [hnorm] at hlo hhi hne
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases eq_or_ne e 0 with rfl | he <;> rcases eq_or_ne (N + (m : ℤ) - 1) 0 with h1 | h1
    · simp [h1] at hhi
    · simp [zero_zpow _ h1] at hhi
      norm_num at hhi
    · have h3 : N + (m : ℤ) - 3 ≠ 0 := by omega
      simp [zero_zpow _ he, zero_zpow _ h3] at hlo
    · simp [zero_zpow _ he, zero_zpow _ h1] at hhi
  · have habs_pos : 0 < |q| := abs_pos.mpr hq0
    have hhi_pos : 0 < q ^ (N + (m : ℤ) - 1) := lt_of_le_of_lt hsq hhi
    have habs_eq (z : ℤ) (hz : 0 < q ^ z) : q ^ z = |q| ^ z := by
      rw [← abs_of_pos hz, ← Real.norm_eq_abs, norm_zpow, Real.norm_eq_abs]
    have h3_eq : q ^ (N + (m : ℤ) - 3) = |q| ^ (N + (m : ℤ) - 3) := by
      have hsub : q ^ (N + (m : ℤ) - 3) = q ^ (N + (m : ℤ) - 1) / q ^ (2 : ℤ) := by
        rw [← zpow_sub₀ hq0]; congr 1; omega
      have hsub' : |q| ^ (N + (m : ℤ) - 3) = |q| ^ (N + (m : ℤ) - 1) / |q| ^ (2 : ℤ) := by
        rw [← zpow_sub₀ habs_pos.ne']; congr 1; omega
      rw [hsub, hsub', habs_eq _ hhi_pos, zpow_ofNat, zpow_ofNat, sq_abs]
    have he_pos : 0 < q ^ e := lt_trans (h3_eq ▸ zpow_pos habs_pos _) hlo
    have hlo' : |q| ^ (N + (m : ℤ) - 3) < |q| ^ e := by
      rwa [← habs_eq _ he_pos, ← h3_eq]
    have hhi' : |q| ^ e < |q| ^ (N + (m : ℤ) - 1) := by
      rwa [← habs_eq _ he_pos, ← habs_eq _ hhi_pos]
    rcases lt_trichotomy |q| 1 with hlt | heq1 | hgt
    · have := (zpow_lt_zpow_iff_right_of_lt_one₀ habs_pos hlt).mp (lt_trans hlo' hhi')
      omega
    · simp [heq1] at hlo'
    · have h1 := (zpow_lt_zpow_iff_right₀ hgt).mp hlo'
      have h2 := (zpow_lt_zpow_iff_right₀ hgt).mp hhi'
      exact hne (by congr 1; omega)

/-- An element of `rootString q c₀ m` whose upward `q`-translate leaves the string must be the
top `c₀`. -/
theorem eq_of_mem_rootString_of_mul_notMem {q : ℝ} {c c₀ : ℂ} {m : ℕ}
    (hc : c ∈ rootString q c₀ m) (hqc : (q : ℂ) * c ∉ rootString q c₀ m) :
    c = c₀ := by
  obtain ⟨i, hi, rfl⟩ := mem_rootString_iff.mp hc
  rcases i with _ | i
  · simp
  · exfalso
    apply hqc
    rcases eq_or_ne q 0 with rfl | hq
    · have h0 : (0 : ℂ) ^ (-1 + -(i : ℤ)) = 0 := zero_zpow _ (by omega)
      exact mem_rootString_iff.mpr ⟨i + 1, hi, by simp [h0]⟩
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
  obtain rfl : c = c₀ := eq_of_mem_rootString_of_mul_notMem hc hqc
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
  have hq0 : q ≠ 0 := hq.ne'
  -- Express `‖c₀‖ ^ 2` as an integer power of `q`.
  have hnorm_c₀ : ‖c₀‖ ^ 2 = q ^ (N - (k : ℤ) + 2 * (i : ℤ)) := by
    rw [norm_sq_mul_zpow_neg, mul_assoc, ← zpow_natCast q k, ← zpow_add₀ hq0] at hnorm
    rw [eq_div_of_mul_eq (zpow_ne_zero _ hq0) hnorm, ← zpow_sub₀ hq0]
    congr 1
    omega
  -- A complementary-series string cannot have `‖c₀‖ ^ 2` equal to an integer power of `q`.
  have hU : IsUnitaryRootString q N c₀ m :=
    hs.resolve_right (not_isComplementaryRootString_of_norm_sq_eq_zpow hnorm_c₀)
  -- Compare exponents of `q` to get `k ≤ i + 1`, so `i - j < m`.
  have hexp : N - (k : ℤ) + 2 * (i : ℤ) = N + (m : ℤ) - 2 :=
    zpow_right_injective₀ hq hq1 (hnorm_c₀.symm.trans hU)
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

/-- The product of the linear factors of a family of strings has a Tadić string decomposition
if each nonempty string is unitary or complementary. Only the set of positions needs to be
finite, so the family can contain arbitrarily many empty strings. -/
theorem hasTadicStringDecomposition_prod_X_sub_C {ι : Type*} {q : ℝ} {N : ℤ} {lengths : ι → ℕ}
    [Fintype (Σ a, Fin (lengths a))] (c : ι → ℂ)
    (hc : ∀ a, 0 < lengths a →
      IsUnitaryRootString q N (c a) (lengths a) ∨ IsComplementaryRootString q N (c a) (lengths a)) :
    HasTadicStringDecomposition q N (∏ x : Σ a, Fin (lengths a),
      (X - C (c x.1 * (q : ℂ) ^ (-((x.2 : ℕ) : ℤ))))) := by
  let r (x : Σ a, Fin (lengths a)) := c x.1 * (q : ℂ) ^ (-((x.2 : ℕ) : ℤ))
  have hroot (z : ℂ) := isRoot_C_mul_prod_X_sub_C_iff one_ne_zero Finset.univ r z
  simp only [map_one, one_mul, Finset.mem_univ, true_and] at hroot
  rw [hasTadicStringDecomposition_iff]
  intro z hz
  obtain ⟨⟨a, j⟩, hj⟩ := (hroot z).mp hz
  refine ⟨c a, lengths a, mem_rootString_iff.mpr ⟨j, j.isLt, hj⟩, ?_, hc a (Fin.pos j)⟩
  intro w hw
  obtain ⟨k, hk, hkw⟩ := mem_rootString_iff.mp hw
  exact (hroot w).mpr ⟨⟨a, ⟨k, hk⟩⟩, hkw⟩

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

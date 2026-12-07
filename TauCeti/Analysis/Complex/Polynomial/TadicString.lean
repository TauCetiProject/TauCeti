/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tadić strings and root-chain bounds for complex polynomials

For a real base `q` and a vector `c` in a real normed space `E`, the *geometric string* of length
`m` with top `c` (`TauCeti.geometricString q c m`) is the multiset
`{c, q⁻¹ • c, …, q^(1 - m) • c}`. When `1 < q` and `N : ℤ`, a geometric string of positive length
`m` is:

* *unitary* (`TauCeti.IsUnitaryString q N c m`) if `‖c‖ ^ 2 = q ^ (N + m - 2)`;
* *complementary* (`TauCeti.IsComplementaryString q N c m`) if
  `q ^ (N + m - 3) < ‖c‖ ^ 2 < q ^ (N + m - 1)` and `‖c‖ ^ 2 ≠ q ^ (N + m - 2)`;
* a *Tadić string* (`TauCeti.IsTadicString q N c m`) if it is unitary or complementary.

These two families of strings arise from Tadić's classification of the unramified unitary dual of
`GL_N` over a non-archimedean local field with residue cardinality `q`. From the string
decomposition of the roots of a nonzero polynomial `P : ℂ[X]` (`TauCeti.IsTadicRootDecomposition`),
two consequences follow directly:

1. If `P.IsRoot c` and `¬ P.IsRoot ((q : ℂ) * c)`, then `c` is the top of every string containing
   it, so `q ^ (N - 2) < ‖c‖ ^ 2`.
2. If `P.IsRoot c` and `‖c‖ ^ 2 * q ^ k = q ^ N`, then the string containing `c` must be unitary,
   forcing `c, q * c, …, q ^ (k - 1) * c` to be roots of `P`.

## Main definitions

* `TauCeti.geometricString`: the multiset `{q ^ (-i : ℤ) • c | 0 ≤ i < m}` in a real normed space.
* `TauCeti.IsUnitaryString`, `TauCeti.IsComplementaryString`, `TauCeti.IsTadicString`: the
  unitary, complementary, and combined Tadić string conditions for `(q, N)`.
* `TauCeti.IsTadicRootDecomposition`: a nonzero polynomial `P : ℂ[X]` whose multiset of roots is
  a multiset union of Tadić strings for `(q, N)`.

## Main results

* `TauCeti.mem_geometricString`, `TauCeti.card_geometricString`,
  `TauCeti.self_mem_geometricString`, `TauCeti.smul_mem_geometricString_of_ne_top`: membership,
  cardinality, and upward step inside a geometric string.
* `TauCeti.isUnitaryString_def`, `TauCeti.isComplementaryString_def`, `TauCeti.isTadicString_def`,
  `TauCeti.isTadicRootDecomposition_def`: defining equivalences.
* `TauCeti.IsTadicString.norm_sq_gt`: for `1 < q`, the top `c₀` of any Tadić string satisfies
  `q ^ (N - 2) < ‖c₀‖ ^ 2`.
* `TauCeti.IsTadicString.isUnitaryString_of_norm_sq_eq_zpow`: for `1 < q`, a Tadić string whose
  top has `‖c₀‖ ^ 2 = q ^ n` (`n : ℤ`) is unitary.
* `TauCeti.IsTadicString.pow_smul_mem_of_norm_sq_mul_pow_eq`: for `1 < q`, an element `c` of a
  Tadić string with `‖c‖ ^ 2 * q ^ k = q ^ N` has `(q ^ j) • c` in the same string for all
  `j < k`.
* `TauCeti.IsTadicRootDecomposition.norm_sq_gt_of_not_isRoot_mul`: if `P.IsRoot c` and
  `¬ P.IsRoot ((q : ℂ) * c)`, then `q ^ (N - 2) < ‖c‖ ^ 2`.
* `TauCeti.IsTadicRootDecomposition.isRoot_mul_pow_of_norm_sq_mul_pow_eq`: if `P.IsRoot c` and
  `‖c‖ ^ 2 * q ^ k = q ^ N`, then `P.IsRoot (c * (q : ℂ) ^ j)` for all `j < k`.

## References

* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. École Norm. Sup. (4) 19 (1986), 335–382,
  Theorem D.
-/

public section

open Polynomial

namespace TauCeti

section Norm

variable {E : Type*} [Norm E]

/-- A geometric string of length `m` with top `c` is *unitary* for `(q, N)` if `0 < m` and
`‖c‖ ^ 2 = q ^ (N + m - 2)`. -/
def IsUnitaryString (q : ℝ) (N : ℤ) (c : E) (m : ℕ) : Prop :=
  0 < m ∧ ‖c‖ ^ 2 = q ^ (N + m - 2)

/-- Defining equivalence for `TauCeti.IsUnitaryString`. -/
theorem isUnitaryString_def (q : ℝ) (N : ℤ) (c : E) (m : ℕ) :
    IsUnitaryString q N c m ↔ 0 < m ∧ ‖c‖ ^ 2 = q ^ (N + m - 2) :=
  Iff.rfl

/-- A geometric string of length `m` with top `c` is *complementary* for `(q, N)` if `0 < m`,
`q ^ (N + m - 3) < ‖c‖ ^ 2 < q ^ (N + m - 1)`, and `‖c‖ ^ 2 ≠ q ^ (N + m - 2)`. -/
def IsComplementaryString (q : ℝ) (N : ℤ) (c : E) (m : ℕ) : Prop :=
  0 < m ∧ q ^ (N + m - 3) < ‖c‖ ^ 2 ∧ ‖c‖ ^ 2 < q ^ (N + m - 1) ∧ ‖c‖ ^ 2 ≠ q ^ (N + m - 2)

/-- Defining equivalence for `TauCeti.IsComplementaryString`. -/
theorem isComplementaryString_def (q : ℝ) (N : ℤ) (c : E) (m : ℕ) :
    IsComplementaryString q N c m ↔
      0 < m ∧ q ^ (N + m - 3) < ‖c‖ ^ 2 ∧ ‖c‖ ^ 2 < q ^ (N + m - 1) ∧
        ‖c‖ ^ 2 ≠ q ^ (N + m - 2) :=
  Iff.rfl

/-- A *Tadić string* for `(q, N)` is either a unitary string or a complementary string. -/
def IsTadicString (q : ℝ) (N : ℤ) (c : E) (m : ℕ) : Prop :=
  IsUnitaryString q N c m ∨ IsComplementaryString q N c m

/-- Defining equivalence for `TauCeti.IsTadicString`. -/
theorem isTadicString_def (q : ℝ) (N : ℤ) (c : E) (m : ℕ) :
    IsTadicString q N c m ↔ IsUnitaryString q N c m ∨ IsComplementaryString q N c m :=
  Iff.rfl

/-- For `1 < q`, the top `c₀` of any Tadić string for `(q, N)` satisfies
`q ^ (N - 2) < ‖c₀‖ ^ 2`. -/
theorem IsTadicString.norm_sq_gt {q : ℝ} (hq : 1 < q) {N : ℤ} {c₀ : E} {m : ℕ}
    (h : IsTadicString q N c₀ m) :
    q ^ (N - 2) < ‖c₀‖ ^ 2 := by
  rcases h with ⟨hm, heq⟩ | ⟨hm, hlo, -, -⟩
  · rw [heq]
    exact (zpow_lt_zpow_iff_right₀ hq).mpr (by omega)
  · exact lt_of_le_of_lt ((zpow_le_zpow_iff_right₀ hq).mpr (by omega)) hlo

/-- For `1 < q`, a Tadić string whose top satisfies `‖c₀‖ ^ 2 = q ^ n` for an integer `n` must be
unitary. -/
theorem IsTadicString.isUnitaryString_of_norm_sq_eq_zpow {q : ℝ} (hq : 1 < q) {N n : ℤ}
    {c₀ : E} {m : ℕ} (h : IsTadicString q N c₀ m) (hn : ‖c₀‖ ^ 2 = q ^ n) :
    IsUnitaryString q N c₀ m := by
  rcases h with hu | ⟨-, hlo, hhi, hne⟩
  · exact hu
  · exfalso
    rw [hn] at hlo hhi hne
    have h1 : N + m - 3 < n := (zpow_lt_zpow_iff_right₀ hq).mp hlo
    have h2 : n < N + m - 1 := (zpow_lt_zpow_iff_right₀ hq).mp hhi
    exact hne (congrArg (q ^ ·) (by omega))

end Norm

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The geometric string `{q ^ (-i : ℤ) • c | 0 ≤ i < m}` of length `m` with top `c` and ratio
`q`. -/
noncomputable def geometricString (q : ℝ) (c : E) (m : ℕ) : Multiset E :=
  (Multiset.range m).map fun i : ℕ ↦ (q ^ (-(i : ℤ))) • c

/-- Membership in `TauCeti.geometricString`. -/
@[simp]
theorem mem_geometricString {q : ℝ} {c x : E} {m : ℕ} :
    x ∈ geometricString q c m ↔ ∃ i < m, (q ^ (-(i : ℤ))) • c = x := by
  simp [geometricString]

/-- Cardinality of `TauCeti.geometricString`. -/
@[simp]
theorem card_geometricString (q : ℝ) (c : E) (m : ℕ) :
    (geometricString q c m).card = m := by
  simp [geometricString]

/-- Every non-empty geometric string contains its top element. -/
theorem self_mem_geometricString {q : ℝ} {c : E} {m : ℕ} (hm : 0 < m) :
    c ∈ geometricString q c m :=
  mem_geometricString.mpr ⟨0, hm, by simp⟩

/-- If `x` lies in `geometricString q c₀ m` and `x ≠ c₀` with `q ≠ 0`, then `q • x` also lies in
`geometricString q c₀ m`. -/
theorem smul_mem_geometricString_of_ne_top {q : ℝ} (hq : q ≠ 0) {c₀ x : E} {m : ℕ}
    (hx : x ∈ geometricString q c₀ m) (hne : x ≠ c₀) :
    q • x ∈ geometricString q c₀ m := by
  obtain ⟨i, hi, rfl⟩ := mem_geometricString.mp hx
  cases i with
  | zero => exact (hne (by simp)).elim
  | succ i =>
    refine mem_geometricString.mpr ⟨i, Nat.lt_of_succ_lt hi, ?_⟩
    rw [smul_smul, ← zpow_one_add₀ hq]
    congr 2
    omega

/-- For `1 < q`, if `c` lies in a Tadić string `geometricString q c₀ m` for `(q, N)` and
`‖c‖ ^ 2 * q ^ k = q ^ N`, then `(q ^ j) • c` lies in the same string for every `j < k`. -/
theorem IsTadicString.pow_smul_mem_of_norm_sq_mul_pow_eq {q : ℝ} (hq : 1 < q) {N : ℤ}
    {c₀ c : E} {m k : ℕ} (h : IsTadicString q N c₀ m) (hc : c ∈ geometricString q c₀ m)
    (hnorm : ‖c‖ ^ 2 * q ^ k = q ^ N) {j : ℕ} (hj : j < k) :
    (q ^ j) • c ∈ geometricString q c₀ m := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨i, hi, rfl⟩ := mem_geometricString.mp hc
  have hnorm_c : ‖(q ^ (-(i : ℤ))) • c₀‖ ^ 2 = q ^ (-(2 * (i : ℤ))) * ‖c₀‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (zpow_nonneg hq0.le _), mul_pow,
      ← zpow_natCast (q ^ (-(i : ℤ))) 2, ← zpow_mul]
    congr 2; ring
  have hc₀_norm : ‖c₀‖ ^ 2 = q ^ (N - k + 2 * (i : ℤ)) := by
    rw [hnorm_c] at hnorm
    have hpos : (q ^ (-(2 * (i : ℤ))) * q ^ k : ℝ) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ hq0.ne') (pow_ne_zero k hq0.ne')
    apply mul_right_cancel₀ hpos
    calc
      ‖c₀‖ ^ 2 * (q ^ (-(2 * (i : ℤ))) * q ^ k) =
          q ^ (-(2 * (i : ℤ))) * ‖c₀‖ ^ 2 * q ^ k := by ring
      _ = q ^ N := hnorm
      _ = q ^ (N - k + 2 * (i : ℤ)) * (q ^ (-(2 * (i : ℤ))) * q ^ k) := by
        rw [← zpow_natCast q k, ← zpow_add₀ hq0.ne', ← zpow_add₀ hq0.ne']
        congr 1; ring
  obtain ⟨-, heq⟩ := h.isUnitaryString_of_norm_sq_eq_zpow hq hc₀_norm
  have hexp : (N - k + 2 * (i : ℤ)) = N + m - 2 :=
    (zpow_right_injective₀ hq0 hq.ne') (hc₀_norm.symm.trans heq)
  have hji : j ≤ i := by omega
  refine mem_geometricString.mpr ⟨i - j, by omega, ?_⟩
  rw [smul_smul, ← zpow_natCast q j, ← zpow_add₀ hq0.ne']
  congr 2
  omega

end NormedSpace

section ComplexPolynomial

/-- A nonzero polynomial `P : ℂ[X]` has a *Tadić root decomposition* for `(q, N)` if its multiset
of roots is a union of Tadić strings for `(q, N)`. -/
def IsTadicRootDecomposition (q : ℝ) (N : ℤ) (P : ℂ[X]) : Prop :=
  P ≠ 0 ∧ ∃ S : Multiset (ℂ × ℕ),
    (∀ s ∈ S, IsTadicString q N s.fst s.snd) ∧
    P.roots = S.bind fun s ↦ geometricString q s.fst s.snd

/-- Defining equivalence for `TauCeti.IsTadicRootDecomposition`. -/
theorem isTadicRootDecomposition_def (q : ℝ) (N : ℤ) (P : ℂ[X]) :
    IsTadicRootDecomposition q N P ↔
      P ≠ 0 ∧ ∃ S : Multiset (ℂ × ℕ),
        (∀ s ∈ S, IsTadicString q N s.fst s.snd) ∧
        P.roots = S.bind fun s ↦ geometricString q s.fst s.snd :=
  Iff.rfl

/-- If `P : ℂ[X]` has a Tadić root decomposition for `(q, N)` with `1 < q`, and `c` is a root of
`P` such that `q * c` is not a root of `P`, then `q ^ (N - 2) < ‖c‖ ^ 2`. -/
theorem IsTadicRootDecomposition.norm_sq_gt_of_not_isRoot_mul {q : ℝ} (hq : 1 < q) {N : ℤ}
    {P : ℂ[X]} (hP : IsTadicRootDecomposition q N P) {c : ℂ} (hc : P.IsRoot c)
    (hqc : ¬ P.IsRoot ((q : ℂ) * c)) :
    q ^ (N - 2) < ‖c‖ ^ 2 := by
  obtain ⟨hP0, S, hS, hroots⟩ := hP
  have hmem : c ∈ S.bind fun s ↦ geometricString q s.fst s.snd := by
    rw [← hroots, Polynomial.mem_roots hP0]
    exact hc
  obtain ⟨⟨c₀, m⟩, hsS, hcs⟩ := Multiset.mem_bind.mp hmem
  have htop : c = c₀ := by
    by_contra hne
    have hsmul : q • c ∈ geometricString q c₀ m :=
      smul_mem_geometricString_of_ne_top (zero_lt_one.trans hq).ne' hcs hne
    have hqmem : (q : ℂ) * c ∈ P.roots := by
      rw [hroots]
      exact Multiset.mem_bind.mpr ⟨(c₀, m), hsS, by simpa [Complex.real_smul] using hsmul⟩
    exact hqc ((Polynomial.mem_roots hP0).mp hqmem)
  exact htop ▸ (hS (c₀, m) hsS).norm_sq_gt hq

/-- If `P : ℂ[X]` has a Tadić root decomposition for `(q, N)` with `1 < q`, `P.IsRoot c`, and
`‖c‖ ^ 2 * q ^ k = q ^ N`, then `c * q ^ j` is a root of `P` for every `j < k`. -/
theorem IsTadicRootDecomposition.isRoot_mul_pow_of_norm_sq_mul_pow_eq {q : ℝ} (hq : 1 < q)
    {N : ℤ} {P : ℂ[X]} (hP : IsTadicRootDecomposition q N P) {c : ℂ} (hc : P.IsRoot c)
    {k : ℕ} (hnorm : ‖c‖ ^ 2 * q ^ k = q ^ N) {j : ℕ} (hj : j < k) :
    P.IsRoot (c * (q : ℂ) ^ j) := by
  obtain ⟨hP0, S, hS, hroots⟩ := hP
  have hmem : c ∈ S.bind fun s ↦ geometricString q s.fst s.snd := by
    rw [← hroots, Polynomial.mem_roots hP0]
    exact hc
  obtain ⟨⟨c₀, m⟩, hsS, hcs⟩ := Multiset.mem_bind.mp hmem
  have hjmem : (q ^ j) • c ∈ geometricString q c₀ m :=
    (hS (c₀, m) hsS).pow_smul_mem_of_norm_sq_mul_pow_eq hq hcs hnorm hj
  have hroot : c * (q : ℂ) ^ j ∈ P.roots := by
    rw [hroots]
    refine Multiset.mem_bind.mpr ⟨(c₀, m), hsS, ?_⟩
    rwa [mul_comm, ← Complex.ofReal_pow, ← Complex.real_smul]
  exact (Polynomial.mem_roots hP0).mp hroot

end ComplexPolynomial

end TauCeti

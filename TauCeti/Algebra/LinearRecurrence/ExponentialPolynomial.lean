/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.Eigenspace.Aeval

/-!
# Uniqueness of exponential polynomial sequences

Over a characteristic-zero domain, the sequences `n ↦ p.eval n * θ ^ n`, with distinct
nonzero bases `θ`, admit no nontrivial finite relation. Consequently a sequence has at most
one expression as a sum of polynomial multiples of powers of a fixed finite set of nonzero
bases. No degree bound on the coefficient polynomials is needed for uniqueness, and it is enough
that the two expressions agree at all large `n`
(`TauCeti.eventually_sum_eval_mul_pow_eq_iff`).

The connection with linear recurrences is the shift operator: the summand with base `θ`
belongs to its generalized eigenspace for `θ`, of any exponent exceeding the degree of its
coefficient polynomial: translation of a polynomial preserves its leading coefficient, so
taking a difference lowers its degree. Mathlib's `Module.End.independent_maxGenEigenspace`
then separates the summands; the finite-sum criterion used here is
`iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero`.

Over a field of characteristic zero, uniqueness also holds for exponential polynomials with
values in a vector space modulo a subspace: if all values of `k ↦ ∑_θ ∑_{i < L} (kⁱ θᵏ) • v θ i`,
with distinct nonzero bases `θ`, lie in a subspace `W`, then so do all the coefficients `v θ i`
(`TauCeti.mem_of_forall_sum_sum_pow_mul_pow_smul_mem`), by applying linear forms vanishing on
`W`.

See R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Theorem 4.1.1
and its proof, pp. 535–536, for the closed-form interpretation and uniqueness. The statement of
uniqueness for large `n` is adapted from `eq_of_eventually_expPolySum_eq` in
AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache 2.0), commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
`EnumerativeCombinatorics/RationalSeries/ExpPolySum.lean`.
-/

public section

open Filter Polynomial

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- A polynomial multiple of `θ ^ n` lies in the generalized eigenspace of the forward shift
for `θ` of any exponent exceeding the degree of the polynomial: `(shift - θ) ^ k` annihilates
`n ↦ p.eval n * θ ^ n` once `p.degree < k`. This holds in arbitrary characteristic, and even
when `θ = 0`. -/
theorem eval_mul_pow_mem_genEigenspace {p : R[X]} (θ : R) {k : ℕ} (hk : p.degree < k) :
    (fun n : ℕ ↦ p.eval (n : R) * θ ^ n) ∈
      Module.End.genEigenspace (LinearMap.funLeft R R Nat.succ) θ k := by
  induction k generalizing p with
  | zero =>
    rw [Nat.cast_zero, Nat.WithBot.lt_zero_iff, degree_eq_bot] at hk
    simpa only [hk, eval_zero, zero_mul, Pi.zero_def] using
      (Module.End.genEigenspace (LinearMap.funLeft R R Nat.succ) θ (0 : ℕ)).zero_mem
  | succ k ih =>
    by_cases hp : p = 0
    · simpa only [hp, eval_zero, zero_mul, Pi.zero_def] using
        (Module.End.genEigenspace (LinearMap.funLeft R R Nat.succ) θ (k + 1 : ℕ)).zero_mem
    let q := θ • (taylor 1 p - p)
    have hq : q.degree < k := by
      refine ((degree_smul_le _ _).trans_lt <|
        degree_sub_lt_right (degree_taylor p 1) hp (leadingCoeff_taylor 1 p)).trans_le ?_
      have hpk : p.natDegree < k + 1 := (natDegree_lt_iff_degree_lt hp).mpr (by exact_mod_cast hk)
      rw [degree_eq_natDegree hp]
      exact_mod_cast Nat.lt_succ_iff.mp hpk
    have hdiff :
        (LinearMap.funLeft R R Nat.succ - θ • 1)
            (fun n : ℕ ↦ p.eval (n : R) * θ ^ n) =
          (fun n : ℕ ↦ q.eval (n : R) * θ ^ n) := by
      ext n
      simp only [LinearMap.sub_apply, LinearMap.funLeft_apply, LinearMap.smul_apply,
        one_apply_eq_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ,
        q, smul_eq_C_mul, eval_mul, eval_sub, taylor_apply, eval_comp, eval_add, eval_X,
        eval_C, pow_succ]
      ring
    have hk' := LinearMap.mem_ker.mp (Module.End.mem_genEigenspace_nat.mp (ih hq))
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, pow_succ, mul_apply_eq_comp,
      hdiff, hk']

/-- If `(X - θ) ^ k` divides `q` and `p` has degree less than `k`, then `q`, evaluated at the
forward shift, annihilates `n ↦ p.eval n * θ ^ n`. -/
theorem aeval_funLeft_succ_eval_mul_pow_eq_zero {p q : R[X]} {θ : R} {k : ℕ} (hp : p.degree < k)
    (hq : (X - C θ) ^ k ∣ q) :
    aeval (LinearMap.funLeft R R Nat.succ) q (fun n : ℕ ↦ p.eval (n : R) * θ ^ n) = 0 := by
  refine Module.End.aeval_apply_eq_zero_of_dvd hq ?_
  rw [← LinearMap.mem_ker, ← Module.End.genEigenspace_nat_eq_ker_aeval]
  exact eval_mul_pow_mem_genEigenspace θ hp

/-- If `(X - a i) ^ m i` divides `q` and `P i` has degree less than `m i` for every `i ∈ s`, then
`q`, evaluated at the forward shift, annihilates the exponential polynomial
`n ↦ ∑ i ∈ s, (P i).eval n * a i ^ n`. The bases `a i` may be zero, and they may coincide. -/
theorem _root_.TauCeti.aeval_funLeft_succ_sum_eval_mul_pow_eq_zero {ι : Type*} {q : R[X]}
    {s : Finset ι} {a : ι → R} {P : ι → R[X]} {m : ι → ℕ} (hP : ∀ i ∈ s, (P i).degree < m i)
    (hq : ∀ i ∈ s, (X - C (a i)) ^ m i ∣ q) :
    aeval (LinearMap.funLeft R R Nat.succ) q
      (fun n : ℕ ↦ ∑ i ∈ s, (P i).eval (n : R) * a i ^ n) = 0 := by
  rw [← Finset.sum_fn, map_sum]
  exact Finset.sum_eq_zero fun i hi ↦
    aeval_funLeft_succ_eval_mul_pow_eq_zero (hP i hi) (hq i hi)

/-- A polynomial multiple of `θ ^ n` lies in the maximal generalized eigenspace of the
forward shift for `θ`. This holds in arbitrary characteristic, and even when `θ = 0`. -/
theorem eval_mul_pow_mem_maxGenEigenspace (p : R[X]) (θ : R) :
    (fun n : ℕ ↦ p.eval (n : R) * θ ^ n) ∈
      Module.End.maxGenEigenspace (LinearMap.funLeft R R Nat.succ) θ :=
  (Module.End.genEigenspace _ θ).monotone le_top <|
    eval_mul_pow_mem_genEigenspace θ <|
      degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self p.natDegree)

end Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Distinct nonzero exponential bases are independent even with polynomial coefficients.
In particular, a vanishing exponential polynomial has every coefficient polynomial zero. -/
theorem eq_zero_of_sum_eval_mul_pow_eq_zero {s : Finset R} {p : R → R[X]}
    (hs : ∀ θ ∈ s, θ ≠ 0)
    (h : ∀ n : ℕ, ∑ θ ∈ s, (p θ).eval (n : R) * θ ^ n = 0) :
    ∀ θ ∈ s, p θ = 0 := by
  classical
  have hz : ∀ θ ∈ s, (fun n : ℕ ↦ (p θ).eval (n : R) * θ ^ n) = 0 := by
    apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (Module.End.independent_maxGenEigenspace (LinearMap.funLeft R R Nat.succ)) s
    · exact fun θ _ ↦ (p θ).eval_mul_pow_mem_maxGenEigenspace θ
    · ext n
      simpa using h n
  intro θ hθ
  apply (p θ).eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := R))).mono ?_
  rintro x ⟨n, rfl⟩
  have hn := congrFun (hz θ hθ) n
  exact (mul_eq_zero.mp hn).resolve_right (pow_ne_zero n (hs θ hθ))

/-- A finite exponential polynomial over nonzero bases vanishes exactly when all of its
coefficient polynomials vanish. The empty sum is included. -/
theorem sum_eval_mul_pow_eq_zero_iff {s : Finset R} {p : R → R[X]}
    (hs : ∀ θ ∈ s, θ ≠ 0) :
    (∀ n : ℕ, ∑ θ ∈ s, (p θ).eval (n : R) * θ ^ n = 0) ↔
      ∀ θ ∈ s, p θ = 0 := by
  refine ⟨eq_zero_of_sum_eval_mul_pow_eq_zero hs, ?_⟩
  intro hp n
  exact Finset.sum_eq_zero fun θ hθ ↦ by simp [hp θ hθ]

/-- Uniqueness of polynomial coefficients in an exponential polynomial expansion that is only
required for all large `n`, without any bound on their degrees. -/
theorem eventually_sum_eval_mul_pow_eq_iff {s : Finset R} {p q : R → R[X]}
    (hs : ∀ θ ∈ s, θ ≠ 0) :
    (∀ᶠ n : ℕ in atTop, ∑ θ ∈ s, (p θ).eval (n : R) * θ ^ n =
      ∑ θ ∈ s, (q θ).eval (n : R) * θ ^ n) ↔ ∀ θ ∈ s, p θ = q θ := by
  refine ⟨fun h θ hθ ↦ ?_, fun h ↦ .of_forall fun n ↦
    Finset.sum_congr rfl fun θ hθ ↦ by rw [h θ hθ]⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  -- The difference of the two expansions, read from index `N` on, vanishes at every `n`.
  have hz (n : ℕ) :
      ∑ θ ∈ s, (C (θ ^ N) * taylor (N : R) (p θ - q θ)).eval (n : R) * θ ^ n = 0 := by
    rw [← sub_eq_zero.2 (hN (n + N) (Nat.le_add_left N n)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [eval_mul, eval_C, taylor_eval, eval_sub, pow_add, Nat.cast_add]
    ring
  have h₀ := eq_zero_of_sum_eval_mul_pow_eq_zero hs hz θ hθ
  rwa [mul_eq_zero, C_eq_zero, or_iff_right (pow_ne_zero N (hs θ hθ)), taylor_eq_zero,
    sub_eq_zero] at h₀

/-- Uniqueness of polynomial coefficients in an exponential polynomial expansion, without
any bound on their degrees. This applies in particular to repeated-root recurrence formulas. -/
theorem sum_eval_mul_pow_eq_iff {s : Finset R} {p q : R → R[X]}
    (hs : ∀ θ ∈ s, θ ≠ 0) :
    (∀ n : ℕ, ∑ θ ∈ s, (p θ).eval (n : R) * θ ^ n =
      ∑ θ ∈ s, (q θ).eval (n : R) * θ ^ n) ↔ ∀ θ ∈ s, p θ = q θ :=
  ⟨fun h ↦ (eventually_sum_eval_mul_pow_eq_iff hs).1 (.of_forall h), fun h _ ↦
    Finset.sum_congr rfl fun θ hθ ↦ by rw [h θ hθ]⟩

/-- **Vector-valued exponential polynomials.** Over a field of characteristic zero, let `W` be a
subspace of a vector space `V`. If for every `k : ℕ` the vector
`∑ θ ∈ s, ∑ i < L, (k ^ i θ ^ k) • v θ i`, with distinct nonzero bases `θ`, lies in `W`, then so
does every coefficient `v θ i`. For `W = 0` this is the uniqueness of the coefficients of a
vector-valued exponential polynomial; the scalar case is
`TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero`. -/
theorem mem_of_forall_sum_sum_pow_mul_pow_smul_mem {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] {W : Submodule K V} {s : Finset K} (hs : ∀ θ ∈ s, θ ≠ 0)
    {L : ℕ} {v : K → ℕ → V}
    (h : ∀ k : ℕ, ∑ θ ∈ s, ∑ i ∈ Finset.range L, ((k : K) ^ i * θ ^ k) • v θ i ∈ W) {θ : K}
    (hθ : θ ∈ s) {i : ℕ} (hi : i < L) : v θ i ∈ W := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  -- the image of the exponential polynomial under `φ` is a scalar exponential polynomial
  let p : K → K[X] := fun θ ↦ ∑ i ∈ Finset.range L, C (φ (W.mkQ (v θ i))) * X ^ i
  have hp := eq_zero_of_sum_eval_mul_pow_eq_zero hs (p := p) fun k ↦ by
    have hk : φ (W.mkQ (∑ θ ∈ s, ∑ i ∈ Finset.range L, ((k : K) ^ i * θ ^ k) • v θ i)) = 0 := by
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr (h k), map_zero]
    simp only [map_sum, map_smul, smul_eq_mul] at hk
    rw [← hk]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
    exact Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hi] using
    congrArg (fun q : K[X] ↦ q.coeff i) (hp θ hθ)

-- The bases in a repeated-root formula may coincide only after their polynomial coefficients
-- have been combined: with the singleton base `1`, the coefficients are still unique.
example (p q : ℚ[X]) (h : ∀ n : ℕ, p.eval (n : ℚ) = q.eval (n : ℚ)) : p = q := by
  have heq := (sum_eval_mul_pow_eq_iff (s := {1}) (p := fun _ ↦ p) (q := fun _ ↦ q)
    (by simp)).mp (by simpa using h)
  exact heq 1 (by simp)

-- The nonzero-base hypothesis cannot be dropped.
example : (fun n : ℕ ↦ (X : ℚ[X]).eval (n : ℚ) * (0 : ℚ) ^ n) = 0 := by
  ext n
  cases n <;> simp

-- Characteristic zero cannot be dropped: `X² - X` vanishes on every natural input in F₂.
example : ∀ n : ℕ, (X ^ 2 - X : (ZMod 2)[X]).eval (n : ZMod 2) = 0 := by
  intro n
  simp only [eval_sub, eval_pow, eval_X]
  generalize (n : ZMod 2) = x
  fin_cases x <;> decide

end TauCeti

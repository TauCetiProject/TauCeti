/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.LinearAlgebra.Pi.Iterate
import TauCeti.LinearAlgebra.LinearIndependent.Recursion

/-!
# Polynomials in the shift of sequences

The shift of sequences `f : ℕ → M` in an `R`-module `M` is `LinearMap.funLeft R M Nat.succ`, which
sends `f` to `n ↦ f (n + 1)`. This file evaluates polynomials at the shift, and shows that a
polynomial whose constant coefficient kills no nonzero element of `M` kills no nonzero sequence that
vanishes for all large `n`. Over a field, a sequence killed by a nonzero polynomial `p` is
determined by its first terms, with the coefficients of the remainders of `X ^ n` modulo `p` as
weights.

If no shorter scalar recurrence holds, the first shifts up to the proposed order
are linearly independent. In particular a shortest recurrence has unique coefficients.

## Main results

* `TauCeti.funLeft_succ_pow_apply`: `(E ^ i f) n = f (n + i)` for the shift `E`.
* `Polynomial.aeval_funLeft_succ_apply`: `(p(E) f) n = ∑ pᵢ • f (n + i)` for the shift `E`.
* `Polynomial.aeval_funLeft_succ_apply_of_natDegree_le`: the same sum over `i ≤ d` for any bound
  `d` on the natural degree of `p`.
* `Polynomial.aeval_funLeft_succ_apply_pow`: `(p(E) (z ^ ·)) n = p(z) z ^ n`, for `z` in any
  algebra over the coefficients.
* `TauCeti.eq_sum_coeff_X_pow_mod_smul_of_aeval_funLeft_succ_eq_zero`: if `p ≠ 0` has natural
  degree at most `d` and `p(E) f = 0`, then `f n = ∑ i < d, (X ^ n % p)ᵢ • f i`.
* `TauCeti.eq_zero_of_aeval_funLeft_succ_eq_zero`: if `p(E) f = 0`, the constant coefficient `p₀`
  satisfies `p₀ • x = 0 → x = 0` for `x : M`, and `f n = 0` for all large `n`, then `f = 0`.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The `i`-th power of the shift of sequences sends `f` to `n ↦ f (n + i)`. -/
@[simp]
theorem funLeft_succ_pow_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (i : ℕ) (f : ℕ → M) (n : ℕ) : (LinearMap.funLeft R M Nat.succ ^ i) f n = f (n + i) := by
  rw [LinearMap.funLeft_pow, LinearMap.funLeft_apply, Nat.succ_iterate]

end TauCeti

/-- A polynomial `p` in the shift of sequences sends `f` to `n ↦ ∑ pᵢ • f (n + i)`. -/
theorem Polynomial.aeval_funLeft_succ_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (p : R[X]) (f : ℕ → M) (n : ℕ) : aeval (LinearMap.funLeft R M Nat.succ) p f n =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i • f (n + i) := by
  simp only [aeval_funLeft_apply, Nat.succ_iterate]

/-- A polynomial `p` of natural degree at most `d` in the shift of sequences sends `f` to
`n ↦ ∑ i ≤ d, pᵢ • f (n + i)`. -/
theorem Polynomial.aeval_funLeft_succ_apply_of_natDegree_le {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {p : R[X]} {d : ℕ} (hd : p.natDegree ≤ d) (f : ℕ → M)
    (n : ℕ) : aeval (LinearMap.funLeft R M Nat.succ) p f n =
      ∑ i ∈ range (d + 1), p.coeff i • f (n + i) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp [TauCeti.funLeft_succ_pow_apply]

/-- A polynomial `p` in the shift of sequences multiplies the geometric sequence `n ↦ z ^ n` in an
algebra over the coefficients by `p(z)`. In particular, `n ↦ z ^ n` is killed by `p` when `z` is a
root of `p`. -/
theorem Polynomial.aeval_funLeft_succ_apply_pow {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (p : R[X]) (z : A) (n : ℕ) :
    aeval (LinearMap.funLeft R A Nat.succ) p (fun n ↦ z ^ n) n = aeval z p * z ^ n := by
  rw [aeval_funLeft_succ_apply, aeval_eq_sum_range, sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, ← pow_add, add_comm]

namespace TauCeti

/-- The factor `X - a` acts on sequences through the shift by `f ↦ (n ↦ f (n + 1) - a • f n)`. -/
theorem aeval_funLeft_succ_X_sub_C_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (f : ℕ → M) (n : ℕ) :
    aeval (LinearMap.funLeft R M Nat.succ) (X - C a) f n = f (n + 1) - a • f n := by
  simp [LinearMap.funLeft_apply, Module.algebraMap_end_apply]

/-- Let `p` be a polynomial over `R` whose constant coefficient `p₀` kills no nonzero element of the
`R`-module `M`: `p₀ • x = 0` implies `x = 0`. If `p`, evaluated at the shift of sequences in `M`,
kills a sequence that is zero for all large `n`, then the sequence is zero. The condition is needed:
if `p₀ • x = 0`, then `p` kills the sequence `x, 0, 0, …`. -/
theorem eq_zero_of_aeval_funLeft_succ_eq_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {p : R[X]} (hp : ∀ x : M, p.coeff 0 • x = 0 → x = 0) {f : ℕ → M} {n₀ : ℕ}
    (hf : ∀ n, n₀ ≤ n → f n = 0) (h : aeval (LinearMap.funLeft R M Nat.succ) p f = 0) : f = 0 := by
  have hall : ∀ n, 0 ≤ n → f n = 0 := by
    refine Nat.decreasingInduction (motive := fun k _ => ∀ n, k ≤ n → f n = 0)
      (fun k _ ih n hn => ?_) hf (Nat.zero_le n₀)
    obtain rfl | hn := hn.eq_or_lt
    · have hk := congrFun h k
      rw [aeval_funLeft_succ_apply, sum_range_succ', sum_eq_zero fun i _ => ?_] at hk
      · exact hp _ (by simpa using hk)
      · rw [ih _ (by omega), smul_zero]
    · exact ih n hn
  exact funext fun n => hall n n.zero_le

/-- Let `p ≠ 0` be a polynomial over a field `K` of natural degree at most `d`. If `p`, evaluated at
the shift of sequences in a `K`-vector space `M`, kills `f`, then every term `f n` is the
combination of the first `d` terms `f i` weighted by the coefficients of the remainder of `X ^ n`
modulo `p`. -/
theorem eq_sum_coeff_X_pow_mod_smul_of_aeval_funLeft_succ_eq_zero {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {p : K[X]} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d)
    {f : ℕ → M} (h : aeval (LinearMap.funLeft K M Nat.succ) p f = 0) (n : ℕ) :
    f n = ∑ i ∈ range d, (X ^ n % p).coeff i • f i := by
  set S := LinearMap.funLeft K M Nat.succ
  have hdeg : (X ^ n % p).degree < (d : WithBot ℕ) :=
    (degree_mod_lt _ hp).trans_le (degree_le_of_natDegree_le hd)
  -- `X ^ n` and its remainder act alike on `f`, since `p` kills `f`.
  have hmod : aeval S (X ^ n % p) f = aeval S (X ^ n : K[X]) f := by
    conv_rhs => rw [← EuclideanDomain.div_add_mod (X ^ n : K[X]) p, mul_comm]
    rw [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, h, map_zero, zero_add]
  rw [show f n = aeval S (X ^ n % p) f 0 by
      rw [hmod, aeval_X_pow, funLeft_succ_pow_apply, zero_add],
    aeval_funLeft_succ_apply_of_natDegree_le (natDegree_le_of_degree_le hdeg.le),
    sum_range_succ, coeff_eq_zero_of_degree_lt hdeg, zero_smul, add_zero]
  simp only [zero_add]

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {u : ℕ → V} {r : ℕ}

/-- If no scalar recurrence of order below `r` holds for a sequence, its first
`r` translates are linearly independent. This holds for arbitrary vector-valued
sequences, not only Markov parameters. -/
theorem linearIndependent_shifts_of_le_recurrence_order
    (h : ∀ (d : ℕ) (a : Fin d → K), (∀ k, u (k + d) = ∑ j, a j • u (k + j)) → r ≤ d) :
    LinearIndependent K (fun i : Fin r ↦ fun k : ℕ ↦ u (k + i)) := by
  apply linearIndependent_of_notMem_span_Iio
  intro i hm
  have hi : Set.Iio i = Set.range (Fin.castLE i.isLt.le) := by
    rw [Fin.range_castLE]
    exact Set.ext fun _ ↦ Fin.lt_def
  rw [hi, ← Set.range_comp] at hm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
  apply i.isLt.not_ge
  apply h i.val a
  intro k
  simpa only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, Fin.val_castLE] using
    (congrFun ha k).symm

/-- The coefficients at a least recurrence order are unique. -/
theorem eq_of_le_recurrence_order
    (h : ∀ (d : ℕ) (a : Fin d → K), (∀ k, u (k + d) = ∑ j, a j • u (k + j)) → r ≤ d)
    {a b : Fin r → K} (ha : ∀ k, u (k + r) = ∑ j, a j • u (k + j))
    (hb : ∀ k, u (k + r) = ∑ j, b j • u (k + j)) : a = b := by
  have hi := linearIndependent_shifts_of_le_recurrence_order (K := K) (u := u) (r := r) h
  refine funext (Fintype.linearIndependent_iffₛ.mp hi a b ?_)
  funext k
  simpa only [Finset.sum_apply, Pi.smul_apply] using (ha k).symm.trans (hb k)

end TauCeti

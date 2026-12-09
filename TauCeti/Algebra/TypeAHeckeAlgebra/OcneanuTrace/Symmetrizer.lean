/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.OcneanuTrace.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Star
public import TauCeti.Algebra.TypeAHeckeAlgebra.WenzlParam.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Markov traces of the q-symmetrizers and the necessity of Wenzl's positivity condition

Let `χ` be a character of the infinite type-A Hecke algebra `H∞(q)` sending every generator `T i`
to the same scalar `a`, a root of the quadratic relation `a ^ 2 = (q - q⁻¹) * a + 1`: the index
character (`a = q`) or the sign character (`a = -q⁻¹`). Put `Z₀ = 1` and
`Zₙ₊₁ = Zₙ * ∑ m ≤ n, a ^ (n - m) • T (n - 1) ⋯ T m`, a sum over the minimal coset representatives
of the first `n` strands in the first `n + 1`
(`TauCeti.InfiniteTypeAHeckeAlgebra.cosetRep`). This is the coset factorization of the
`a`-symmetrizer `∑ w ∈ Sₙ, a ^ ℓ(w) • T_w`, but only two of its properties are used here. First,
by the quadratic and braid relations, `Zₙ` absorbs the stage of the first `n` strands on the
right, `Zₙ * y = χ y • Zₙ`. Second, the Markov rule then evaluates a Markov trace with parameter
`z` on it as

`τ (Zₙ) = ∏ k < n, (1 + a * z * [k]_(a ^ 2))`, where `[k]_x = ∑ j < k, x ^ j`.

For a real nonzero parameter `q` over `ℂ` with the real-parameter involution, absorption and the
trace property give `τ (star Zₙ * Zₙ) = χ (Zₙ) * τ (Zₙ)` with `χ (Zₙ) > 0`. So a positive Markov
trace makes all these products nonnegative, for `a = q` and for `a = -q⁻¹`. Writing `s = q * z`
and `Q = q ^ 2`, the factors are `1 + s * [k]_Q` and, after multiplication by `Q ^ k > 0`,
`Q ^ k - s * [k]_Q`. If no factor vanishes, every factor is positive, and letting `k → ∞` confines
`s` to the closed interval between `0` and `Q - 1`. If a factor vanishes, then `s = -1 / [k]_Q`
or `s = Q ^ k / [k]_Q`, and the projection parameter `η = (1 + s) / (1 + Q)` is Wenzl's discrete
value `a_(-k)(Q)` or `a_k(Q)` (`TauCeti.wenzlParam`). This is the necessity half of Wenzl's
classification of the positive Markov traces at real parameters: the projection parameter of a
positive Ocneanu trace lies in `TauCeti.positiveMarkovSet Q`. The argument also covers `Q = 1`,
where the interval is the single point `1 / 2`.

The elements `Zₙ` and their trace values serve only this proof and are private.

## Main results

* `TauCeti.InfiniteTypeAHeckeAlgebra.exists_mem_positiveMarkovSet_of_ocneanuTrace_nonneg`: if the
  Ocneanu trace with parameter `z` is positive for the real-parameter involution at a real
  nonzero `q`, then its projection parameter `η = (z + q⁻¹) / (q + q⁻¹)` is a real number in
  `TauCeti.positiveMarkovSet (q ^ 2)`.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383, §3
  (Theorem 3.6(a)), for the classification of the positive Markov traces.
-/

public section

open Finset

namespace TauCeti

namespace InfiniteTypeAHeckeAlgebra

variable {R : Type*} [CommRing R] {q : Rˣ}

/-! ### Symmetrizers along the minimal coset representatives -/

section Symmetrizer

variable (q) in
/-- The weighted sum `∑ m ≤ n, a ^ (n - m) • T (n - 1) ⋯ T m` of the minimal coset
representatives, built by `E₀ = 1` and `Eₙ₊₁ = 1 + a • (T n * Eₙ)`. -/
private def descSum (a : R) : ℕ → InfiniteTypeAHeckeAlgebra R q
  | 0 => 1
  | n + 1 => 1 + a • (T q n * descSum a n)

variable (q) in
/-- The `a`-symmetrizer of the first `n` strands, `Zₙ₊₁ = Zₙ * Eₙ`. -/
private def symmetrizer (a : R) : ℕ → InfiniteTypeAHeckeAlgebra R q
  | 0 => 1
  | n + 1 => symmetrizer a n * descSum q a n

private theorem descSum_mem_stage (a : R) (n : ℕ) : descSum q a n ∈ stage R q (n + 1) := by
  induction n with
  | zero => exact one_mem _
  | succ n ih =>
    exact add_mem (one_mem _)
      (Subalgebra.smul_mem _ (mul_mem (T_mem_stage (by omega)) (stage_mono (by omega) ih)) a)

private theorem symmetrizer_mem_stage (a : R) (n : ℕ) : symmetrizer q a n ∈ stage R q n := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (stage_mono n.le_succ ih) (descSum_mem_stage a n)

variable (χ : InfiniteTypeAHeckeAlgebra R q →ₐ[R] R) {a : R}

/-- The subalgebra of the elements `y` that `x` absorbs on the right through `χ`,
`x * y = χ y • x`. -/
private def rightEigen (x : InfiniteTypeAHeckeAlgebra R q) :
    Subalgebra R (InfiniteTypeAHeckeAlgebra R q) where
  carrier := {y | x * y = χ y • x}
  mul_mem' {y y'} hy hy' := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    rw [← mul_assoc, hy, smul_mul_assoc, hy', smul_smul]
  add_mem' {y y'} hy hy' := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    rw [mul_add, hy, hy', add_smul]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

private theorem mem_rightEigen {x y : InfiniteTypeAHeckeAlgebra R q} :
    y ∈ rightEigen χ x ↔ x * y = χ y • x :=
  Iff.rfl

variable {χ}

/-- An element absorbing the generators of the stage `n` on the right absorbs the whole stage. -/
private theorem mul_eq_smul_of_mem_stage (hχ : ∀ i, χ (T q i) = a)
    {x : InfiniteTypeAHeckeAlgebra R q} {n : ℕ} (hx : ∀ i, i + 1 < n → x * T q i = a • x)
    {y : InfiniteTypeAHeckeAlgebra R q} (hy : y ∈ stage R q n) : x * y = χ y • x :=
  (mem_rightEigen χ).1 <| stage_le_iff.2
    (fun i hi ↦ (mem_rightEigen χ).2 (by rw [hχ]; exact hx i hi)) hy

/-- If `x` absorbs the generators of the stage `n` on the right, then `x * Eₙ` absorbs every
`T i`, `i < n`. -/
private theorem mul_descSum_mul_T (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) :
    ∀ (n : ℕ) (x : InfiniteTypeAHeckeAlgebra R q), (∀ i, i + 1 < n → x * T q i = a • x) →
      ∀ i < n, x * descSum q a n * T q i = a • (x * descSum q a n)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, x, hx, i, hi => by
    have hE : x * descSum q a (n + 1) = x + a • (x * T q n * descSum q a n) := by
      rw [descSum, mul_add, mul_one, mul_smul_comm, mul_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · -- `T i` is absorbed by `x`, and commutes with `T n` into the absorption by `x * T n`.
      have hxn : ∀ j, j + 1 < n → x * T q n * T q j = a • (x * T q n) := fun j hj ↦ by
        rw [mul_assoc, ← (commute_T (q := q) (i := j) (j := n) (Or.inl (by omega))).eq,
          ← mul_assoc, hx j (by omega), smul_mul_assoc]
      rw [hE, add_mul, smul_mul_assoc, hx i (by omega),
        mul_descSum_mul_T ha n (x * T q n) hxn i hi, smul_add]
    · -- `T n` itself: the quadratic relation and, below it, the braid relation.
      have hsq : x * T q i * T q i = ((q : R) - ↑q⁻¹) • (x * T q i) + x := by
        rw [mul_assoc, T_mul_self, mul_add, mul_smul_comm, mul_one]
      rw [hE, add_mul, smul_mul_assoc]
      rcases i with _ | k
      · simp only [descSum, mul_one, hsq, smul_add, smul_smul]
        rw [ha]
        module
      · have hc : descSum q a k * T q (k + 1) = T q (k + 1) * descSum q a k :=
          (commute_T_of_mem_stage le_rfl (descSum_mem_stage a k)).eq.symm
        have hb : x * T q (k + 1) * (T q k * descSum q a k) * T q (k + 1) =
            a • (x * T q (k + 1) * (T q k * descSum q a k)) := by
          have hbr : T q (k + 1) * (T q k * (T q (k + 1) * descSum q a k)) =
              T q k * (T q (k + 1) * (T q k * descSum q a k)) := by
            simp only [← mul_assoc, T_braid]
          calc x * T q (k + 1) * (T q k * descSum q a k) * T q (k + 1)
              = x * T q k * (T q (k + 1) * T q k * descSum q a k) := by
                simp only [mul_assoc, hc, hbr]
            _ = a • (x * T q (k + 1) * (T q k * descSum q a k)) := by
                rw [hx k (by omega), smul_mul_assoc]
                simp only [mul_assoc]
        simp only [descSum, mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, hsq, hb,
          smul_add, smul_smul]
        linear_combination (norm := module) ha.symm • (x * T q (k + 1))

/-- The symmetrizer absorbs the generators of its stage on the right. -/
private theorem symmetrizer_mul_T (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) :
    ∀ n i, i + 1 < n → symmetrizer q a n * T q i = a • symmetrizer q a n
  | 0, _, hi => absurd hi (by omega)
  | n + 1, i, hi => mul_descSum_mul_T ha n _ (symmetrizer_mul_T ha n) i (by omega)

private theorem map_descSum (hχ : ∀ i, χ (T q i) = a) (n : ℕ) :
    χ (descSum q a n) = ∑ j ∈ range (n + 1), (a ^ 2) ^ j := by
  induction n with
  | zero => simp [descSum]
  | succ n ih =>
    rw [descSum, map_add, map_one, map_smul, map_mul, hχ, ih, geom_sum_succ (n := n + 1),
      smul_eq_mul]
    ring

private theorem map_symmetrizer (hχ : ∀ i, χ (T q i) = a) (n : ℕ) :
    χ (symmetrizer q a n) = ∏ k ∈ range n, ∑ j ∈ range (k + 1), (a ^ 2) ^ j := by
  induction n with
  | zero => simp [symmetrizer]
  | succ n ih => rw [symmetrizer, map_mul, ih, map_descSum hχ, prod_range_succ]

/-- **The Markov trace of the symmetrizer**:
`τ (Zₙ) = ∏ k < n, (1 + a * z * [k]_(a ^ 2))`. -/
private theorem IsMarkovTrace.map_symmetrizer {z : R}
    {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R} (hτ : IsMarkovTrace z τ)
    (hχ : ∀ i, χ (T q i) = a) (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) (n : ℕ) :
    τ (symmetrizer q a n) = ∏ k ∈ range n, (1 + a * z * ∑ j ∈ range k, (a ^ 2) ^ j) := by
  induction n with
  | zero => simp [symmetrizer, hτ.map_one]
  | succ n ih =>
    rw [prod_range_succ, ← ih, mul_comm _ (1 + _), symmetrizer]
    rcases n with _ | k
    · simp [symmetrizer, descSum]
    · have hZ := symmetrizer_mem_stage (q := q) a (k + 1)
      have hE := descSum_mem_stage (q := q) a k
      have hT : τ (symmetrizer q a (k + 1) * T q k * descSum q a k) =
          z * χ (descSum q a k) * τ (symmetrizer q a (k + 1)) := by
        rw [hτ.map_mul_T_mul hZ hE, hτ.map_mul_comm,
          mul_eq_smul_of_mem_stage hχ (symmetrizer_mul_T ha (k + 1)) hE, map_smul, smul_eq_mul,
          mul_assoc]
      rw [descSum, mul_add, mul_one, mul_smul_comm, map_add, map_smul, ← mul_assoc, hT,
        map_descSum hχ, smul_eq_mul]
      ring

/-- Over a star ring with `χ` compatible with the involution, the trace of `star Zₙ * Zₙ` is
`star (χ Zₙ) * τ Zₙ`. -/
private theorem map_star_symmetrizer_mul_self [StarRing R] [Fact (IsSelfAdjoint (q : R))]
    {z : R} {τ : InfiniteTypeAHeckeAlgebra R q →ₗ[R] R} (hτ : IsMarkovTrace z τ)
    (hχ : ∀ i, χ (T q i) = a) (hχs : ∀ x, χ (star x) = star (χ x))
    (ha : a * a = ((q : R) - ↑q⁻¹) * a + 1) (n : ℕ) :
    τ (star (symmetrizer q a n) * symmetrizer q a n) =
      star (χ (symmetrizer q a n)) * τ (symmetrizer q a n) := by
  rw [hτ.map_mul_comm, mul_eq_smul_of_mem_stage hχ (symmetrizer_mul_T ha n)
    (star_mem_stage_iff.2 (symmetrizer_mem_stage a n)), map_smul, hχs, smul_eq_mul]

end Symmetrizer

/-! ### Positivity forces the products to be nonnegative -/

section Complex

open scoped ComplexOrder

variable {q : ℂˣ} [hq : Fact (IsSelfAdjoint (q : ℂ))] {z : ℂ}

/-- If the Ocneanu trace is positive, its values on the symmetrizers of a real root `a` are
nonnegative. -/
private theorem prod_nonneg_of_ocneanuTrace_nonneg
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x))
    {χ : InfiniteTypeAHeckeAlgebra ℂ q →ₐ[ℂ] ℂ} {a : ℝ} (hχ : ∀ i, χ (T q i) = a)
    (hχs : ∀ x, χ (star x) = star (χ x)) (ha : (a : ℂ) * a = ((q : ℂ) - ↑q⁻¹) * a + 1)
    (n : ℕ) :
    0 ≤ ∏ k ∈ range n, (1 + a * z * ∑ j ∈ range k, ((a : ℂ) ^ 2) ^ j) := by
  have hτ := isMarkovTrace_ocneanuTrace (q := q) z
  have hpos : 0 < ∏ k ∈ range n, ∑ j ∈ range (k + 1), (a ^ 2) ^ j :=
    prod_pos fun k _ ↦ by
      rw [geom_sum_succ]
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sq_nonneg a) (sum_nonneg fun j _ ↦ pow_nonneg (sq_nonneg a) j)) one_pos
  have hχZ : χ (symmetrizer q (a : ℂ) n) =
      ((∏ k ∈ range n, ∑ j ∈ range (k + 1), (a ^ 2) ^ j : ℝ) : ℂ) := by
    rw [map_symmetrizer hχ]
    push_cast
    rfl
  have h' := h (symmetrizer q (a : ℂ) n)
  rw [map_star_symmetrizer_mul_self hτ hχ hχs ha, hτ.map_symmetrizer hχ ha, hχZ,
    Complex.star_def, Complex.conj_ofReal] at h'
  exact le_of_mul_le_mul_left (by rwa [mul_zero]) (Complex.zero_lt_real.2 hpos)

end Complex

/-! ### From nonnegative products to Wenzl's set -/

section Real

/-- If every partial product of a real sequence is nonnegative, then either every term is
positive or some term vanishes. -/
private theorem forall_pos_or_exists_eq_zero {f : ℕ → ℝ}
    (h : ∀ n, 0 ≤ ∏ k ∈ range n, f k) : (∀ k, 0 < f k) ∨ ∃ k, f k = 0 := by
  by_contra! H
  obtain ⟨hex, hne⟩ := H
  classical
  let k₀ := Nat.find hex
  have hk₀ : f k₀ < 0 := (Nat.find_spec hex).lt_of_ne (hne k₀)
  have hlt : 0 < ∏ j ∈ range k₀, f j := prod_pos fun j hj ↦
    not_le.1 (Nat.find_min hex (mem_range.1 hj))
  have := h (k₀ + 1)
  rw [prod_range_succ] at this
  exact (mul_neg_of_pos_of_neg hlt hk₀).not_ge this

/-- A sequence `A + B * t ^ k` with `0 ≤ t < 1` that is positive for every `k` has `0 ≤ A`. -/
private theorem nonneg_of_forall_pos_add_mul_pow {t A B : ℝ} (ht₀ : 0 ≤ t) (ht : t < 1)
    (h : ∀ k : ℕ, 0 < A + B * t ^ k) : 0 ≤ A := by
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht₀ ht).const_mul B).const_add A
  rw [mul_zero, add_zero] at this
  exact ge_of_tendsto' this fun k ↦ (h k).le

/-- If `1 + s * [k]_Q` and `Q ^ k - s * [k]_Q` are positive for every `k`, then `s` lies between
`0` and `Q - 1`. -/
private theorem mem_Icc_of_forall_pos {Q s : ℝ} (hQ : 0 < Q)
    (h₁ : ∀ k, 0 < 1 + s * ∑ j ∈ range k, Q ^ j)
    (h₂ : ∀ k, 0 < Q ^ k - s * ∑ j ∈ range k, Q ^ j) :
    s ∈ Set.Icc (min 0 (Q - 1)) (max 0 (Q - 1)) := by
  have hg := geom_sum_mul Q
  rcases lt_trichotomy Q 1 with hQ1 | rfl | hQ1
  · -- For `Q < 1`, multiply by `1 - Q > 0` and let `Q ^ k → 0`.
    have hlo := nonneg_of_forall_pos_add_mul_pow hQ.le hQ1 (A := 1 - Q + s) (B := -s)
      fun k ↦ by
        have := mul_pos (h₁ k) (sub_pos.2 hQ1)
        linear_combination this - s * hg k
    have hhi := nonneg_of_forall_pos_add_mul_pow hQ.le hQ1 (A := -s) (B := 1 - Q + s)
      fun k ↦ by
        have := mul_pos (h₂ k) (sub_pos.2 hQ1)
        linear_combination this + s * hg k
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · -- For `Q = 1`, `[k]_1 = k` and both `1 + s * k` and `1 - s * k` stay positive.
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h₁ h₂
    have hs : s = 0 := by
      by_contra hs
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / |s|)
      have hk' : 1 < |s| * k := by rwa [div_lt_iff₀' (abs_pos.2 hs)] at hk
      rcases abs_cases s with ⟨habs, -⟩ | ⟨habs, -⟩ <;> rw [habs] at hk'
      · linarith [h₂ k, mul_comm s k]
      · linarith [h₁ k, mul_comm s k]
    simp [hs]
  · -- For `Q > 1`, multiply by `(Q - 1) * Q⁻¹ ^ k > 0` and let `Q⁻¹ ^ k → 0`.
    have hQ₀ : Q ≠ 0 := hQ.ne'
    have hinv : ∀ k : ℕ, Q ^ k * Q⁻¹ ^ k = 1 := fun k ↦ by
      rw [← mul_pow, mul_inv_cancel₀ hQ₀, one_pow]
    have hlo := nonneg_of_forall_pos_add_mul_pow (inv_nonneg.2 hQ.le) (inv_lt_one_of_one_lt₀ hQ1)
      (A := s) (B := Q - 1 - s) fun k ↦ by
        have := mul_pos (mul_pos (h₁ k) (sub_pos.2 hQ1)) (pow_pos (inv_pos.2 hQ) k)
        linear_combination this + s * Q⁻¹ ^ k * hg k + s * hinv k
    have hhi := nonneg_of_forall_pos_add_mul_pow (inv_nonneg.2 hQ.le) (inv_lt_one_of_one_lt₀ hQ1)
      (A := Q - 1 - s) (B := s) fun k ↦ by
        have := mul_pos (mul_pos (h₂ k) (sub_pos.2 hQ1)) (pow_pos (inv_pos.2 hQ) k)
        linear_combination this - s * Q⁻¹ ^ k * hg k + (Q - 1 - s) * hinv k
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨hlo, by linarith⟩

/-- Multiplying the `k`-th factor `1 - s * Q⁻¹ * [k]_(Q⁻¹)` of the sign symmetrizers by
`Q ^ k > 0`, where `Q = r ^ 2`, gives `Q ^ k - s * [k]_Q`. -/
private theorem prod_pow_sub_nonneg {r s : ℝ} (hr : r ≠ 0) {n : ℕ}
    (h : 0 ≤ ∏ k ∈ range n, (1 + -(s * (-r⁻¹) ^ 2) * ∑ j ∈ range k, ((-r⁻¹) ^ 2) ^ j)) :
    0 ≤ ∏ k ∈ range n, ((r ^ 2) ^ k - s * ∑ j ∈ range k, (r ^ 2) ^ j) := by
  have hPQ : (-r⁻¹) ^ 2 * r ^ 2 = 1 := by field_simp
  have hfac : ∀ k : ℕ,
      (r ^ 2) ^ k * (1 + -(s * (-r⁻¹) ^ 2) * ∑ j ∈ range k, ((-r⁻¹) ^ 2) ^ j) =
        (r ^ 2) ^ k - s * ∑ j ∈ range k, (r ^ 2) ^ j := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : ((-r⁻¹) ^ 2 * r ^ 2) ^ (k + 1) = 1 := by rw [hPQ, one_pow]
      rw [sum_range_succ, geom_sum_succ]
      linear_combination r ^ 2 * ih - s * hpow
  rw [← prod_congr rfl fun k _ ↦ hfac k, prod_mul_distrib]
  exact mul_nonneg (prod_nonneg fun k _ ↦ by positivity) h

/-- **The real step of the necessity argument.** If the partial products of `1 + s * [k]_Q` and
of `Q ^ k - s * [k]_Q` are nonnegative, then `(1 + s) / (1 + Q)` lies in Wenzl's set. -/
private theorem mem_positiveMarkovSet_of_prod_nonneg {Q s : ℝ} (hQ : 0 < Q)
    (h₁ : ∀ n, 0 ≤ ∏ k ∈ range n, (1 + s * ∑ j ∈ range k, Q ^ j))
    (h₂ : ∀ n, 0 ≤ ∏ k ∈ range n, (Q ^ k - s * ∑ j ∈ range k, Q ^ j)) :
    (1 + s) / (1 + Q) ∈ positiveMarkovSet Q := by
  have hQ₁ : (1 + Q) ≠ 0 := by positivity
  rcases forall_pos_or_exists_eq_zero h₁ with h₁ | ⟨k, hk⟩
  · rcases forall_pos_or_exists_eq_zero h₂ with h₂ | ⟨k, hk⟩
    · -- No factor vanishes: the closed interval.
      obtain ⟨hlo, hhi⟩ := mem_Icc_of_forall_pos hQ h₁ h₂
      refine mem_positiveMarkovSet.2 (Or.inl ?_)
      have hQ₁' : 0 ≤ 1 + Q := by positivity
      rcases le_total 1 Q with h | h
      · rw [min_eq_left (by linarith)] at hlo
        rw [max_eq_right (by linarith)] at hhi
        rw [min_eq_left (div_le_div_of_nonneg_right h hQ₁'),
          max_eq_right (div_le_div_of_nonneg_right h hQ₁')]
        exact ⟨by gcongr; linarith, by gcongr; linarith⟩
      · rw [min_eq_right (by linarith)] at hlo
        rw [max_eq_left (by linarith)] at hhi
        rw [min_eq_right (div_le_div_of_nonneg_right h hQ₁'),
          max_eq_left (div_le_div_of_nonneg_right h hQ₁')]
        exact ⟨by gcongr; linarith, by gcongr; linarith⟩
    · -- `Q ^ k = s * [k]_Q`: the parameter `a_k(Q)`.
      have hS : ∑ j ∈ range k, Q ^ j ≠ 0 := fun hS ↦ by
        rw [hS, mul_zero, sub_zero] at hk
        exact (pow_pos hQ k).ne' hk
      have hk0 : k ≠ 0 := by rintro rfl; simp at hS
      refine mem_positiveMarkovSet.2 (Or.inr ⟨k, by exact_mod_cast hk0, ?_⟩)
      rw [wenzlParam_natCast, sum_range_succ, div_eq_div_iff (mul_ne_zero hQ₁ hS) hQ₁]
      linear_combination (1 + Q) * hk
  · -- `1 + s * [k]_Q = 0`: the parameter `a_(-k)(Q)`.
    have hS : ∑ j ∈ range k, Q ^ j ≠ 0 := fun hS ↦ by simp [hS] at hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hS)
    refine mem_positiveMarkovSet.2 (Or.inr ⟨-((k + 1 : ℕ) : ℤ), by omega, ?_⟩)
    rw [wenzlParam_neg_natCast, Nat.add_sub_cancel, div_eq_div_iff (mul_ne_zero hQ₁ hS) hQ₁]
    linear_combination -(1 + Q) * hk - (1 + Q) * geom_sum_succ (x := Q) (n := k)

end Real

/-! ### The necessity theorem -/

open scoped ComplexOrder in
/-- **Necessity in Wenzl's classification of the positive Markov traces at real parameters**
(Wenzl, Theorem 3.6(a), for `Q ≠ 1`; the same argument covers `Q = 1`). Let `q` be a real nonzero
parameter, `Q = q ^ 2`, and give the infinite type-A Hecke algebra over `ℂ` the involution
fixing every generator and conjugating scalars. If the Ocneanu trace with parameter `z` is
positive, `0 ≤ τ (x* x)` for every `x`, then its projection parameter
`η = (z + q⁻¹) / (q + q⁻¹)` is a real number in `TauCeti.positiveMarkovSet Q`: it lies in the
closed interval between `1 / (1 + Q)` and `Q / (1 + Q)` or equals `a_d(Q)` for an integer
`d ≠ 0`. -/
theorem exists_mem_positiveMarkovSet_of_ocneanuTrace_nonneg (q : ℂˣ)
    [hq : Fact (IsSelfAdjoint (q : ℂ))] (z : ℂ)
    (h : ∀ x : InfiniteTypeAHeckeAlgebra ℂ q, 0 ≤ ocneanuTrace ℂ q z (star x * x)) :
    ∃ η ∈ positiveMarkovSet ((q : ℂ) ^ 2).re,
      (z + ((q⁻¹ : ℂˣ) : ℂ)) / ((q : ℂ) + ((q⁻¹ : ℂˣ) : ℂ)) = η := by
  set r := (q : ℂ).re
  have hr : (q : ℂ) = r := (Complex.re_eq_ofReal_of_isSelfAdjoint hq.out).1 rfl
  have hr₀ : r ≠ 0 := fun h ↦ q.ne_zero (by rw [hr, h, Complex.ofReal_zero])
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr₀
  have hqinv : ((q⁻¹ : ℂˣ) : ℂ) = (r : ℂ)⁻¹ := by rw [Units.val_inv_eq_inv_val, hr]
  -- The traces of the index symmetrizers (`a = q`) and of the sign symmetrizers (`a = -q⁻¹`).
  have hA := prod_nonneg_of_ocneanuTrace_nonneg h (a := r) (χ := indexCharacter ℂ q)
    (fun i ↦ by rw [indexCharacter_T, hr]) indexCharacter_star
    (by rw [hqinv, hr]; field_simp; ring)
  have hB := prod_nonneg_of_ocneanuTrace_nonneg h (a := -r⁻¹) (χ := signCharacter ℂ q)
    (fun i ↦ by rw [signCharacter_T, hqinv]; push_cast; ring) signCharacter_star
    (by rw [hqinv, hr]; push_cast; field_simp; ring)
  -- The first factor beyond the trivial one shows that `s = q * z` is real.
  have hs : (r : ℂ) * z = ((r : ℂ) * z).re := by
    have h2 : 0 ≤ 1 + (r : ℂ) * z := by simpa [prod_range_succ] using hA 2
    have him := (Complex.nonneg_iff.1 h2).2
    rw [Complex.add_im, Complex.one_im, zero_add] at him
    exact Complex.ext (by simp) (by simp [← him])
  set sr := ((r : ℂ) * z).re
  have h₁ : ∀ n, 0 ≤ ∏ k ∈ range n, (1 + sr * ∑ j ∈ range k, (r ^ 2) ^ j) := fun n ↦ by
    have := hA n
    simp only [hs] at this
    exact Complex.zero_le_real.1 (by push_cast; exact this)
  have hz : ((-r⁻¹ : ℝ) : ℂ) * z = ((-(sr * (-r⁻¹) ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [← hs]
    field_simp
  have h₂ : ∀ n, 0 ≤ ∏ k ∈ range n, ((r ^ 2) ^ k - sr * ∑ j ∈ range k, (r ^ 2) ^ j) :=
    fun n ↦ prod_pow_sub_nonneg hr₀ <| by
      have := hB n
      simp only [hz] at this
      exact Complex.zero_le_real.1 (by exact_mod_cast this)
  refine ⟨(1 + sr) / (1 + r ^ 2), ?_, ?_⟩
  · rw [hr, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact mem_positiveMarkovSet_of_prod_nonneg (by positivity) h₁ h₂
  · have hden : (1 : ℂ) + (r : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
    have hrr : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hrC
    have hsum : (r : ℂ) + (r : ℂ)⁻¹ ≠ 0 := fun h0 ↦ hden (by linear_combination (r : ℂ) * h0 - hrr)
    rw [hqinv, hr, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, ← hs,
      Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow, div_eq_div_iff hsum hden]
    linear_combination ((r : ℂ) - z) * hrr

end InfiniteTypeAHeckeAlgebra

end TauCeti

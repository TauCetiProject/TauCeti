/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.Ring.Idempotent

/-!
# Elementary inequalities in seminormed rings

This file records elementary consequences of the submultiplicativity of the norm (for instance, an
idempotent has norm at least `1` exactly when it is nonzero: `IsIdempotentElem.one_le_norm_iff`,
so an idempotent has norm `< 1` exactly when it is `0` and lies within `< 1` of `1` exactly when it
is `1`), including its form
`‖a * b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ` for the extended norm (`TauCeti.eNorm_mul_le`), `‖1‖ ≤ 1`
(`TauCeti.norm_one_le_one`) and, for a multiplicative norm, `‖1‖ ∈ {0, 1}`
(`TauCeti.norm_one_eq_zero_or_eq_one`), so that a bound `‖x‖ ≤ 1` may assume `NormOneClass`
(`TauCeti.norm_le_one_of_normOneClass`), exact positive-power norms for multiplicative norms without
`NormOneClass` (so `‖qⁿ‖ < 1 ↔ ‖q‖ < 1` for `n ≠ 0`, `TauCeti.norm_pow_lt_one_iff`),
an estimate for `‖w - 1‖` with `‖w‖ ≤ 1` when the norm is multiplicative
(`TauCeti.norm_sub_one_le_norm_sub_one_mul_add`), convergence to `0` of finite partial products
when factors tend to `0` cofinitely (`TauCeti.tendsto_finsetProd_cofinite_zero`), and norm bounds
for powers of units — such as `‖uⁿ‖ ≤ rⁿ` for `n ≠ 0` when `‖u‖ ≤ r` and `‖u⁻¹‖ ≤ r⁻¹`
(`Units.norm_zpow_le`), and the shell lemma `Units.exists_lt_norm_zpow_lt` showing that the
norms of integer powers of a unit `u` with `‖u‖ < 1` in a nontrivial normed ring visit every open
interval `(a, b)` with `0 ≤ a` and `a * ‖u⁻¹‖ < b`.

Likewise, under a multiplicative norm an equality `‖x‖ = ‖y‖` may assume `NormOneClass`
(`TauCeti.norm_eq_norm_of_normOneClass`), and when moreover `‖1‖ = 1`, a root of unity has norm one
(`TauCeti.norm_eq_one_of_pow_eq_one`), and so does a root of `-1`
(`TauCeti.norm_eq_one_of_pow_eq_neg_one`). An element `c` with `0 < ‖c‖` and `‖c‖ ≠ 1`
satisfies `c ^ n = c` only for `n = 1` (`TauCeti.pow_eq_self_iff_of_norm_ne_one`).

The affine estimate `TauCeti.sub_mul_mem_closedBall_of_norm_le` bounds the distance of
`w₀ - w₁ * u` from `w₀` using a bound on the norm of `u`. For `‖w‖ ≤ 1` and `‖c‖ ≤ 1`,
`‖w - z * c‖ ^ 2 ≤ 2 + 2 * ‖z‖ ^ 2` (`TauCeti.sq_norm_sub_mul_le`). When `‖1‖ = 1` the powers of
`w` in the closed ball of radius `r` about `0` satisfy `‖wᵏ‖ ≤ rᵏ`
(`TauCeti.norm_pow_le_of_mem_closedBall`).

Among the former are the estimates `‖e * a - c‖ ≤ ‖e‖ ‖a - b‖ + ‖e * b - c‖`
(`TauCeti.norm_mul_sub_le_left`) and `‖a * e - c‖ ≤ ‖a - b‖ ‖e‖ + ‖b * e - c‖`
(`TauCeti.norm_mul_sub_le_right`), which compare a product with `c` through the product with `b`,
the nonvanishing `1 - x ≠ 0` and `x - 1 ≠ 0` for `‖x‖ < 1`
(`TauCeti.one_sub_ne_zero_of_norm_lt_one`, `TauCeti.sub_one_ne_zero_of_norm_lt_one`),
the equivalence of `w₁ = w₁ * w₂` with `w₁ = 0` when `‖w₂‖ < 1`
(`TauCeti.left_eq_mul_iff_of_norm_lt_one`, and `TauCeti.mul_eq_left_iff_of_norm_lt_one` for the
form `w₁ * w₂ = w₁`),
the lower bound `1 - ‖q‖ ≤ ‖1 - qⁿ‖` for `‖q‖ ≤ 1` and `n ≠ 0`
(`TauCeti.one_sub_norm_le_norm_one_sub_pow`),
and `‖a * c - b * d‖ₑ ≤ ‖a - b‖ₑ + ‖c - d‖ₑ` for `‖b‖ ≤ 1` and `‖c‖ ≤ 1`
(`TauCeti.eNorm_mul_sub_mul_le`), which bounds the change of a product of two factors, and its
relative form `‖u * v - p * q‖ ≤ 3 δ ‖p‖ ‖q‖` when `‖u - p‖ ≤ δ ‖p‖`, `‖v - q‖ ≤ δ ‖q‖` and
`δ ≤ 1` (`TauCeti.norm_mul_sub_mul_le_of_norm_sub_le_mul`).

Under a multiplicative norm, multiplication by an element of norm `1` maps each punctured ball
about `0` to itself (`TauCeti.mul_mem_ball_zero_sdiff_singleton_of_norm_eq_one`).

Multiplying by elements of norm at most one on the left, on the right or on both sides does not
increase the norm (`TauCeti.norm_mul_le_of_norm_le_one_left`,
`TauCeti.norm_mul_le_of_norm_le_one_right`, `TauCeti.norm_mul_mul_le_of_norm_le_one`).

In a seminormed commutative ring, `Finset.prod_mul_norm_le_norm_prod_mul` multiplies
lower bounds for multiplication. If `0 ≤ b i` and `b i * ‖x‖ ≤ ‖f i * x‖`
for all `x` and each `i ∈ s`, the product of the constants gives the corresponding bound for
multiplication by the product of the factors. In a seminormed ring, commutative or not, a
homomorphism `Φ` from the free commutative monoid `J → ℕ` with `T_j = Φ (Pi.single j 1)` satisfies
`‖Φ m‖ ≤ ‖1‖ * ∏ j, ‖T_j ^ m j‖` (`MonoidHom.norm_map_ofAdd_le`).

Powers of two elements of norm at most `M` differ by at most `n * M ^ (n - 1)` times their
distance: `‖xⁿ - yⁿ‖ ≤ n * M ^ (n - 1) * ‖x - y‖` (`TauCeti.norm_pow_sub_pow_le`), which bounds the
error of evaluating a polynomial at an approximation of its argument.

Under a multiplicative norm, if `1 < ‖a‖` and `0 < B ≤ ‖b‖`, then `B < ‖a * b‖`
(`TauCeti.lt_norm_mul_of_one_lt_norm_of_le_norm`). If moreover `‖1‖ = 1`, `‖π‖ ^ (d * e) = c⁻¹`
with `0 < c ≠ 1` and every `‖bᵢ‖ ^ d` lies in `c ^ ℤ`, then the terms `bᵢ πⁱ`, `i < e`, have
pairwise distinct norms (`TauCeti.pairwise_norm_mul_pow_ne`), as for a `π`-adic expansion.
-/

public section

namespace TauCeti

/-- In a non-unital normed ring with multiplicative norm, multiplication by an element of norm `1`
maps each punctured ball about `0` to itself. -/
theorem mul_mem_ball_zero_sdiff_singleton_of_norm_eq_one {𝕜 : Type*} [NonUnitalNormedRing 𝕜]
    [NormMulClass 𝕜]
    {r : ℝ} {ζ : 𝕜} (hζ : ‖ζ‖ = 1) (w : ↥(Metric.ball (0 : 𝕜) r \ {0})) :
    ζ * w ∈ Metric.ball (0 : 𝕜) r \ {0} := by
  have h : ‖ζ * w‖ = ‖(w : 𝕜)‖ := by rw [norm_mul, hζ, one_mul]
  refine ⟨mem_ball_zero_iff.2 (h.trans_lt (mem_ball_zero_iff.1 w.property.1)), ?_⟩
  exact norm_ne_zero_iff.1 (h.trans_ne (norm_ne_zero_iff.2 w.property.2))

/-- If `‖u‖ ≤ ρ`, then `w₀ - w₁ * u` lies in the closed ball of radius `‖w₁‖ * ρ` about `w₀`. -/
theorem sub_mul_mem_closedBall_of_norm_le {R : Type*} [NonUnitalSeminormedRing R]
    (w₀ w₁ : R) {u : R} {ρ : ℝ} (hu : ‖u‖ ≤ ρ) :
    w₀ - w₁ * u ∈ Metric.closedBall w₀ (‖w₁‖ * ρ) := by
  rw [mem_closedBall_iff_norm, sub_sub_cancel_left, norm_neg]
  exact norm_mul_le_of_le le_rfl hu

/-- If `‖w‖ ≤ 1` and `‖c‖ ≤ 1`, the squared norm of `w - z * c` is at most `2 + 2 * ‖z‖ ^ 2`. -/
theorem sq_norm_sub_mul_le {R : Type*} [NonUnitalSeminormedRing R] {w c : R} (hw : ‖w‖ ≤ 1)
    (z : R) (hc : ‖c‖ ≤ 1) : ‖w - z * c‖ ^ 2 ≤ 2 + 2 * ‖z‖ ^ 2 := by
  have h := (norm_sub_le w (z * c)).trans
    (add_le_add hw (norm_mul_le_of_le le_rfl hc |>.trans_eq (mul_one _)))
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖z‖ - 1)]

/-- The product of an element of the open unit ball with an element of the closed unit ball
belongs to the open unit ball. -/
theorem norm_mul_lt_one {K : Type*} [NonUnitalSeminormedRing K] (u v : K) (hu : ‖u‖ < 1)
    (hv : ‖v‖ ≤ 1) : ‖u * v‖ < 1 :=
  (norm_mul_le u v).trans_lt <| (mul_le_of_le_one_right (norm_nonneg u) hv).trans_lt hu

/-- In a normed ring with `‖w₂‖ < 1`, `w₁ = w₁ * w₂` holds exactly when `w₁ = 0`. -/
@[simp]
theorem left_eq_mul_iff_of_norm_lt_one {R : Type*} [NonUnitalNormedRing R] {w₁ w₂ : R}
    (h2 : ‖w₂‖ < 1) : w₁ = w₁ * w₂ ↔ w₁ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_mul]⟩
  by_contra h0
  have h1 : ‖w₁‖ ≤ ‖w₁‖ * ‖w₂‖ := (congrArg norm h).le.trans (norm_mul_le _ _)
  exact h1.not_gt (mul_lt_of_lt_one_right (norm_pos_iff.2 h0) h2)

/-- In a normed ring with `‖w₂‖ < 1`, `w₁ * w₂ = w₁` holds exactly when `w₁ = 0`. -/
@[simp]
theorem mul_eq_left_iff_of_norm_lt_one {R : Type*} [NonUnitalNormedRing R] {w₁ w₂ : R}
    (h2 : ‖w₂‖ < 1) : w₁ * w₂ = w₁ ↔ w₁ = 0 :=
  eq_comm.trans (left_eq_mul_iff_of_norm_lt_one h2)

/-- The extended norm is submultiplicative: `‖a * b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ`. -/
theorem eNorm_mul_le {R : Type*} [NonUnitalSeminormedRing R] (a b : R) :
    ‖a * b‖ₑ ≤ ‖a‖ₑ * ‖b‖ₑ := by
  simpa only [eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] using nnNorm_mul_le a b

/-- The distance from `e * a` to `c` exceeds the distance from `e * b` to `c` by at most
`‖e‖ ‖a - b‖`: `‖e * a - c‖ ≤ ‖e‖ ‖a - b‖ + ‖e * b - c‖`. -/
theorem norm_mul_sub_le_left {R : Type*} [NonUnitalSeminormedRing R] (e a b c : R) :
    ‖e * a - c‖ ≤ ‖e‖ * ‖a - b‖ + ‖e * b - c‖ := by
  rw [← sub_add_sub_cancel (e * a) (e * b) c, ← mul_sub]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)

/-- The distance from `a * e` to `c` exceeds the distance from `b * e` to `c` by at most
`‖a - b‖ ‖e‖`: `‖a * e - c‖ ≤ ‖a - b‖ ‖e‖ + ‖b * e - c‖`. This is the right-multiplication
version of `TauCeti.norm_mul_sub_le_left`. -/
theorem norm_mul_sub_le_right {R : Type*} [NonUnitalSeminormedRing R] (e a b c : R) :
    ‖a * e - c‖ ≤ ‖a - b‖ * ‖e‖ + ‖b * e - c‖ := by
  rw [← sub_add_sub_cancel (a * e) (b * e) c, ← sub_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)

section NormLeOne

variable {R : Type*} [NonUnitalSeminormedRing R] {p q : R}

/-- Left multiplication by an element of norm at most one does not increase the norm. -/
theorem norm_mul_le_of_norm_le_one_left (hq : ‖q‖ ≤ 1) (x : R) : ‖q * x‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hq)

/-- Right multiplication by an element of norm at most one does not increase the norm. -/
theorem norm_mul_le_of_norm_le_one_right (hq : ‖q‖ ≤ 1) (x : R) : ‖x * q‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hq)

/-- Multiplying on the left and on the right by elements of norm at most one does not increase
the norm. -/
theorem norm_mul_mul_le_of_norm_le_one (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (x : R) :
    ‖p * x * q‖ ≤ ‖x‖ :=
  (norm_mul_le_of_norm_le_one_right hq _).trans (norm_mul_le_of_norm_le_one_left hp x)

/-- Changing both factors of a product costs at most the sum of the changes
when the intermediate product has both factors in the closed unit ball. -/
theorem norm_mul_sub_mul_le {a b c d : R} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    ‖a * c - b * d‖ ≤ ‖a - b‖ + ‖c - d‖ := by
  rw [← sub_add_sub_cancel (a * c) (b * c) (b * d), ← sub_mul, ← mul_sub]
  exact norm_add_le_of_le (norm_mul_le_of_norm_le_one_right hc _)
    (norm_mul_le_of_norm_le_one_left hb _)

end NormLeOne

/-- Replacing the factors `b` and `d` of `b * d` by `a` and `c` changes the product by at most the
sum of the two changes, `‖a * c - b * d‖ₑ ≤ ‖a - b‖ₑ + ‖c - d‖ₑ`, when `‖b‖ ≤ 1` and `‖c‖ ≤ 1`.
This is the normed counterpart of `TauCeti.abs_mul_sub_mul_le`. -/
theorem eNorm_mul_sub_mul_le {R : Type*} [NonUnitalSeminormedRing R] {a b c d : R}
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a * c - b * d‖ₑ ≤ ‖a - b‖ₑ + ‖c - d‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _)
    (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_mul_sub_mul_le hb hc)

/-- If `u` and `v` are within relative error `δ ≤ 1` of `p` and `q`, `‖u - p‖ ≤ δ ‖p‖` and
`‖v - q‖ ≤ δ ‖q‖`, then `u * v` is within `3 δ ‖p‖ ‖q‖` of `p * q`. -/
theorem norm_mul_sub_mul_le_of_norm_sub_le_mul {R : Type*} [NonUnitalSeminormedRing R]
    {u v p q : R} {δ : ℝ} (hδ : δ ≤ 1) (hu : ‖u - p‖ ≤ δ * ‖p‖) (hv : ‖v - q‖ ≤ δ * ‖q‖) :
    ‖u * v - p * q‖ ≤ 3 * δ * (‖p‖ * ‖q‖) := by
  have hv' : ‖v‖ ≤ 2 * ‖q‖ := by
    linarith [norm_le_norm_add_norm_sub' v q, mul_le_of_le_one_left (norm_nonneg q) hδ]
  have hp : 0 ≤ δ * ‖p‖ := (norm_nonneg _).trans hu
  rw [← sub_add_sub_cancel (u * v) (p * v) (p * q), ← sub_mul, ← mul_sub]
  calc ‖(u - p) * v + p * (v - q)‖ ≤ ‖u - p‖ * ‖v‖ + ‖p‖ * ‖v - q‖ :=
        norm_add_le_of_le (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ δ * ‖p‖ * (2 * ‖q‖) + ‖p‖ * (δ * ‖q‖) := by
        gcongr
    _ = 3 * δ * (‖p‖ * ‖q‖) := by ring

/-- For `‖q‖ < 1` also `‖qⁿ‖ < 1` for every `n ≠ 0`. -/
theorem norm_pow_lt_one {R : Type*} [SeminormedRing R] {q : R} (hq : ‖q‖ < 1) {n : ℕ}
    (hn : n ≠ 0) : ‖q ^ n‖ < 1 :=
  (norm_pow_le' q (Nat.pos_of_ne_zero hn)).trans_lt (pow_lt_one₀ (norm_nonneg q) hq hn)

/-- On the closed ball of radius `r` about `0`, the powers `wᵏ` are bounded by `rᵏ`. -/
theorem norm_pow_le_of_mem_closedBall {R : Type*} [SeminormedRing R] [NormOneClass R] {r : ℝ}
    {w : R} (hw : w ∈ Metric.closedBall (0 : R) r) (k : ℕ) : ‖w ^ k‖ ≤ r ^ k :=
  (norm_pow_le w k).trans (pow_le_pow_left₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw) k)

/-- Multiplying by further powers of an element of norm at most one does not increase the norm:
`‖qⁿ w‖ ≤ ‖qᵐ w‖` when `‖q‖ ≤ 1` and `m ≤ n`. -/
theorem norm_pow_mul_le_norm_pow_mul {R : Type*} [SeminormedRing R] {q : R} (hq : ‖q‖ ≤ 1)
    (w : R) {m n : ℕ} (hmn : m ≤ n) : ‖q ^ n * w‖ ≤ ‖q ^ m * w‖ := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    calc ‖q ^ (n + 1) * w‖ = ‖q * (q ^ n * w)‖ := by rw [pow_succ', mul_assoc]
      _ ≤ ‖q ^ m * w‖ := (norm_mul_le_of_norm_le_one_left hq _).trans ih

/-- Without the normalisation `‖1‖ = 1`, powers are still bounded by `‖xⁿ‖ ≤ max ‖1‖ 1 * ‖x‖ⁿ`,
including the power `x⁰ = 1`. -/
theorem norm_pow_le_max_mul {R : Type*} [SeminormedRing R] (x : R) (n : ℕ) :
    ‖x ^ n‖ ≤ max ‖(1 : R)‖ 1 * ‖x‖ ^ n := by
  rcases n with _ | n
  · simp
  · exact (norm_pow_le' x n.succ_pos).trans
      (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

/-- Without the normalisation `‖1‖ = 1`, a product with a power still satisfies
`‖x * yⁿ‖ ≤ ‖x‖ * ‖y‖ⁿ`, including the case `n = 0`, where `x * y⁰ = x`. -/
theorem norm_mul_pow_le {R : Type*} [SeminormedRing R] (x y : R) (n : ℕ) :
    ‖x * y ^ n‖ ≤ ‖x‖ * ‖y‖ ^ n := by
  rcases n with _ | n
  · simp
  · exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_pow_le' y n.succ_pos) (norm_nonneg x))

/-- A coefficient bound at a positive scale `s` gives a geometric bound for the monomial
`a * t ^ k` throughout the closed ball of radius `r` about zero. -/
theorem norm_mul_pow_le_mul_div_pow {R : Type*} [SeminormedRing R] {a t : R} {B r s : ℝ}
    {k : ℕ} (hs : 0 < s) (ha : ‖a‖ * s ^ k ≤ B) (ht : ‖t‖ ≤ r) :
    ‖a * t ^ k‖ ≤ B * (r / s) ^ k := by
  calc ‖a * t ^ k‖ ≤ ‖a‖ * ‖t‖ ^ k := norm_mul_pow_le a t k
    _ ≤ ‖a‖ * r ^ k := by gcongr
    _ = ‖a‖ * s ^ k * (r / s) ^ k := by rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hs.ne']
    _ ≤ B * (r / s) ^ k := by
      have : 0 ≤ r := (norm_nonneg t).trans ht
      gcongr

/-- Without the normalisation `‖1‖ = 1`, multiplying on the right by a power of an element of norm
at most `1` does not increase the norm. -/
theorem norm_mul_pow_le_of_norm_le_one {R : Type*} [SeminormedRing R] {y : R} (x : R)
    (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖x * y ^ n‖ ≤ ‖x‖ :=
  (norm_mul_pow_le x y n).trans
    (mul_le_of_le_one_right (norm_nonneg x) (pow_le_one₀ (norm_nonneg y) hy))

/-- A product of a nonzero power of an element of the open unit ball with any power of an element
of the closed unit ball stays in the open unit ball: `‖uᵐ vⁿ‖ < 1` for `m ≠ 0`. -/
theorem norm_pow_mul_pow_lt_one {K : Type*} [SeminormedRing K] (u v : K) (hu : ‖u‖ < 1)
    (hv : ‖v‖ ≤ 1) {m : ℕ} (hm : m ≠ 0) (n : ℕ) : ‖u ^ m * v ^ n‖ < 1 :=
  calc ‖u ^ m * v ^ n‖ ≤ ‖u ^ m‖ * ‖v‖ ^ n := norm_mul_pow_le _ _ _
    _ ≤ ‖u ^ m‖ := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)
    _ < 1 := norm_pow_lt_one hu hm

/-- **Difference of powers.** If `‖x‖ ≤ M` and `‖y‖ ≤ M`, then
`‖xⁿ - yⁿ‖ ≤ n * M ^ (n - 1) * ‖x - y‖`. Neither commutativity nor `‖1‖ = 1` is needed. -/
theorem norm_pow_sub_pow_le {R : Type*} [SeminormedRing R] {x y : R} {M : ℝ} (hx : ‖x‖ ≤ M)
    (hy : ‖y‖ ≤ M) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ n * M ^ (n - 1) * ‖x - y‖ := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖x ^ (n + 1) - y ^ (n + 1)‖ = ‖x * (x ^ n - y ^ n) + (x - y) * y ^ n‖ := by
          rw [pow_succ', pow_succ', mul_sub, sub_mul, sub_add_sub_cancel]
      _ ≤ ‖x‖ * ‖x ^ n - y ^ n‖ + ‖x - y‖ * ‖y‖ ^ n :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_pow_le _ _ _))
      _ ≤ M * (n * M ^ (n - 1) * ‖x - y‖) + ‖x - y‖ * M ^ n := by gcongr
      _ = (n + 1 : ℕ) * M ^ (n + 1 - 1) * ‖x - y‖ := by
          rcases n with _ | n
          · simp
          · push_cast
            ring

/-- Left-multiplying by `uⁿ` decreases the norm by at most `‖u⁻¹‖ⁿ`, including the case `n = 0`. -/
theorem _root_.Units.norm_le_norm_inv_pow_mul_norm_pow_mul {R : Type*} [SeminormedRing R] (u : Rˣ)
    (n : ℕ) (x : R) :
    ‖x‖ ≤ ‖((u⁻¹ : Rˣ) : R)‖ ^ n * ‖(u : R) ^ n * x‖ := by
  rcases n with _ | n
  · simp
  · calc ‖x‖ = ‖(↑((u ^ (n + 1))⁻¹) : R) * (↑(u ^ (n + 1)) * x)‖ := by
          rw [Units.inv_mul_cancel_left]
      _ ≤ ‖(↑((u ^ (n + 1))⁻¹) : R)‖ * ‖↑(u ^ (n + 1)) * x‖ := norm_mul_le _ _
      _ = ‖((u⁻¹ : Rˣ) : R) ^ (n + 1)‖ * ‖(u : R) ^ (n + 1) * x‖ := by simp
      _ ≤ ‖((u⁻¹ : Rˣ) : R)‖ ^ (n + 1) * ‖(u : R) ^ (n + 1) * x‖ :=
          mul_le_mul_of_nonneg_right (norm_pow_le' _ n.succ_pos) (norm_nonneg _)

/-- A unit `u` with `‖u‖ ≤ r` and `‖u⁻¹‖ ≤ r⁻¹` satisfies `‖uⁿ‖ ≤ rⁿ` for every nonzero integer
`n`, by submultiplicativity of the norm applied to `u` or to `u⁻¹`. The case `n = 0` is excluded
because `‖1‖` may exceed `1`. -/
theorem _root_.Units.norm_zpow_le {R : Type*} [SeminormedRing R] {u : Rˣ} {r : ℝ}
    (hu : ‖(u : R)‖ ≤ r) (hu' : ‖((u⁻¹ : Rˣ) : R)‖ ≤ r⁻¹) {n : ℤ} (hn : n ≠ 0) :
    ‖((u ^ n : Rˣ) : R)‖ ≤ r ^ n := by
  rcases n with k | k
  · have hk : 0 < k := by rw [Int.ofNat_eq_natCast] at hn; omega
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact (norm_pow_le' _ hk).trans (pow_le_pow_left₀ (norm_nonneg _) hu k)
  · simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact (norm_pow_le' _ k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hu' _)

/-- In a nontrivial normed ring, `1 ≤ ‖u‖ⁿ * ‖u⁻ⁿ‖` for every unit `u` and every `n : ℕ`. -/
theorem _root_.Units.one_le_norm_pow_mul_norm_zpow_neg {R : Type*} [NormedRing R] [Nontrivial R]
    (u : Rˣ) (n : ℕ) :
    1 ≤ ‖(u : R)‖ ^ n * ‖((u ^ (-(n : ℤ)) : Rˣ) : R)‖ :=
  (one_le_norm_one R).trans <| by
    simpa [zpow_neg, ← inv_pow] using (u⁻¹).norm_le_norm_inv_pow_mul_norm_pow_mul n 1

/-- **Shells for submultiplicative unit powers.** In a nontrivial normed ring, the norms of integer
powers of a unit `u` with `‖u‖ < 1` visit every open interval `(a, b)` with `0 ≤ a` and
`a * ‖u⁻¹‖ < b`. Unlike `rescale_to_shell_zpow` (which applies `exists_mem_Ico_zpow` using
multiplicativity `‖u ^ z‖ = ‖u‖ ^ z`) or `TauCeti.NormedRing.PseudoUniformizer`, the norm need
not be multiplicative on `u`. -/
theorem _root_.Units.exists_lt_norm_zpow_lt {R : Type*} [NormedRing R] [Nontrivial R]
    (u : Rˣ) (hu : ‖(u : R)‖ < 1) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a * ‖((u⁻¹ : Rˣ) : R)‖ < b) :
    ∃ z : ℤ, a < ‖((u ^ z : Rˣ) : R)‖ ∧ ‖((u ^ z : Rˣ) : R)‖ < b := by
  let M : ℝ := ‖((u⁻¹ : Rˣ) : R)‖
  have hM : 0 < M := Units.norm_pos u⁻¹
  have hb : 0 < b := (mul_nonneg ha hM.le).trans_lt hab
  let φ (z : ℤ) : ℝ := ‖((u ^ z : Rˣ) : R)‖
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one hb hu
  have hφ₁ : φ (m₁ + 1 : ℕ) < b := by
    have hpow : ‖(u : R)‖ ^ (m₁ + 1) < b :=
      (pow_le_pow_of_le_one (norm_nonneg _) hu.le (Nat.le_succ m₁)).trans_lt hm₁
    simpa only [φ, zpow_natCast, Units.val_pow_eq_pow_val] using
      (norm_pow_le' (u : R) m₁.succ_pos).trans_lt hpow
  rcases ha.eq_or_lt with rfl | ha_pos
  · exact ⟨(m₁ + 1 : ℕ), Units.norm_pos _, hφ₁⟩
  obtain ⟨m₂, hm₂⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr ha_pos) hu
  have hpow₂ : ‖(u : R)‖ ^ (m₂ + 1) < a⁻¹ :=
    (pow_le_pow_of_le_one (norm_nonneg _) hu.le (Nat.le_succ m₂)).trans_lt hm₂
  let z₀ : ℤ := -((m₂ + 1 : ℕ) : ℤ)
  have hφ₀ : a < φ z₀ := by
    have h1 := u.one_le_norm_pow_mul_norm_zpow_neg (m₂ + 1)
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (‖(u : R)‖ ^ (m₂ + 1) * φ z₀) := mul_le_mul_of_nonneg_left h1 ha
      _ < a * (a⁻¹ * φ z₀) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpow₂ (Units.norm_pos _)) ha_pos
      _ = φ z₀ := mul_inv_cancel_left₀ ha_pos.ne' _
  have hstep (z : ℤ) : φ z ≤ φ (z + 1) * M := by
    have hz : u ^ z = u ^ (z + 1) * u⁻¹ := by rw [zpow_add_one, mul_inv_cancel_right]
    have hval : ((u ^ z : Rˣ) : R) = ((u ^ (z + 1) : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) :=
      congrArg Units.val hz
    exact (congrArg norm hval).le.trans (norm_mul_le _ _)
  suffices ∀ (k : ℕ) (w : ℤ), a < φ w → φ (w + k) < b → ∃ z, a < φ z ∧ φ z < b by
    obtain ⟨k, hk⟩ := Int.le.dest (by omega : z₀ ≤ ((m₁ + 1 : ℕ) : ℤ))
    exact this k z₀ hφ₀ (hk.symm ▸ hφ₁)
  intro k
  induction k with
  | zero => exact fun w haw hbw ↦ ⟨w, haw, by simpa using hbw⟩
  | succ k ih =>
    intro w haw hb₁
    rcases lt_or_ge a (φ (w + 1)) with hgt | hle
    · refine ih (w + 1) hgt ?_
      have heq : w + 1 + (k : ℤ) = w + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [heq]
    · exact ⟨w, haw, ((hstep w).trans (mul_le_mul_of_nonneg_right hle hM.le)).trans_lt hab⟩

/-- In a seminormed commutative ring, suppose `0 ≤ b i` and `b i * ‖x‖ ≤ ‖f i * x‖` for every
`i ∈ s` and every `x`. Then multiplication by the product of the `f i` has lower bound
`∏ i ∈ s, b i`. -/
theorem _root_.Finset.prod_mul_norm_le_norm_prod_mul {ι A : Type*} [SeminormedCommRing A]
    (s : Finset ι) (f : ι → A) (b : ι → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, ∀ x, b i * ‖x‖ ≤ ‖f i * x‖) (x : A) :
    (∏ i ∈ s, b i) * ‖x‖ ≤ ‖(∏ i ∈ s, f i) * x‖ := by
  rw [← s.prod_attach b, ← s.prod_attach f]
  refine Finset.prod_hom_rel (s := s.attach) (f := fun i : s ↦ b i.val)
    (g := fun i : s ↦ f i.val)
    (r := fun d a ↦ d * ‖x‖ ≤ ‖a * x‖) (by simp) ?_
  intro i d a ih
  rw [mul_assoc, mul_assoc]
  exact (mul_le_mul_of_nonneg_left ih (hb i i.property)).trans (h i i.property _)

/-- Without the normalisation `‖1‖ = 1`, a product with a finite product of powers still
satisfies `‖b * ∏_{s ∈ S} (a s) ^ (e s)‖ ≤ ‖b‖ * ∏_{s ∈ S} ‖a s‖ ^ (e s)`, including empty `S`
and zero exponents. The product bounds `Finset.norm_prod_le` and `Finsupp.norm_prod_pow_le` assume
`NormOneClass`. -/
theorem _root_.Finset.norm_mul_prod_pow_le {ι R : Type*} [SeminormedCommRing R] (S : Finset ι)
    (a : ι → R) (e : ι → ℕ) (b : R) : ‖b * ∏ s ∈ S, a s ^ e s‖ ≤ ‖b‖ * ∏ s ∈ S, ‖a s‖ ^ e s := by
  classical
  induction S using Finset.induction_on generalizing b with
  | empty => simp
  | insert t S ht ih =>
    rw [Finset.prod_insert ht, Finset.prod_insert ht, ← mul_assoc, ← mul_assoc]
    exact (ih _).trans (by gcongr; exact norm_mul_pow_le _ _ _)

/-- A homomorphism from the free commutative monoid `J → ℕ` to a seminormed ring is bounded by `‖1‖`
times the product of the norms of the powers of the images of the generators. -/
theorem _root_.MonoidHom.norm_map_ofAdd_le {A J : Type*} [SeminormedRing A] [Fintype J]
    [DecidableEq J] (Φ : Multiplicative (J → ℕ) →* A) (m : J → ℕ) :
    ‖Φ (.ofAdd m)‖ ≤ ‖(1 : A)‖ * ∏ j, ‖Φ (.ofAdd (Pi.single j 1)) ^ m j‖ := by
  have key (s : Finset J) : ‖Φ (.ofAdd (∑ j ∈ s, Pi.single j (m j)))‖ ≤
      ‖(1 : A)‖ * ∏ j ∈ s, ‖Φ (.ofAdd (Pi.single j 1)) ^ m j‖ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have hsingle : Pi.single j (m j) = m j • (Pi.single j 1 : J → ℕ) := by
        ext; simp [Pi.single_apply]
      rw [Finset.sum_insert hj, Finset.prod_insert hj, ofAdd_add, hsingle, ofAdd_nsmul, map_mul,
        map_pow, mul_left_comm]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  have h := key Finset.univ
  rwa [Finset.univ_sum_single] at h

/-- Without the normalisation `‖1‖ = 1`, a multiplicative norm has `‖(1 : M)‖ = 0` or
`‖(1 : M)‖ = 1`, since `‖1‖ * ‖1‖ = ‖1‖`. -/
theorem norm_one_eq_zero_or_eq_one {M : Type*} [Norm M] [MulOneClass M] [NormMulClass M] :
    ‖(1 : M)‖ = 0 ∨ ‖(1 : M)‖ = 1 := by
  have hmul : ‖(1 : M)‖ * ‖(1 : M)‖ = ‖(1 : M)‖ := by simpa using (norm_mul (1 : M) 1).symm
  exact (eq_or_ne ‖(1 : M)‖ 0).imp_right fun h0 ↦ (mul_eq_right₀ h0).mp hmul

/-- Without the normalisation `‖1‖ = 1`, a multiplicative norm still satisfies `‖(1 : M)‖ ≤ 1`. -/
@[simp]
theorem norm_one_le_one {M : Type*} [Norm M] [MulOneClass M] [NormMulClass M] :
    ‖(1 : M)‖ ≤ 1 :=
  norm_one_eq_zero_or_eq_one.elim (fun h0 ↦ h0.trans_le zero_le_one) le_of_eq

/-- Under a multiplicative norm, a bound `‖x‖ ≤ 1` may be proved assuming `‖1‖ = 1`: otherwise
`‖1‖ = 0`, and then `‖x‖ = ‖x‖ ‖1‖ = 0`. -/
theorem norm_le_one_of_normOneClass {M : Type*} [Norm M] [MulOneClass M] [NormMulClass M] {x : M}
    (h : NormOneClass M → ‖x‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rcases norm_one_eq_zero_or_eq_one (M := M) with h₀ | h₁
  · rw [← mul_one x, norm_mul, h₀, mul_zero]
    exact zero_le_one
  · exact h ⟨h₁⟩

/-- Under a multiplicative norm, an equality `‖x‖ = ‖y‖` may be proved assuming `‖1‖ = 1`:
otherwise `‖1‖ = 0`, and then `‖x‖ = ‖x‖ ‖1‖ = 0` and likewise `‖y‖ = 0`. -/
theorem norm_eq_norm_of_normOneClass {M : Type*} [Norm M] [MulOneClass M] [NormMulClass M]
    {x y : M} (h : NormOneClass M → ‖x‖ = ‖y‖) : ‖x‖ = ‖y‖ := by
  rcases norm_one_eq_zero_or_eq_one (M := M) with h₀ | h₁
  · rw [← mul_one x, ← mul_one y, norm_mul, norm_mul, h₀, mul_zero, mul_zero]
  · exact h ⟨h₁⟩

/-- In a seminormed ring with multiplicative norm and `‖1‖ = 1`, a root of unity has norm one:
if `x ^ n = 1` with `n ≠ 0`, then `‖x‖ = 1`. -/
theorem norm_eq_one_of_pow_eq_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [NormMulClass R] {x : R} {n : ℕ} (h : x ^ n = 1) (hn : n ≠ 0) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, h, norm_one])

/-- If the norm is multiplicative, `1 < ‖a‖` and `0 < B ≤ ‖b‖`, then `B < ‖a * b‖`. -/
theorem lt_norm_mul_of_one_lt_norm_of_le_norm {M : Type*} [Norm M] [Mul M] [NormMulClass M]
    {a b : M} {B : ℝ} (hB : 0 < B) (ha : 1 < ‖a‖) (hb : B ≤ ‖b‖) : B < ‖a * b‖ := by
  rw [norm_mul]
  exact hb.trans_lt (lt_mul_of_one_lt_left (hB.trans_le hb) ha)

/-- In a seminormed ring with multiplicative norm and `‖1‖ = 1`, a root of `-1` has norm one:
if `x ^ n = -1` with `n ≠ 0`, then `‖x‖ = 1`. -/
theorem norm_eq_one_of_pow_eq_neg_one {R : Type*} [SeminormedRing R] [NormOneClass R]
    [NormMulClass R] {x : R} {n : ℕ} (h : x ^ n = -1) (hn : n ≠ 0) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).mp (by rw [← norm_pow, h, norm_neg, norm_one])

/-- Without the normalisation `‖1‖ = 1`, positive powers under a multiplicative norm satisfy
`‖x ^ (n + 1)‖ = ‖x‖ ^ (n + 1)`. -/
theorem norm_pow_succ {M : Type*} [Norm M] [Monoid M] [NormMulClass M] (x : M) (n : ℕ) :
    ‖x ^ (n + 1)‖ = ‖x‖ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ x (n + 1), norm_mul, ih, pow_succ ‖x‖ (n + 1)]

/-- Under a multiplicative norm, the powers of an element `c` with `0 < ‖c‖` and `‖c‖ ≠ 1` are
distinct: `c ^ m = c ^ n` if and only if `m = n`. -/
theorem pow_right_inj_of_norm_ne_one {M : Type*} [Norm M] [Monoid M] [NormMulClass M] {c : M}
    (h0 : 0 < ‖c‖) (h1 : ‖c‖ ≠ 1) {m n : ℕ} : c ^ m = c ^ n ↔ m = n := by
  have hone : ‖(1 : M)‖ = 1 := (mul_eq_left₀ h0.ne').1 (by rw [← norm_mul, mul_one])
  have hpow : ∀ k : ℕ, ‖c ^ k‖ = ‖c‖ ^ k
    | 0 => by rw [pow_zero, pow_zero, hone]
    | k + 1 => norm_pow_succ c k
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  exact (pow_right_inj₀ h0 h1).1 (by rw [← hpow, ← hpow, h])

/-- Under a multiplicative norm, an element `c` with `0 < ‖c‖` and `‖c‖ ≠ 1` satisfies `c ^ n = c`
if and only if `n = 1`. -/
theorem pow_eq_self_iff_of_norm_ne_one {M : Type*} [Norm M] [Monoid M] [NormMulClass M] {c : M}
    (h0 : 0 < ‖c‖) (h1 : ‖c‖ ≠ 1) {n : ℕ} : c ^ n = c ↔ n = 1 := by
  simpa using pow_right_inj_of_norm_ne_one h0 h1 (m := n) (n := 1)

/-- For a multiplicative norm and `n ≠ 0`, `‖qⁿ‖ < 1` exactly when `‖q‖ < 1`. -/
theorem norm_pow_lt_one_iff {R : Type*} [SeminormedRing R] [NormMulClass R] {q : R} {n : ℕ}
    (hn : n ≠ 0) : ‖q ^ n‖ < 1 ↔ ‖q‖ < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [norm_pow_succ]
  exact pow_lt_one_iff_of_nonneg (norm_nonneg q) hn

/-- For a multiplicative norm and elements `w` and `r` of norm at most one,
`‖w - 1‖ ≤ ‖(w - 1) a‖ + 2 ‖a - r‖ + 2 (1 - ‖r‖)` for every `a`. So `w - 1` is controlled by
`(w - 1) a` wherever `a` is close to some `r` of norm close to one. The normalisation `‖1‖ = 1` is
not needed, since a multiplicative norm has `‖1‖ ≤ 1` (`TauCeti.norm_one_le_one`). -/
theorem norm_sub_one_le_norm_sub_one_mul_add {R : Type*} [SeminormedRing R] [NormMulClass R]
    {w a r : R} (hw : ‖w‖ ≤ 1) (hr : ‖r‖ ≤ 1) :
    ‖w - 1‖ ≤ ‖(w - 1) * a‖ + 2 * ‖a - r‖ + 2 * (1 - ‖r‖) := by
  have hw₂ : ‖w - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add hw norm_one_le_one).trans_eq one_add_one_eq_two)
  have h₁ : ‖w - 1‖ * ‖r‖ ≤ ‖(w - 1) * a‖ + 2 * ‖a - r‖ := by
    calc ‖w - 1‖ * ‖r‖ = ‖(w - 1) * a - (w - 1) * (a - r)‖ := by
          rw [← norm_mul, ← mul_sub, sub_sub_cancel]
      _ ≤ ‖(w - 1) * a‖ + ‖w - 1‖ * ‖a - r‖ := by
          rw [← norm_mul]
          exact norm_sub_le _ _
      _ ≤ _ := by gcongr
  nlinarith [mul_nonneg (sub_nonneg.2 hw₂) (sub_nonneg.2 hr), norm_nonneg (w - 1)]

/-- Multiplying each factor on the right by a unit-ball element does not increase the
product of the factorwise norm bounds `B i`. -/
theorem _root_.Finset.norm_prod_mul_le_prod_of_norm_le_one {ι R : Type*} [SeminormedCommRing R]
    [NormOneClass R] (s : Finset ι) {a u : ι → R} {B : ι → ℝ}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ B i) (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) :
    ‖∏ i ∈ s, a i * u i‖ ≤ ∏ i ∈ s, B i :=
  (Finset.norm_prod_le s _).trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
    (norm_mul_le_of_norm_le_one_right (hu i hi) (a i)).trans (ha i hi))

/-- **A finite product of unit-ball elements lies in the unit ball**, over a seminormed
commutative ring with `‖1‖ = 1`. -/
theorem norm_prod_le_one {ι R : Type*} [SeminormedCommRing R] [NormOneClass R] {s : Finset ι}
    {b : ι → R} (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) : ‖∏ i ∈ s, b i‖ ≤ 1 :=
  (Finset.norm_prod_le s b).trans (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) hb)

/-- **A finite product over a nonempty set of unit-ball elements lies in the unit ball**, over a
seminormed commutative ring, without assuming `‖1‖ = 1`. For the empty product, which is `1`, see
`TauCeti.norm_prod_le_one`. -/
theorem norm_prod_le_one_of_nonempty {ι R : Type*} [SeminormedCommRing R] {s : Finset ι}
    (hs : s.Nonempty) {b : ι → R} (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) : ‖∏ i ∈ s, b i‖ ≤ 1 :=
  (Finset.norm_prod_le' s hs b).trans (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) hb)

/-- A point within distance `1` of `1` is not `0`. -/
theorem ne_zero_of_norm_sub_one_lt {R : Type*} [SeminormedRing R] [NormOneClass R] {z : R}
    (hz : ‖z - 1‖ < 1) : z ≠ 0 := by
  rintro rfl
  simp at hz

/-- An element of norm less than `1` is not `1`, that is, `1 - x ≠ 0`. -/
theorem one_sub_ne_zero_of_norm_lt_one {R : Type*} [SeminormedRing R] [NormOneClass R] {x : R}
    (hx : ‖x‖ < 1) : 1 - x ≠ 0 :=
  sub_ne_zero.2 fun h ↦ by simp [← h] at hx

/-- An element of norm less than `1` is not `1`, in the form `x - 1 ≠ 0`. -/
theorem sub_one_ne_zero_of_norm_lt_one {R : Type*} [SeminormedRing R] [NormOneClass R] {x : R}
    (hx : ‖x‖ < 1) : x - 1 ≠ 0 :=
  sub_ne_zero.2 fun h ↦ by simp [h] at hx

/-- For `‖q‖ ≤ 1` and `n ≠ 0`, `1 - qⁿ` has norm at least `1 - ‖q‖`. -/
theorem one_sub_norm_le_norm_one_sub_pow {R : Type*} [SeminormedRing R] [NormOneClass R] {q : R}
    (hq : ‖q‖ ≤ 1) {n : ℕ} (hn : n ≠ 0) : 1 - ‖q‖ ≤ ‖1 - q ^ n‖ := by
  have h := norm_sub_norm_le (1 : R) (q ^ n)
  have h' : ‖q ^ n‖ ≤ ‖q‖ :=
    (norm_pow_le' q (Nat.pos_of_ne_zero hn)).trans (pow_le_of_le_one (norm_nonneg q) hq hn)
  rw [norm_one] at h
  linarith

/-- For `‖q‖ < 1` and `n ≠ 0`, `qⁿ ≠ 1`, that is, `1 - qⁿ ≠ 0`. For integer powers in a normed
division ring with `‖q‖ ≠ 1`, see `TauCeti.one_sub_zpow_ne_zero`. -/
theorem one_sub_pow_ne_zero {R : Type*} [SeminormedRing R] [NormOneClass R] {q : R}
    (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) : 1 - q ^ n ≠ 0 :=
  one_sub_ne_zero_of_norm_lt_one (norm_pow_lt_one hq hn)

/-- If `f` tends to `0` along the cofinite filter in a seminormed commutative ring, then so do its
finite partial products `s ↦ ∏ i ∈ s, f i`. -/
theorem tendsto_finsetProd_cofinite_zero {ι R : Type*} [SeminormedCommRing R] {f : ι → R}
    (hf : Filter.Tendsto f Filter.cofinite (nhds 0)) :
    Filter.Tendsto (fun s : Finset ι ↦ ∏ i ∈ s, f i) Filter.cofinite (nhds 0) := by
  classical
  have hfin (δ : ℝ) (hδ : 0 < δ) : {i : ι | δ ≤ ‖f i‖}.Finite :=
    (Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp hf δ hδ)).subset fun i hi ↦ by
      simpa [dist_zero_right] using hi
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB := hfin 1 zero_lt_one
  set M := ∏ i ∈ hB.toFinset, max 1 ‖f i‖
  have hM1 : 1 ≤ M := Finset.one_le_prod₀ fun _ _ ↦ le_max_left 1 _
  have hC := hfin (min 1 (ε / M)) (lt_min zero_lt_one (div_pos hε (zero_lt_one.trans_le hM1)))
  refine (Finset.finite_toSet (insert ∅ hC.toFinset.powerset)).subset fun s hs ↦ ?_
  rw [Set.mem_compl_iff, Set.mem_ofPred_eq, dist_zero_right, not_lt] at hs
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_powerset]
  by_contra! h
  obtain ⟨j, hj, hjC⟩ := Finset.not_subset.mp h.2
  have hjlt : ‖f j‖ < ε / M :=
    (not_le.mp (hC.mem_toFinset.not.mp hjC)).trans_le (min_le_right _ _)
  have herase : ∏ i ∈ s.erase j, ‖f i‖ ≤ M := by
    rw [← Finset.prod_inter_mul_prod_sdiff (s.erase j) hB.toFinset]
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦
        le_of_not_ge (hB.mem_toFinset.not.mp (Finset.mem_sdiff.mp hi).2))).trans ?_
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ le_max_right 1 ‖f i‖).trans
      (Finset.prod_le_prod_of_subset_of_one_le₀ Finset.inter_subset_right
        (fun _ _ ↦ by positivity) fun _ _ _ ↦ le_max_left 1 _)
  have hprod : ‖∏ i ∈ s, f i‖ < ε := by
    calc ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, ‖f i‖ := Finset.norm_prod_le' s ⟨j, hj⟩ f
      _ = ‖f j‖ * ∏ i ∈ s.erase j, ‖f i‖ := (Finset.mul_prod_erase s _ hj).symm
      _ ≤ ‖f j‖ * M := mul_le_mul_of_nonneg_left herase (norm_nonneg _)
      _ < ε / M * M := mul_lt_mul_of_pos_right hjlt (zero_lt_one.trans_le hM1)
      _ = ε := div_mul_cancel₀ ε (zero_lt_one.trans_le hM1).ne'
  exact hs.not_gt hprod

/-- In a space with `Norm` whose nonzero norms are integer powers of `b > 1`, every element has
norm either at most `b ^ k` or at least `b ^ (k + 1)`, so the open interval `(b ^ k, b ^ (k + 1))`
contains no norms. -/
theorem norm_le_zpow_or_zpow_succ_le_of_disc {A : Type*} [Norm A] {b : ℝ} (hb : 1 < b)
    (hdisc : ∀ y : A, ‖y‖ ≠ 0 → ∃ m : ℤ, ‖y‖ = b ^ m) (k : ℤ) (y : A) :
    ‖y‖ ≤ b ^ k ∨ b ^ (k + 1) ≤ ‖y‖ := by
  rcases eq_or_ne ‖y‖ 0 with hy0 | hy0
  · exact Or.inl (hy0 ▸ (zpow_pos (zero_lt_one.trans hb) k).le)
  · obtain ⟨m, hm⟩ := hdisc y hy0
    rw [hm]
    rcases le_or_gt m k with hmk | hkm
    · exact Or.inl (zpow_le_zpow_right₀ hb.le hmk)
    · exact Or.inr (zpow_le_zpow_right₀ hb.le (by omega))

end TauCeti

namespace IsIdempotentElem

/-- An idempotent in a normed ring has norm at least `1` exactly when it is nonzero. -/
@[simp]
theorem one_le_norm_iff {R : Type*} [NonUnitalNormedRing R] {p : R} (hp : IsIdempotentElem p) :
    1 ≤ ‖p‖ ↔ p ≠ 0 := by
  refine ⟨fun h hp0 ↦ by norm_num [hp0] at h, fun hp0 ↦ ?_⟩
  exact (le_mul_iff_one_le_right (norm_pos_iff.mpr hp0)).mp <| by
    simpa only [hp.eq] using norm_mul_le p p

/-- An idempotent in a nonunital normed ring has norm strictly less than one exactly when it is
zero. -/
@[simp]
theorem norm_lt_one_iff {R : Type*} [NonUnitalNormedRing R] {e : R} (he : IsIdempotentElem e) :
    ‖e‖ < 1 ↔ e = 0 := by
  rw [← not_le, he.one_le_norm_iff, not_not]

/-- An idempotent in a normed ring is within norm distance `1` of `1` exactly when it is `1`,
since `1 - e` is an idempotent, of norm strictly less than `1` exactly when it is zero. -/
@[simp]
theorem norm_sub_one_lt_one_iff {R : Type*} [NormedRing R] {e : R} (he : IsIdempotentElem e) :
    ‖e - 1‖ < 1 ↔ e = 1 := by
  rw [norm_sub_rev, he.one_sub.norm_lt_one_iff, sub_eq_zero, eq_comm]

end IsIdempotentElem

namespace TauCeti

/-- **Distinct norms of the terms of a relative `π`-adic expansion.** In a seminormed ring with
multiplicative norm, let `0 < c`, `c ≠ 1` and `‖π‖ ^ (d * e) = c⁻¹`. If the coefficients `bᵢ`,
`i < e`, satisfy `‖bᵢ‖ ^ d ∈ c ^ ℤ`, then the terms `bᵢ πⁱ` have pairwise distinct norms: the
`d e`-th power of the norm of `bᵢ πⁱ` is `c⁻¹ ^ (e (-kᵢ) + i)` when `‖bᵢ‖ ^ d = c ^ kᵢ`, and these
exponents differ modulo `e`. -/
theorem pairwise_norm_mul_pow_ne {L : Type*} [SeminormedRing L] [NormMulClass L]
    [NormOneClass L] {c : ℝ} (hc0 : 0 < c) (hc : c ≠ 1) {π : L} {d e : ℕ}
    (hπ : ‖π‖ ^ (d * e) = c⁻¹) {b : ℕ → L} {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < e ∧ ∃ k : ℤ, ‖b i‖ ^ d = c ^ k) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖b i * π ^ i‖ ≠ ‖b j * π ^ j‖ := by
  have key (i : ℕ) (k : ℤ) (hk : ‖b i‖ ^ d = c ^ k) :
      ‖b i * π ^ i‖ ^ (d * e) = c⁻¹ ^ ((e : ℤ) * (-k) + i) := by
    have hπi : (‖π‖ ^ i) ^ (d * e) = c⁻¹ ^ i := by rw [pow_right_comm, hπ]
    rw [norm_mul, norm_pow, mul_pow, hπi, pow_mul, hk, ← zpow_natCast (c ^ k), ← zpow_mul,
      zpow_add₀ (inv_ne_zero hc0.ne'), zpow_natCast, inv_zpow',
      show -((e : ℤ) * -k) = k * e by ring]
  intro i hi j hj hij h
  obtain ⟨hie, ki, hki⟩ := hs i hi
  obtain ⟨hje, kj, hkj⟩ := hs j hj
  have h' := congrArg (· ^ (d * e)) h
  simp only [key i ki hki, key j kj hkj] at h'
  have h_mod := congrArg (· % (e : ℤ)) (zpow_right_injective₀ (inv_pos.mpr hc0)
    (inv_ne_one.mpr hc) h')
  simp only [Int.mul_add_emod_self_left] at h_mod
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hie),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hje)] at h_mod
  exact hij (by exact_mod_cast h_mod)

end TauCeti

end

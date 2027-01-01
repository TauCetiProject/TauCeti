/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Sums in modules: summation by parts, centring at a weighted mean, and character sums

Mathlib's `Finset.sum_range_by_parts'` differences the module factor in `∑ i ∈ range n, f i • g i`.
Arithmetic sums over `Icc 1 (m + 1)` index their partial sums from `1` rather than `0`; reindexing
`range (m + 1)` along `i ↦ 1 + i` transfers `Finset.sum_range_by_parts'` directly to
`Icc 1 (m + 1)`. Iterating on `Icc 1 (m + 2)` — optionally after subtracting a constant shift `μ`
from the first partial sums so that zero-mean periodic sequences retain bounded iterated partial
sums — expresses `∑ i ∈ Icc 1 (m + 2), f i • g i` in terms of the second forward differences of `g`.

## Main results

* `Finset.sum_Icc_succ_by_parts'`: summation by parts on `Icc 1 (m + 1)`, differencing the module
  factor `g` against the partial sums `i ↦ ∑ j ∈ Icc 1 i, f j`.
* `Finset.sum_Icc_add_two_by_parts'_sub` and `Finset.sum_Icc_add_two_by_parts'`: second-order
  summation by parts on `Icc 1 (m + 2)` with and without a constant shift `μ` subtracted from the
  first partial sums.
* `Finset.sum_range_nsmul_by_parts`: summation by parts on `range n` for decreasing natural
  coefficients, in a commutative monoid, with the multiplicative form
  `Finset.prod_range_pow_by_parts`.
* `Finset.sum_range_one_sub_div_smul_sub`: summation by parts with the Cesàro weights `1 - t / n`.
* `Finset.sum_range_add_one_nsmul_sub_add_two`: summation by parts for the differences
  `f i - f (i + 2)` with the weights `i + 1`.
* `TauCeti.sum_smul_sub_sum_smul`: weights summing to one centre points at their weighted mean,
  `∑ j, p_j • (x_j - ∑ l, p_l • x_l) = 0`.
* `TauCeti.sum_smul_sub_eq_sum_erase`: for weights summing to one, the weighted sum minus a point
  `x_i` is `∑ j ≠ i, p_j • (x_j - x_i)`.
* `TauCeti.sum_mul_map_sub_smul_sub_sum_smul`: in the sum
  `∑ j, (p_j f(x_j - c)) • (x_j - μ)` with `μ = ∑ l, p_l • x_l` and `f` linear, the centre `c`
  can be replaced by `μ`.
* `MonoidHom.sum_map_smul_sum_smul_mul_right`: replacing `f` in a character sum `∑ g, χ g • f g`
  over a finite group by a weighted sum of its right translates multiplies the character sum by a
  scalar.
-/

public section

namespace Finset

/-- **Summation by parts** on `Icc 1 (m + 1)`, differencing the second (module) factor against the
partial sums `∑ j ∈ Icc 1 i, f j`: the `Icc 1`-indexed counterpart of
`Finset.sum_range_by_parts'`. -/
theorem sum_Icc_succ_by_parts' {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : ℕ → R) (g : ℕ → M) (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 1), f i • g i =
      (∑ j ∈ Icc 1 (m + 1), f j) • g (m + 1) -
        ∑ i ∈ Icc 1 m, (∑ j ∈ Icc 1 i, f j) • (g (i + 1) - g i) := by
  simp_rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simpa only [Nat.add_sub_cancel, Nat.add_comm 1, Nat.add_assoc] using
    sum_range_by_parts' (fun i ↦ f (1 + i)) (fun i ↦ g (1 + i)) (m + 1)

/-- **Shifted second-order summation by parts** on `Icc 1 (m + 2)`, expressing
`∑ i ∈ Icc 1 (m + 2), f i • g i` in terms of the second forward differences of `g` and the partial
sums `i ↦ ∑ j ∈ Icc 1 i, ((∑ k ∈ Icc 1 j, f k) - μ)` of the `μ`-shifted first partial sums of
`f`. -/
theorem sum_Icc_add_two_by_parts'_sub {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : ℕ → R) (g : ℕ → M) (μ : R) (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 2), f i • g i =
      (∑ j ∈ Icc 1 (m + 2), f j) • g (m + 2) - μ • (g (m + 2) - g 1) -
        (∑ j ∈ Icc 1 (m + 1), ((∑ k ∈ Icc 1 j, f k) - μ)) • (g (m + 2) - g (m + 1)) +
        ∑ i ∈ Icc 1 m,
          (∑ j ∈ Icc 1 i, ((∑ k ∈ Icc 1 j, f k) - μ)) •
            ((g (i + 2) - g (i + 1)) - (g (i + 1) - g i)) := by
  have hsbp1 := sum_Icc_succ_by_parts' f g (m + 1)
  have hsplit : ∑ i ∈ Icc 1 (m + 1), (∑ k ∈ Icc 1 i, f k) • (g (i + 1) - g i) =
      ∑ i ∈ Icc 1 (m + 1), ((∑ k ∈ Icc 1 i, f k) - μ) • (g (i + 1) - g i) +
        μ • (g (m + 2) - g 1) := by
    have h_eq (i : ℕ) : (∑ k ∈ Icc 1 i, f k) • (g (i + 1) - g i) =
        ((∑ k ∈ Icc 1 i, f k) - μ) • (g (i + 1) - g i) + μ • (g (i + 1) - g i) := by
      rw [← add_smul, sub_add_cancel]
    simp_rw [h_eq, sum_add_distrib, ← smul_sum, sum_Icc_sub (Nat.le_add_left 1 m) g]
  have hsbp2 := sum_Icc_succ_by_parts'
    (fun j ↦ (∑ k ∈ Icc 1 j, f k) - μ) (fun i ↦ g (i + 1) - g i) m
  rw [hsbp1, hsplit, hsbp2]
  abel

/-- **Second-order summation by parts** on `Icc 1 (m + 2)`, differencing the module factor `g`
twice against the iterated partial sums `i ↦ ∑ j ∈ Icc 1 i, ∑ k ∈ Icc 1 j, f k`. -/
theorem sum_Icc_add_two_by_parts' {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (f : ℕ → R) (g : ℕ → M) (m : ℕ) :
    ∑ i ∈ Icc 1 (m + 2), f i • g i =
      (∑ j ∈ Icc 1 (m + 2), f j) • g (m + 2) -
        (∑ j ∈ Icc 1 (m + 1), ∑ k ∈ Icc 1 j, f k) • (g (m + 2) - g (m + 1)) +
        ∑ i ∈ Icc 1 m,
          (∑ j ∈ Icc 1 i, ∑ k ∈ Icc 1 j, f k) •
            ((g (i + 2) - g (i + 1)) - (g (i + 1) - g i)) := by
  simpa using sum_Icc_add_two_by_parts'_sub f g 0 m

/-- **Products of powers by parts**, for decreasing exponents: the product of the `g i ^ f i` in
terms of the partial products of `g`, with the differences `f i - f (i + 1)` as exponents. -/
@[to_additive /-- **Summation by parts**, for decreasing natural coefficients: the sum of the
`f i • g i` in terms of the partial sums of `g`, with coefficients `f i - f (i + 1)`. -/]
theorem prod_range_pow_by_parts {M : Type*} [CommMonoid M] {f : ℕ → ℕ} {n : ℕ}
    (hf : ∀ i < n, f (i + 1) ≤ f i) (g : ℕ → M) :
    ∏ i ∈ range n, g i ^ f i =
      (∏ i ∈ range n, (∏ j ∈ range (i + 1), g j) ^ (f i - f (i + 1))) *
        (∏ j ∈ range n, g j) ^ f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih fun i hi ↦ hf i (hi.trans n.lt_succ_self), prod_range_succ _ n,
      mul_assoc, mul_assoc, ← mul_pow, ← prod_range_succ, ← pow_add,
      Nat.sub_add_cancel (hf n n.lt_succ_self)]

/-- **Summation by parts for a Cesàro mean.** If `n ≠ 0` in `K`,
`∑_{t < n} (1 - t / n) • (Q t - Q (t + 1)) = Q 0 - n⁻¹ • ∑_{t < n} Q (t + 1)`. -/
theorem sum_range_one_sub_div_smul_sub {K M : Type*} [DivisionRing K] [AddCommGroup M]
    [Module K M] (Q : ℕ → M) {n : ℕ} (hn : (n : K) ≠ 0) :
    ∑ t ∈ range n, (1 - (t : K) / n) • (Q t - Q (t + 1)) =
      Q 0 - (n : K)⁻¹ • ∑ t ∈ range n, Q (t + 1) := by
  have h (m : ℕ) : ∑ t ∈ range m, (1 - (t : K) / n) • (Q t - Q (t + 1)) =
      Q 0 - (1 - (m : K) / n) • Q m - (n : K)⁻¹ • ∑ t ∈ range m, Q (t + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, sum_range_succ, Nat.cast_succ, add_div, one_div]
      simp only [sub_smul, add_smul, smul_sub, smul_add, one_smul]
      abel
  rw [h n, div_self hn, sub_self, zero_smul, sub_zero]

/-- **Summation by parts for differences at distance two.** Weighting `f i - f (i + 2)` by `i + 1`
gives `2 • ∑_{i < n} f i - f 0` up to terms at `n` and `n + 1`. -/
theorem sum_range_add_one_nsmul_sub_add_two {M : Type*} [AddCommGroup M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ range n, (i + 1) • (f i - f (i + 2)) =
      2 • ∑ i ∈ range n, f i - f 0 + f n - n • (f n + f (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    module

end Finset

namespace TauCeti

variable {ι R M : Type*} [Fintype ι] [AddCommGroup M]

/-- Weights summing to one centre points at their weighted mean:
`∑ j, p_j • (x_j - ∑ l, p_l • x_l) = 0`. -/
theorem sum_smul_sub_sum_smul [Semiring R] [Module R M] {p : ι → R} (hp : ∑ j, p j = 1)
    (x : ι → M) :
    ∑ j, p j • (x j - ∑ l, p l • x l) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul, sub_self]

/-- For weights summing to one, the weighted sum of points `x j` minus a point `x i` is the
weighted sum of the differences `x j - x i` over the indices `j ≠ i`. -/
theorem sum_smul_sub_eq_sum_erase [Semiring R] [Module R M] [DecidableEq ι] {p : ι → R}
    (hp : ∑ j, p j = 1) (x : ι → M) (i : ι) :
    ∑ j, p j • x j - x i = ∑ j ∈ Finset.univ.erase i, p j • (x j - x i) := by
  rw [Finset.sum_erase _ (by rw [sub_self, smul_zero])]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul]

/-- For weights summing to one and a linear form `f`, the centre `c` in
`∑ j, (p_j f(x_j - c)) • (x_j - μ)` can be replaced by the weighted mean
`μ = ∑ l, p_l • x_l`: the difference `f(μ - c) • ∑ j, p_j • (x_j - μ)` vanishes. -/
theorem sum_mul_map_sub_smul_sub_sum_smul [CommSemiring R] [Module R M] {p : ι → R}
    (hp : ∑ j, p j = 1) (x : ι → M) (f : M →ₗ[R] R) (c : M) :
    ∑ j, (p j * f (x j - c)) • (x j - ∑ l, p l • x l) =
      ∑ j, (p j * f (x j - ∑ l, p l • x l)) • (x j - ∑ l, p l • x l) := by
  have h (j : ι) : (p j * f (x j - c)) • (x j - ∑ l, p l • x l) =
      (p j * f (x j - ∑ l, p l • x l)) • (x j - ∑ l, p l • x l) +
        f (∑ l, p l • x l - c) • (p j • (x j - ∑ l, p l • x l)) := by
    rw [smul_smul, ← add_smul, ← mul_comm (p j), ← mul_add, ← map_add, sub_add_sub_cancel]
  simp only [h, Finset.sum_add_distrib, ← Finset.smul_sum, sum_smul_sub_sum_smul hp, smul_zero,
    add_zero]

/-- For a multiplicative character `χ` of a finite group `G`, replacing `f` in the character sum
`∑ g, χ g • f g` by the weighted sum `∑ i ∈ s, w i • f (g * e i)` of its right translates multiplies
the sum by `∑ i ∈ s, χ (e i)⁻¹ * w i`, if that scalar commutes with the values of `χ`. This is
automatic when `R` is commutative. -/
theorem _root_.MonoidHom.sum_map_smul_sum_smul_mul_right {ι G R M : Type*} [Group G] [Fintype G]
    [Semiring R] [AddCommMonoid M] [Module R M] (χ : G →* R) (s : Finset ι) (e : ι → G)
    (w : ι → R) (f : G → M) (h : ∀ g, Commute (χ g) (∑ i ∈ s, χ (e i)⁻¹ * w i)) :
    ∑ g, χ g • ∑ i ∈ s, w i • f (g * e i) =
      (∑ i ∈ s, χ (e i)⁻¹ * w i) • ∑ g, χ g • f g := by
  -- Substitute `g ↦ g * (e i)⁻¹` in the term of each `i`, then collect the scalars.
  have h_term (i : ι) : ∑ g, χ g • w i • f (g * e i) = ∑ g, (χ g * (χ (e i)⁻¹ * w i)) • f g :=
    Fintype.sum_equiv (Equiv.mulRight (e i)) _ _ fun g ↦ by
      rw [Equiv.coe_mulRight, smul_smul, ← mul_assoc, ← map_mul, mul_inv_cancel_right]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ h_term i, Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, (h _).eq, mul_smul]

end TauCeti

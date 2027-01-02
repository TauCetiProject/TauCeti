/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Compactness

/-!
# Polynomial interpolation on word balls

`PolynomialWordPaths` bounds the degree of the coordinates of products of equal powers.
`WordInterpolation` asks for a path to each word with a common degree bound and a linear
bound on the lengths of its samples. Under this second condition, a bound on the coordinates
on a large word ball gives a uniform oscillation estimate on a smaller word ball.
-/

public section

open Set
open scoped Pointwise

open TauCeti.Polynomial

namespace TauCeti

variable {G J : Type*} [Group G] {U : Subgroup G} {B : Set U} {q : G → J → ℝ}

/-- Products of `k` powers with a common exponent admit polynomial coordinates.
The bound is uniform over all choices of factors and right translates. -/
def PolynomialWordPaths (U : Subgroup G) (q : G → J → ℝ) : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ (x : Fin k → U) (g : G),
    ∃ P : ℝ → J → ℝ, IsPolynomialPath d P ∧ ∀ n : ℕ,
      P n = q ((List.ofFn fun i ↦ x i ^ n).prod.val * g)

theorem polynomialWordPaths_iff :
    PolynomialWordPaths U q ↔ ∀ k : ℕ, ∃ d : ℕ, ∀ (x : Fin k → U) (g : G),
      ∃ P : ℝ → J → ℝ, IsPolynomialPath d P ∧ ∀ n : ℕ,
        P n = q ((List.ofFn fun i ↦ x i ^ n).prod.val * g) :=
  Iff.rfl

/-- For `n > 0`, `u ∈ B ^ n` and any right translate `g`, a polynomial path of degree
at most `d` goes from `q g` at time zero to `q (u.val * g)` at time `n`.
At each natural time `j`, its value is `q (w.val * g)` for some `w ∈ B ^ (c * j)`. -/
def WordInterpolation (B : Set U) (q : G → J → ℝ) (c d : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u ∈ B ^ n, ∀ g : G, ∃ P : ℝ → J → ℝ,
    IsPolynomialPath d P ∧ P 0 = q g ∧ P n = q (u.val * g) ∧
    ∀ j : ℕ, ∃ w ∈ B ^ (c * j), P j = q (w.val * g)

theorem wordInterpolation_iff {c d : ℕ} :
    WordInterpolation B q c d ↔
      ∀ n : ℕ, 0 < n → ∀ u ∈ B ^ n, ∀ g : G, ∃ P : ℝ → J → ℝ,
        IsPolynomialPath d P ∧ P 0 = q g ∧ P n = q (u.val * g) ∧
        ∀ j : ℕ, ∃ w ∈ B ^ (c * j), P j = q (w.val * g) :=
  Iff.rfl

variable [Fintype J] {c d : ℕ}

/-- For bounded `K` and positive `ε`, one positive integer `L` works for all `n > 0`
and all `g`. If `q` maps `B ^ (L * n) * g` into `K`, then `q (u * g)` is within `ε` of
`q g` for every `u ∈ B ^ n`. -/
theorem WordInterpolation.exists_oscillation_bound
    (h : WordInterpolation B q c d) (h1 : 1 ∈ B)
    {K : Set (J → ℝ)} (hk : Bornology.IsBounded K) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ n : ℕ, 0 < n → ∀ g : G,
      (∀ v ∈ B ^ (L * n), q (v.val * g) ∈ K) → ∀ u ∈ B ^ n, dist (q (u.val * g)) (q g) < ε := by
  obtain ⟨N, hn, hN⟩ := exists_pos_nat_dist_inv_lt_of_isPolynomialPath d hk hε
  refine ⟨c * N * d + 1, Nat.succ_pos _, fun n hpos g hg u hu ↦ ?_⟩
  obtain ⟨P, hp, h0, he, hj⟩ := wordInterpolation_iff.mp h n hpos u hu g
  have hs (j : ℕ) (hj' : j ≤ d) : P (((n * N : ℕ) : ℝ) * j) ∈ K := by
    rw [← Nat.cast_mul]
    obtain ⟨v, hv, hval⟩ := hj (n * N * j)
    rw [hval]
    apply hg
    apply pow_subset_pow_right h1 _ hv
    calc
      c * (n * N * j) = c * N * j * n := by ac_rfl
      _ ≤ (c * N * d + 1) * n := Nat.mul_le_mul_right _
        (Nat.le_succ_of_le (Nat.mul_le_mul_left _ hj'))
  have hdist := hN _ (hp.rescale (n * N : ℕ)) hs
  simpa only [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hn.ne'),
    mul_one, mul_zero, h0, he] using hdist

end TauCeti

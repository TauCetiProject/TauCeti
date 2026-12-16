/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Analysis.Polynomial.Irreducible.Complex
import TauCeti.Analysis.Polynomial.Rouche

/-!
# Brauer's irreducibility criterion

Let `n ≥ 1` and `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1`. Brauer's theorem says that
`f = Xⁿ - c₁Xⁿ⁻¹ - ⋯ - cₙ` has exactly one complex root, counted with multiplicity, in the region
`‖z‖ ≥ 1`. For integer `cᵢ` the polynomial is monic with constant coefficient `-cₙ ≠ 0`, so it is
irreducible in `ℤ[X]`, by
`Polynomial.Monic.irreducible_of_card_filter_complex_roots_one_le_norm_eq_one`.

For real `cᵢ` it suffices that `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 0` and `c₁ ≥ 1`: if `cₙ = 0` then `f` is `X`
times the polynomial for `c₁, …, cₙ₋₁`, and the root `0` it gains does not count. So below
`cₙ > 0`.

The root count for `n ≥ 2` multiplies `f` by `z - 1`. Writing `bᵢ = cᵢ - cᵢ₊₁ ≥ 0`,
`(z - 1) f(z) = -(1 + c₁) zⁿ + zⁿ⁺¹ + E(z)` with `E(z) = b₁zⁿ⁻¹ + ⋯ + bₙ₋₁z + cₙ`, so that
`‖E(z)‖ ≤ (c₁ - cₙ)‖z‖ⁿ⁻¹ + cₙ` for `‖z‖ ≥ 1`.

* *Counting.* On a circle `‖z‖ = R` with `1 < R` and `R(R - 1) < cₙ` the term `(1 + c₁)zⁿ`
  dominates, by `Rⁿ⁻²(R - 1)(c₁R + cₙ - R²) + cₙ(Rⁿ⁻² - 1) > 0` (as `c₁ ≥ 1`, the middle factor
  is at least `cₙ - R(R - 1)`), so by Rouché's theorem `(z - 1) f` has `n` roots in `‖z‖ < R`.
  Taking `R` below the modulus of every root outside the closed unit disc, `f` has `n - 1` roots
  in `‖z‖ ≤ 1`.
* *The unit circle.* At a root `w` with `‖w‖ = 1`, `(1 + c₁)wⁿ = wⁿ⁺¹ + E(w)` with
  `‖E(w)‖ ≤ c₁`, so the triangle inequality is an equality and `E(w)` is a nonnegative multiple
  of `wⁿ⁺¹`. Then `wⁿ⁺¹ = wⁿ`, so `w = 1`, while `f(1) = 1 - c₁ - ⋯ - cₙ < 0`.

## Main statements

* `TauCeti.card_outer_roots_brauer`: for real `c₁ ≥ ⋯ ≥ cₙ ≥ 0` with `c₁ ≥ 1`, the polynomial
  `Xⁿ - c₁Xⁿ⁻¹ - ⋯ - cₙ` has exactly one complex root with `‖z‖ ≥ 1`, counted with multiplicity.
* `TauCeti.irreducible_of_brauer`: **Brauer's criterion**, for integers `c₁ ≥ ⋯ ≥ cₙ ≥ 1` the
  polynomial `Xⁿ - c₁Xⁿ⁻¹ - ⋯ - cₙ` is irreducible in `ℤ[X]`.

## References

* A. Brauer, *On algebraic equations with all but one root in the interior of the unit circle*,
  Math. Nachr. 4 (1951), 250–257.
* V. V. Prasolov, *Polynomials*, Algorithms and Computation in Mathematics 11, Springer, 2004,
  Theorem 2.2.6, p. 57.
-/

public section

open Polynomial Metric Filter Topology

namespace TauCeti

/-- The remainder `E(z) = (1 - z)(d₀ + d₁z + ⋯ + dₙ₋₁zⁿ⁻¹) + dₙ₋₁zⁿ`, which equals
`d₀ + (d₁ - d₀)z + ⋯ + (dₙ₋₁ - dₙ₋₂)zⁿ⁻¹`, is bounded by `d₀ + (dₙ₋₁ - d₀)‖z‖ⁿ⁻¹` for an
increasing nonnegative sequence `d` and `‖z‖ ≥ 1`. -/
private theorem norm_one_sub_mul_sum_add_le {d : ℕ → ℝ} {n : ℕ}
    (hd : MonotoneOn d (Set.Iio n)) (hd0 : 0 ≤ d 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(1 - z) * ∑ j ∈ Finset.range n, (d j : ℂ) * z ^ j + d (n - 1) * z ^ n‖ ≤
      d 0 + (d (n - 1) - d 0) * ‖z‖ ^ (n - 1) := by
  induction n with
  | zero => simp [abs_of_nonneg hd0]
  | succ n ih =>
    have hmono : d (n - 1) ≤ d n := hd (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega))
      (by omega)
    have h0 : d 0 ≤ d (n - 1) := hd (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega))
      (by omega)
    have hpow : ‖z‖ ^ (n - 1) ≤ ‖z‖ ^ n := pow_le_pow_right₀ hz (by omega)
    have ih := ih (hd.mono (Set.Iio_subset_Iio (Nat.le_succ n)))
    have h : (1 - z) * ∑ j ∈ Finset.range (n + 1), (d j : ℂ) * z ^ j + d (n + 1 - 1) * z ^ (n + 1)
        = ((1 - z) * ∑ j ∈ Finset.range n, (d j : ℂ) * z ^ j + d (n - 1) * z ^ n) +
          ((d n - d (n - 1) : ℝ) : ℂ) * z ^ n := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel]
      push_cast
      ring
    rw [h, Nat.add_sub_cancel]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 hmono), norm_pow]
    nlinarith [mul_le_mul_of_nonneg_left hpow (sub_nonneg.2 h0)]

/-- Brauer's identity `(z - 1)(zⁿ - d₀ - d₁z - ⋯ - dₙ₋₁zⁿ⁻¹) + (1 + dₙ₋₁)zⁿ = zⁿ⁺¹ + E(z)`, with
`E(z) = (1 - z)(d₀ + ⋯ + dₙ₋₁zⁿ⁻¹) + dₙ₋₁zⁿ`. -/
private theorem sub_one_mul_eval_add (d : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    (z - 1) * (X ^ n - ∑ j ∈ Finset.range n, C (d j : ℂ) * X ^ j).eval z +
        (1 + d (n - 1)) * z ^ n =
      z ^ (n + 1) + ((1 - z) * ∑ j ∈ Finset.range n, (d j : ℂ) * z ^ j + d (n - 1) * z ^ n) := by
  simp only [eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  ring

/-- For `n ≥ 2` and `0 < d₀ ≤ d₁ ≤ ⋯ ≤ dₙ₋₁` with `1 ≤ dₙ₋₁`, the polynomial
`zⁿ - d₀ - d₁z - ⋯ - dₙ₋₁zⁿ⁻¹` has no root on the unit circle. -/
private theorem eval_ne_zero_of_norm_eq_one {d : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hd : MonotoneOn d (Set.Iio n)) (hd0 : 0 < d 0) (hd1 : 1 ≤ d (n - 1)) {w : ℂ}
    (hw : ‖w‖ = 1) :
    (X ^ n - ∑ j ∈ Finset.range n, C (d j : ℂ) * X ^ j).eval w ≠ 0 := by
  intro hroot
  have hid := sub_one_mul_eval_add d n w
  rw [hroot, mul_zero, zero_add] at hid
  set E := (1 - w) * ∑ j ∈ Finset.range n, (d j : ℂ) * w ^ j + d (n - 1) * w ^ n
  have hE : ‖E‖ ≤ d (n - 1) := by
    have := norm_one_sub_mul_sum_add_le (n := n) hd hd0.le hw.ge
    rwa [hw, one_pow, mul_one, add_sub_cancel] at this
  have hx : ‖w ^ (n + 1)‖ = 1 := by rw [norm_pow, hw, one_pow]
  have hsum : ‖w ^ (n + 1) + E‖ = 1 + d (n - 1) := by
    have h0 : 0 ≤ 1 + d (n - 1) := by linarith
    rw [← hid, norm_mul, norm_pow, hw, one_pow, mul_one]
    exact_mod_cast Complex.norm_of_nonneg h0
  -- The triangle inequality `‖wⁿ⁺¹ + E‖ ≤ ‖wⁿ⁺¹‖ + ‖E‖` is an equality.
  have hE' : ‖E‖ = d (n - 1) := by
    have := norm_add_le (w ^ (n + 1)) E
    linarith
  have hray : SameRay ℝ (w ^ (n + 1)) E := by
    rw [sameRay_iff_norm_add, hsum, hx, hE']
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  obtain ⟨r, hr, hrE⟩ := hray.exists_nonneg_left (pow_ne_zero _ hw0)
  have hrd : r = d (n - 1) := by
    rw [← hE', ← hrE, norm_smul, hx, mul_one, Real.norm_of_nonneg hr]
  -- Hence `(1 + dₙ₋₁) wⁿ = (1 + dₙ₋₁) wⁿ⁺¹`, so `w = 1`.
  have hpos' : (0 : ℝ) < 1 + d (n - 1) := by linarith
  have hpos : (1 + d (n - 1) : ℂ) ≠ 0 := by exact_mod_cast hpos'.ne'
  have hw1 : w = 1 := by
    rw [← hrE, hrd, Complex.real_smul] at hid
    have h : (1 + (d (n - 1) : ℂ)) * w ^ n * (w - 1) = 0 := by
      linear_combination -hid
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h (mul_ne_zero hpos (pow_ne_zero _ hw0))
    · exact sub_eq_zero.1 h
  -- But `f(1) = 1 - d₀ - ⋯ - dₙ₋₁ < 0`.
  subst hw1
  have hsum1 : d 0 + d (n - 1) ≤ ∑ j ∈ Finset.range n, d j :=
    Finset.add_le_sum (fun j hj ↦ hd0.le.trans
      (hd (Set.mem_Iio.2 (by omega)) (by simpa using hj) (Nat.zero_le j)))
      (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) (by omega)
  have h1 : ((1 - ∑ j ∈ Finset.range n, d j : ℝ) : ℂ) = 0 := by
    rw [← hroot]
    simp [eval_finsetSum]
  have : (1 : ℝ) - ∑ j ∈ Finset.range n, d j = 0 := by exact_mod_cast h1
  linarith

/-- The comparison of Rouché's theorem: for `1 ≤ c₁`, `1 < R` and `R(R - 1) < cₙ`,
`Rⁿ⁺¹ + cₙ + (c₁ - cₙ)Rⁿ⁻¹ < (1 + c₁)Rⁿ`, where `n = m + 2`. -/
private theorem pow_add_add_lt {a b R : ℝ} (m : ℕ) (ha : 1 ≤ a) (hR1 : 1 < R)
    (hR : R * (R - 1) < b) :
    R ^ (m + 3) + (b + (a - b) * R ^ (m + 1)) < (1 + a) * R ^ (m + 2) := by
  have ht : 1 ≤ R ^ m := one_le_pow₀ hR1.le
  have hb : 0 ≤ b := by nlinarith
  have hq : 0 < a * R + b - R ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : (0 : ℝ) ≤ R)]
  have key : (1 + a) * R ^ (m + 2) - (R ^ (m + 3) + (b + (a - b) * R ^ (m + 1))) =
      R ^ m * (R - 1) * (a * R + b - R ^ 2) + b * (R ^ m - 1) := by
    ring
  have h1 : 0 < R ^ m * (R - 1) * (a * R + b - R ^ 2) :=
    mul_pos (mul_pos (by positivity) (by linarith)) hq
  have h2 : 0 ≤ b * (R ^ m - 1) := mul_nonneg hb (by linarith)
  linarith

/-- For `0 < b` there is a radius `R > 1` with `R(R - 1) < b` below the modulus of every root of
`p` outside the closed unit disc. -/
private theorem exists_radius (p : ℂ[X]) {b : ℝ} (hb : 0 < b) :
    ∃ R : ℝ, 1 < R ∧ R * (R - 1) < b ∧ ∀ w ∈ p.roots, 1 < ‖w‖ → R < ‖w‖ := by
  have h1 : ∀ᶠ R in 𝓝[>] (1 : ℝ), 1 < R := self_mem_nhdsWithin
  have h2 : ∀ᶠ R in 𝓝[>] (1 : ℝ), R * (R - 1) < b := by
    have hc : Continuous fun R : ℝ ↦ R * (R - 1) := by fun_prop
    have hcont : Tendsto (fun R : ℝ ↦ R * (R - 1)) (𝓝 1) (𝓝 0) := hc.tendsto' 1 0 (by norm_num)
    exact nhdsWithin_le_nhds (hcont.eventually (eventually_lt_nhds hb))
  have h3 : ∀ᶠ R in 𝓝[>] (1 : ℝ), ∀ w ∈ p.roots.toFinset, 1 < ‖w‖ → R < ‖w‖ := by
    rw [eventually_all_finset]
    intro w _
    by_cases hw : 1 < ‖w‖
    · exact ((eventually_lt_nhds hw).filter_mono nhdsWithin_le_nhds).mono fun R hR _ ↦ hR
    · exact Eventually.of_forall fun R h ↦ absurd h hw
  obtain ⟨R, ⟨hR1, hR2⟩, hR3⟩ := ((h1.and h2).and h3).exists
  exact ⟨R, hR1, hR2, fun w hw ↦ hR3 w (Multiset.mem_toFinset.2 hw)⟩

open scoped Classical in
/-- Brauer's root count for increasing coefficients: for `n ≥ 2` and `d₀ ≤ ⋯ ≤ dₙ₋₁` with
`1 ≤ dₙ₋₁`, the polynomial `Xⁿ - d₀ - d₁X - ⋯ - dₙ₋₁Xⁿ⁻¹` has exactly `n - 1` roots, with
multiplicity, in the open disc of radius `R`, for `1 < R` with `R(R - 1) < d₀` (which forces
`d₀ > 0`). -/
private theorem card_filter_roots_mem_ball {d : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hd : MonotoneOn d (Set.Iio n)) (hd1 : 1 ≤ d (n - 1)) {R : ℝ} (hR1 : 1 < R)
    (hR : R * (R - 1) < d 0) :
    ((X ^ n - ∑ j ∈ Finset.range n, C (d j : ℂ) * X ^ j).roots.filter
      (· ∈ ball (0 : ℂ) R)).card + 1 = n := by
  set P := X ^ n - ∑ j ∈ Finset.range n, C (d j : ℂ) * X ^ j with hP
  have hd0 : 0 < d 0 := by nlinarith
  -- Compare `(X - 1) P` with its dominant term `-(1 + dₙ₋₁) Xⁿ` on the circle of radius `R`.
  set p₀ : ℂ[X] := C (-(1 + (d (n - 1) : ℂ))) * X ^ n
  set q₀ : ℂ[X] := X ^ (n + 1) +
    ((1 - X) * ∑ j ∈ Finset.range n, C (d j : ℂ) * X ^ j + C (d (n - 1) : ℂ) * X ^ n)
  have hpq : p₀ + q₀ = (X - C 1) * P := by
    simp only [p₀, q₀, hP, map_neg, map_add, map_one]
    ring
  have hdom : ∀ z ∈ sphere (0 : ℂ) R, ‖q₀.eval z‖ < ‖p₀.eval z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hE := norm_one_sub_mul_sum_add_le (n := n) hd hd0.le
      (hz ▸ hR1.le : 1 ≤ ‖z‖)
    have hq₀ : q₀.eval z = z ^ (n + 1) +
        ((1 - z) * ∑ j ∈ Finset.range n, (d j : ℂ) * z ^ j + d (n - 1) * z ^ n) := by
      simp [q₀, eval_finsetSum]
    have hp₀ : ‖p₀.eval z‖ = (1 + d (n - 1)) * R ^ n := by
      have h0 : 0 ≤ 1 + d (n - 1) := by linarith
      simp only [p₀, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_neg, norm_pow, hz]
      exact_mod_cast congrArg (· * R ^ n) (Complex.norm_of_nonneg h0)
    rw [hq₀, hp₀]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_pow, hz]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : m + 2 - 1 = m + 1 ∧ m + 2 + 1 = m + 3 := ⟨by omega, by omega⟩
    simp only [hm.1, hm.2] at hE hd1 ⊢
    rw [hz] at hE
    have := pow_add_add_lt m hd1 hR1 hR
    linarith
  have hne' : (1 + d (n - 1) : ℝ) ≠ 0 := by linarith
  have hne : -(1 + (d (n - 1) : ℂ)) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast hne')
  have hp₀ : (p₀.roots.filter (· ∈ ball (0 : ℂ) R)).card = n := by
    rw [roots_C_mul_X_pow hne, Multiset.filter_eq_self.2, Multiset.card_nsmul,
      Multiset.card_singleton, mul_one]
    intro z hz
    rw [Multiset.mem_singleton.1 (Multiset.mem_nsmul.1 hz).2]
    exact mem_ball_self (by linarith)
  have h1 : (({1} : Multiset ℂ).filter (· ∈ ball (0 : ℂ) R)).card = 1 := by
    rw [Multiset.filter_eq_self.2 (by simpa using hR1), Multiset.card_singleton]
  have hcount := Polynomial.card_filter_roots_add_eq_of_norm_lt hdom
  rw [hpq, roots_mul ((monic_X_sub_C 1).mul (monic_X_pow_sub_sum _ n)).ne_zero, roots_X_sub_C,
    Multiset.filter_add, Multiset.card_add, h1, hp₀, ← hP] at hcount
  omega

/-- Brauer's root location for increasing coefficients `0 < d₀ ≤ d₁ ≤ ⋯ ≤ dₙ₋₁` with
`1 ≤ dₙ₋₁`. -/
private theorem card_filter_roots_one_le_norm_of_pos {d : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hd : MonotoneOn d (Set.Iio n)) (hd0 : 0 < d 0) (hd1 : 1 ≤ d (n - 1)) :
    ((X ^ n - ∑ j ∈ Finset.range n, C (d j : ℂ) * X ^ j).roots.filter
      fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  classical
  set P := X ^ n - ∑ j ∈ Finset.range n, C (d j : ℂ) * X ^ j with hP
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    have hP1 : P = X - C (d 0 : ℂ) := by simp [hP]
    rw [hP1, roots_X_sub_C, Multiset.filter_eq_self.2, Multiset.card_singleton]
    intro z hz
    rw [Multiset.mem_singleton.1 hz, Complex.norm_of_nonneg hd0.le]
    exact hd1
  have hcard : P.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_sum]
  obtain ⟨R, hR1, hR, hroots⟩ := exists_radius P hd0
  have hlt := card_filter_roots_mem_ball h2 hd hd1 hR1 hR
  rw [← hP] at hlt
  -- The roots with `‖z‖ ≥ 1` are those outside the disc of radius `R`.
  have hfilter : P.roots.filter (fun z ↦ 1 ≤ ‖z‖) = P.roots.filter (· ∉ ball (0 : ℂ) R) := by
    refine Multiset.filter_congr fun w hw ↦ ?_
    have hne : ‖w‖ ≠ 1 := fun h ↦ eval_ne_zero_of_norm_eq_one h2 hd hd0 hd1 h
      (isRoot_of_mem_roots hw).eq_zero
    rw [mem_ball_zero_iff, not_lt]
    constructor
    · intro h
      exact (hroots w hw (lt_of_le_of_ne h (Ne.symm hne))).le
    · intro h
      linarith
  have hsplit := congrArg Multiset.card (Multiset.filter_add_not (· ∈ ball (0 : ℂ) R) P.roots)
  rw [Multiset.card_add, hcard] at hsplit
  rw [hfilter]
  omega

/-- Brauer's root location for increasing coefficients `0 ≤ d₀ ≤ d₁ ≤ ⋯ ≤ dₙ₋₁` with
`1 ≤ dₙ₋₁`. When `d₀ = 0` the polynomial is `X` times the one for the shifted sequence, so the
root `0` it gains does not count. -/
private theorem card_filter_roots_one_le_norm_of_monotoneOn {d : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hd : MonotoneOn d (Set.Iio n)) (hd0 : 0 ≤ d 0) (hd1 : 1 ≤ d (n - 1)) :
    ((X ^ n - ∑ j ∈ Finset.range n, C (d j : ℂ) * X ^ j).roots.filter
      fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  induction n generalizing d with
  | zero => omega
  | succ m ih =>
    rcases hd0.lt_or_eq with h0 | h0
    · exact card_filter_roots_one_le_norm_of_pos hn hd h0 hd1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.add_sub_cancel, ← h0] at hd1
      norm_num at hd1
    have hsum : ∑ j ∈ Finset.range m, C (d (j + 1) : ℂ) * X ^ (j + 1) =
        X * ∑ j ∈ Finset.range m, C (d (j + 1) : ℂ) * X ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hX : X ^ (m + 1) - ∑ j ∈ Finset.range (m + 1), C (d j : ℂ) * X ^ j =
        X * (X ^ m - ∑ j ∈ Finset.range m, C (d (j + 1) : ℂ) * X ^ j) := by
      rw [Finset.sum_range_succ', ← h0, Complex.ofReal_zero, map_zero, zero_mul, add_zero, hsum]
      ring
    have h00 : (({0} : Multiset ℂ).filter fun z ↦ 1 ≤ ‖z‖) = 0 :=
      Multiset.filter_eq_nil.2 (by simp)
    rw [hX, roots_mul (monic_X.mul (monic_X_pow_sub_sum _ m)).ne_zero, roots_X,
      Multiset.filter_add, Multiset.card_add, h00, Multiset.card_zero, zero_add]
    have hd01 : d 0 ≤ d 1 :=
      hd (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (Nat.zero_le 1)
    refine ih hm (d := fun j ↦ d (j + 1)) (fun i hi j hj hij ↦ ?_)
      (by simpa using hd01.trans' h0.le) (by convert hd1 using 2; omega)
    simp only [Set.mem_Iio] at hi hj
    exact hd (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (by omega)

/-- **Brauer's root location** (Brauer, 1951; Prasolov, Theorem 2.2.6, p. 57): for `n ≥ 1` and
real numbers `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 0` with `c₁ ≥ 1`, the polynomial `Xⁿ - c₁Xⁿ⁻¹ - ⋯ - cₙ` has
exactly one complex root, counted with multiplicity, with `‖z‖ ≥ 1`. The other `n - 1` roots lie
in the open unit disc. -/
theorem card_outer_roots_brauer {n : ℕ} (hn : 0 < n) {c : ℕ → ℝ}
    (hc : AntitoneOn c (Set.Icc 1 n)) (hc1 : 1 ≤ c 1) (hcn : 0 ≤ c n) :
    ((X ^ n - ∑ i ∈ Finset.Icc 1 n, C (c i : ℂ) * X ^ (n - i)).roots.filter
      fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  rw [sum_Icc_C_mul_X_pow_sub]
  refine card_filter_roots_one_le_norm_of_monotoneOn (d := fun j ↦ c (n - j)) hn
    (fun j hj k hk hjk ↦ ?_) (by simpa using hcn) (by rwa [Nat.sub_sub_self hn])
  simp only [Set.mem_Iio] at hj hk
  exact hc ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)

/-- **Brauer's criterion** (Brauer, 1951; Prasolov, Theorem 2.2.6, p. 57): for `n ≥ 1` and
integers `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1`, the polynomial `Xⁿ - c₁Xⁿ⁻¹ - ⋯ - cₙ` is irreducible in `ℤ[X]`,
hence over `ℚ` by Gauss's lemma. -/
theorem irreducible_of_brauer {n : ℕ} (hn : 0 < n) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 n)) (hcn : 1 ≤ c n) :
    Irreducible (X ^ n - ∑ i ∈ Finset.Icc 1 n, C (c i) * X ^ (n - i) : ℤ[X]) := by
  have hc1 : c n ≤ c 1 := hc ⟨le_rfl, hn⟩ ⟨hn, le_rfl⟩ hn
  have hcount := card_outer_roots_brauer hn (c := fun i ↦ (c i : ℝ))
    (fun i hi j hj hij ↦ Int.cast_le.2 (hc hi hj hij)) (by exact_mod_cast hcn.trans hc1)
    (by exact_mod_cast zero_le_one.trans hcn)
  rw [sum_Icc_C_mul_X_pow_sub] at hcount ⊢
  refine (monic_X_pow_sub_sum _ n).irreducible_of_card_filter_complex_roots_one_le_norm_eq_one
    ?_ ?_
  · have h0 : (X ^ n - ∑ j ∈ Finset.range n, C (c (n - j)) * X ^ j).coeff 0 = -c n := by
      simp [coeff_X_pow, hn.ne, hn]
    rw [h0]
    omega
  · simpa [Polynomial.map_sum] using hcount

end TauCeti

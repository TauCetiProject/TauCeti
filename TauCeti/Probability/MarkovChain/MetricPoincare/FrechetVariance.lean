/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MetricPoincare.Basic
public import TauCeti.Topology.MetricSpace.CATZero.CNMidpoint

/-!
# The Fréchet variance of a finite family of points

For weights `π` on a finite set `V` and a map `f : V → X` into a pseudometric space, the Fréchet
variance is `V*(f) = inf_z Σ_x π x d(z, f x)²`, the infimum over all points `z` of `X`. It is an
intrinsic measure of how far `f` is from a constant, and it is comparable to the pairwise energy
`Var(f) = Σ_{x,y} π x π y d(f x, f y)²`: if `π` is a probability vector then
`V*(f) ≤ Var(f) ≤ 4 V*(f)` in every pseudometric space. If `X` has a midpoint map satisfying the
CN inequality, for instance if `X` is CAT(0), then `2 V*(f) ≤ Var(f)`. No completeness is assumed,
so the infimum need not be attained.

## Main definitions

* `TauCeti.frechetVariance π f`: the infimum of `z ↦ Σ_x π x d(z, f x)²`.

## Main results

* `TauCeti.frechetVariance_le_pairEnergy`: `V*(f) ≤ Var(f)`.
* `TauCeti.pairEnergy_le_four_mul_frechetVariance`: `Var(f) ≤ 4 V*(f)`.
* `TauCeti.IsCNMidpoint.two_mul_frechetVariance_le_pairEnergy`: `2 V*(f) ≤ Var(f)` for a target
  with a CN midpoint map.

## References

* K.-T. Sturm, *Probability measures on metric spaces of nonpositive curvature*, in *Heat
  Kernels and Analysis on Manifolds, Graphs, and Metric Spaces*, Contemp. Math. 338 (2003),
  357--390, Section 4.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

variable {V X : Type*} [Fintype V] [PseudoMetricSpace X] {π : V → ℝ}

/-- The **Fréchet variance** `inf_z Σ_x π x d(z, f x)²` of a map `f` from a finite set with weights
`π` into a pseudometric space `X`. The infimum runs over all points of `X`. -/
def frechetVariance (π : V → ℝ) (f : V → X) : ℝ :=
  ⨅ z : X, ∑ x, π x * dist z (f x) ^ 2

/-- The defining formula of the Fréchet variance. -/
theorem frechetVariance_def (π : V → ℝ) (f : V → X) :
    frechetVariance π f = ⨅ z : X, ∑ x, π x * dist z (f x) ^ 2 := (rfl)

/-- The Fréchet variance for nonnegative weights is nonnegative. -/
theorem frechetVariance_nonneg (hπ : ∀ x, 0 ≤ π x) (f : V → X) : 0 ≤ frechetVariance π f :=
  Real.iInf_nonneg fun _ => Finset.sum_nonneg fun x _ => mul_nonneg (hπ x) (sq_nonneg _)

/-- The Fréchet variance is at most the weighted sum of squared distances from any point. -/
theorem frechetVariance_le (hπ : ∀ x, 0 ≤ π x) (f : V → X) (z : X) :
    frechetVariance π f ≤ ∑ x, π x * dist z (f x) ^ 2 :=
  ciInf_le ⟨0, by
    rintro _ ⟨w, rfl⟩
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hπ x) (sq_nonneg _)⟩ z

/-- A lower bound for the weighted sums of squared distances from all points is a lower bound for
the Fréchet variance. -/
theorem le_frechetVariance [Nonempty X] {f : V → X} {c : ℝ}
    (h : ∀ z, c ≤ ∑ x, π x * dist z (f x) ^ 2) : c ≤ frechetVariance π f :=
  le_ciInf h

/-- For a probability vector of weights, the Fréchet variance is at most the pairwise energy. -/
theorem frechetVariance_le_pairEnergy (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (f : V → X) :
    frechetVariance π f ≤ pairEnergy π (distPow X 2) f f := by
  rw [pairEnergy_distPow_two, ← one_mul (frechetVariance π f), ← hπ1, Finset.sum_mul]
  gcongr with x
  · exact hπ x
  · exact frechetVariance_le hπ f (f x)

/-- For a probability vector of weights, the pairwise energy is at most four times the Fréchet
variance. -/
theorem pairEnergy_le_four_mul_frechetVariance (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (f : V → X) : pairEnergy π (distPow X 2) f f ≤ 4 * frechetVariance π f := by
  obtain ⟨x₀, -⟩ := Finset.nonempty_of_sum_ne_zero (hπ1.trans_ne one_ne_zero)
  have : Nonempty X := ⟨f x₀⟩
  suffices h : pairEnergy π (distPow X 2) f f / 4 ≤ frechetVariance π f by linarith
  refine le_frechetVariance fun z => ?_
  set G := ∑ x, π x * dist z (f x) ^ 2
  -- `d(f x, f y)² ≤ 2 d(z, f x)² + 2 d(z, f y)²`, summed over `y` and then over `x`.
  have hy (x : V) : ∑ y, π y * dist (f x) (f y) ^ 2 ≤ 2 * dist z (f x) ^ 2 + 2 * G := by
    calc ∑ y, π y * dist (f x) (f y) ^ 2
        ≤ ∑ y, (π y * (2 * dist z (f x) ^ 2) + 2 * (π y * dist z (f y) ^ 2)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h := pow_le_pow_left₀ dist_nonneg (dist_triangle_left (f x) (f y) z) 2
          nlinarith [mul_le_mul_of_nonneg_left h (hπ y),
            mul_nonneg (hπ y) (sq_nonneg (dist z (f x) - dist z (f y)))]
      _ = 2 * dist z (f x) ^ 2 + 2 * G := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, one_mul, ← Finset.mul_sum]
  have hx : pairEnergy π (distPow X 2) f f ≤ 4 * G := by
    calc pairEnergy π (distPow X 2) f f
        ≤ ∑ x, (2 * (π x * dist z (f x) ^ 2) + π x * (2 * G)) := by
          rw [pairEnergy_distPow_two]
          refine Finset.sum_le_sum fun x _ => ?_
          linarith [mul_le_mul_of_nonneg_left (hy x) (hπ x)]
      _ = 4 * G := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hπ1, ← Finset.mul_sum]
          ring
  linarith

namespace IsCNMidpoint

variable {m : X → X → X}

/-- The CN inequality averaged over a finite family of points: the function
`G z = Σ_x π x d(z, f x)²` satisfies `G (m a b) ≤ (G a + G b) / 2 - d(a, b)² / 4`. -/
theorem sum_mul_dist_sq_le (hm : IsCNMidpoint m) (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (f : V → X) (a b : X) :
    ∑ x, π x * dist (m a b) (f x) ^ 2 ≤
      (∑ x, π x * dist a (f x) ^ 2 + ∑ x, π x * dist b (f x) ^ 2) / 2 - dist a b ^ 2 / 4 := by
  calc ∑ x, π x * dist (m a b) (f x) ^ 2
      ≤ ∑ x, ((π x * dist a (f x) ^ 2 + π x * dist b (f x) ^ 2) / 2 -
          π x * (dist a b ^ 2 / 4)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h := mul_le_mul_of_nonneg_left (hm.dist_sq_le a b (f x)) (hπ x)
        rw [dist_comm (f x), dist_comm (f x), dist_comm (f x)] at h
        linarith
    _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
          hπ1, one_mul]

/-- The approximate variance inequality. If `v` is a lower bound of `G z = Σ_x π x d(z, f x)²`,
then `(1 - 2⁻ᵏ) d(z, y)² ≤ G y - G z + 2ᵏ (G z - v)` for every `k`: the estimate at `m z y`
improves the constant for `y`. -/
private theorem mul_dist_sq_le (hm : IsCNMidpoint m) (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (f : V → X) {v : ℝ} (hv : ∀ z, v ≤ ∑ x, π x * dist z (f x) ^ 2) (z : X) (k : ℕ) (y : X) :
    (1 - (1 / 2) ^ k) * dist z y ^ 2 ≤ ∑ x, π x * dist y (f x) ^ 2 -
      ∑ x, π x * dist z (f x) ^ 2 + 2 ^ k * (∑ x, π x * dist z (f x) ^ 2 - v) := by
  induction k generalizing y with
  | zero => linarith [hv y]
  | succ k ih =>
    have h := ih (m z y)
    rw [hm.dist_left z y] at h
    have h' := hm.sum_mul_dist_sq_le hπ hπ1 f z y
    rw [pow_succ (1 / 2 : ℝ), pow_succ (2 : ℝ)]
    linarith

/-- **The Fréchet variance in a space with a CN midpoint map.** For a probability vector of
weights, twice the Fréchet variance is at most the pairwise energy. Neither completeness nor the
existence of a minimizer is needed. -/
theorem two_mul_frechetVariance_le_pairEnergy (hm : IsCNMidpoint m) (hπ : ∀ x, 0 ≤ π x)
    (hπ1 : ∑ x, π x = 1) (f : V → X) :
    2 * frechetVariance π f ≤ pairEnergy π (distPow X 2) f f := by
  obtain ⟨x₀, -⟩ := Finset.nonempty_of_sum_ne_zero (hπ1.trans_ne one_ne_zero)
  have : Nonempty X := ⟨f x₀⟩
  set v := frechetVariance π f
  -- It is enough to lose an error that tends to `0` with `k`.
  have key (k : ℕ) : (2 - (1 / 2 : ℝ) ^ k) * v - (1 / 2) ^ k ≤ pairEnergy π (distPow X 2) f f := by
    -- Take a point `z` that minimizes `G` up to `4⁻ᵏ`, and average the inequality over `y = f x'`.
    obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt
      (show ⨅ z : X, ∑ x, π x * dist z (f x) ^ 2 < v + (1 / 4) ^ k by
        rw [← frechetVariance_def]; exact lt_add_of_pos_right _ (by positivity))
    set G := ∑ x, π x * dist z (f x) ^ 2 with hG
    have hvG : v ≤ G := frechetVariance_le hπ f z
    have hsum : (1 - (1 / 2) ^ k) * G ≤
        pairEnergy π (distPow X 2) f f - G + 2 ^ k * (G - v) := by
      calc (1 - (1 / 2) ^ k) * G = ∑ y, π y * ((1 - (1 / 2) ^ k) * dist z (f y) ^ 2) := by
            rw [hG, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ ≤ ∑ y, π y * (∑ x, π x * dist (f y) (f x) ^ 2 - G + 2 ^ k * (G - v)) :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
              (hm.mul_dist_sq_le hπ hπ1 f (frechetVariance_le hπ f) z k (f y)) (hπ y)
        _ = _ := by
            simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, hπ1, one_mul, pairEnergy_distPow_two]
    have hpow : (2 : ℝ) ^ k * (1 / 4) ^ k = (1 / 2) ^ k := by
      rw [← mul_pow]
      norm_num
    have herr : (2 : ℝ) ^ k * (G - v) ≤ (1 / 2) ^ k := by
      rw [← hpow]
      gcongr
      linarith
    have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hvG (show 0 ≤ 2 - (1 / 2 : ℝ) ^ k by linarith)]
  have ht : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim := ((ht.const_sub 2).mul_const v).sub ht
  rw [sub_zero, sub_zero] at hlim
  exact le_of_tendsto' hlim key

end IsCNMidpoint

end TauCeti

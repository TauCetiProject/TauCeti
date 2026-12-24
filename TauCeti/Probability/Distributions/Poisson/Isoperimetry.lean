/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.Order.BigOperators.LogConcave
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias
import TauCeti.Probability.Distributions.Poisson.Tail

/-!
# An isoperimetric inequality for the Poisson law

For a rate `r : ℝ≥0` and `m : ℕ`, write `F = Po(r)({0, …, m})`, `G = Po(r)({m + 1, …})` and
`p = Po(r){m}`. This file proves

  `F G ≤ min(r, √r) p`.

The mass `p` is that of the last point of the half-line `{0, …, m}`, the point from which one step
up leaves it, and `F G` is the variance of the indicator of the half-line, so this is an
isoperimetric inequality for the Poisson law. Its two halves are of different depth.

* `F G ≤ r p` follows from the size-bias identity: `r p` is the covariance of the count with the
  indicator of `{m + 1, …}`, which is `F G` times the distance between the conditional means of
  the count above and below `m + 1/2`, and that distance is at least `1`.
* `F G ≤ √r p` says that this distance is at least the standard deviation `√r`. The variance `r`
  is the weighted mean of the two conditional variances plus `F G` times the square of the
  distance. The Poisson masses are log-concave, so by
  `TauCeti.sum_mul_sum_range_add_half_sq_le`, applied to the masses below `m` in reverse order and
  to those above `m`, the variance of the count conditioned below `m + 1/2` is at most the square
  of its mean distance from `m + 1/2`, and likewise above. These two bounds force the distance to
  be at least `√r`.

At the middle of the law `F G` is about `1/4` and `p` about `(2π r)^(-1/2)`, so the bound with
`√r` is off by a factor of about `1.6`. It bounds the Poisson Stein solution
(`TauCeti.Probability.abs_poissonSteinSolution_le`).

## Main statements

* `TauCeti.Probability.poissonMeasure_real_singleton_mul_le`: the Poisson masses are log-concave.
* `TauCeti.Probability.poissonMeasure_real_Iic_mul_Ioi_le_mul`: `F G ≤ r p`.
* `TauCeti.Probability.poissonMeasure_real_Iic_mul_Ioi_le_sqrt_mul`: `F G ≤ √r p`.

## References

* A. D. Barbour, L. Holst and S. Janson, *Poisson Approximation*, Oxford University Press, 1992,
  Lemma 1.1.1, which states the bound `min(1, r^(-1/2))` on the Stein solution that these
  inequalities give; the proof here is different.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal Nat

namespace TauCeti.Probability

/-- The Poisson masses are log-concave: `Po(r){a} Po(r){b + 1} ≤ Po(r){a + 1} Po(r){b}` for
`a ≤ b`. -/
theorem poissonMeasure_real_singleton_mul_le (r : ℝ≥0) {a b : ℕ} (hab : a ≤ b) :
    Po(r).real {a} * Po(r).real {b + 1} ≤ Po(r).real {a + 1} * Po(r).real {b} := by
  have ha := add_one_mul_poissonMeasure_real_singleton_add_one r a
  have hb := add_one_mul_poissonMeasure_real_singleton_add_one r b
  have hrab : 0 ≤ (r : ℝ) * Po(r).real {a} * Po(r).real {b} := by positivity
  have hab' : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < ((a : ℝ) + 1) * ((b : ℝ) + 1))
  calc ((a : ℝ) + 1) * ((b : ℝ) + 1) * (Po(r).real {a} * Po(r).real {b + 1})
      = ((a : ℝ) + 1) * Po(r).real {a} * (((b : ℝ) + 1) * Po(r).real {b + 1}) := by ring
    _ = ((a : ℝ) + 1) * Po(r).real {a} * (r * Po(r).real {b}) := by rw [hb]
    _ ≤ ((b : ℝ) + 1) * Po(r).real {b} * (r * Po(r).real {a}) := by nlinarith
    _ = ((b : ℝ) + 1) * Po(r).real {b} * (((a : ℝ) + 1) * Po(r).real {a + 1}) := by rw [ha]
    _ = ((a : ℝ) + 1) * ((b : ℝ) + 1) * (Po(r).real {a + 1} * Po(r).real {b}) := by ring

/-- The cumulative mass as a finite sum of point masses. -/
private theorem poissonMeasure_real_Iic_eq_sum (r : ℝ≥0) (m : ℕ) :
    Po(r).real (Iic m) = ∑ j ∈ Finset.range (m + 1), Po(r).real {j} :=
  (poissonMeasure_real_Iic r m).trans (sum_range_poissonMeasure_real_singleton r m).symm

/-- The first moment identity on `{0, …, m}`: `∑_{j ≤ m} (r - j) Po(r){j} = r Po(r){m}`. -/
private theorem sum_range_sub_mul_poissonMeasure_real (r : ℝ≥0) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), ((r : ℝ) - j) * Po(r).real {j} = r * Po(r).real {m} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := add_one_mul_poissonMeasure_real_singleton_add_one r m
    push_cast
    linarith

/-- The first moment of `Po(r)` about `c`. -/
private theorem hasSum_sub_mul_poissonMeasure_real (r : ℝ≥0) (c : ℝ) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) - c) * Po(r).real {j}) (r - c) := by
  have h₀ := hasSum_one_poissonMeasure r
  have h₁ := hasSum_descFactorial_poissonMeasure r 1
  convert h₁.sub (h₀.mul_left c) using 1
  · funext j
    rw [poissonMeasure_real_singleton, Nat.descFactorial_one]
    ring
  · ring

/-- The second moment of `Po(r)` about `c`. -/
private theorem hasSum_sub_sq_mul_poissonMeasure_real (r : ℝ≥0) (c : ℝ) :
    HasSum (fun j : ℕ ↦ ((j : ℝ) - c) ^ 2 * Po(r).real {j}) (r + (r - c) ^ 2) := by
  have h₀ := hasSum_one_poissonMeasure r
  have h₁ := hasSum_descFactorial_poissonMeasure r 1
  have h₂ := hasSum_descFactorial_poissonMeasure r 2
  convert (h₂.add (h₁.mul_left (1 - 2 * c))).add (h₀.mul_left (c ^ 2)) using 1
  · funext j
    rw [poissonMeasure_real_singleton, Nat.descFactorial_one, Nat.cast_descFactorial_two]
    ring
  · ring

/-- The algebra of the two bounds. Here `F` and `G` are the masses below and above `m + 1/2`,
`V` and `U` the mean distances to `m + 1/2` on either side, and `B` and `C` the mean square
distances; `hB` and `hC` bound the two conditional variances, and `P = r Po(r){m}`. -/
private theorem isoperimetric_of_moments {r F G U V B C P : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hFG : F + G = 1) (hU : G / 2 ≤ U) (hV : F / 2 ≤ V) (hBC : B + C = r + (U - V) ^ 2)
    (hB : F * B ≤ 2 * V ^ 2) (hC : G * C ≤ 2 * U ^ 2) (hP : F * U + G * V = P) :
    F * G ≤ P ∧ r * (F * G) ^ 2 ≤ P ^ 2 := by
  have hU₀ : 0 ≤ U := le_trans (by positivity) hU
  have hV₀ : 0 ≤ V := le_trans (by positivity) hV
  obtain rfl : G = 1 - F := by linarith
  subst hP
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left hU hF, mul_le_mul_of_nonneg_left hV hG], ?_⟩
  have h₁ : F * (1 - F) ^ 2 * (F * B) ≤ F * (1 - F) ^ 2 * (2 * V ^ 2) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h₂ : F ^ 2 * (1 - F) * ((1 - F) * C) ≤ F ^ 2 * (1 - F) * (2 * U ^ 2) :=
    mul_le_mul_of_nonneg_left hC (mul_nonneg (by positivity) hG)
  have hq : 0 ≤ 1 - F * (1 - F) := by nlinarith [sq_nonneg (2 * F - 1)]
  have hnn : 0 ≤ 2 * (F * (1 - F)) * (1 - F * (1 - F)) * (U * V) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg hF hG)) hq) (mul_nonneg hU₀ hV₀)
  have hr : r = B + C - (U - V) ^ 2 := by linarith
  subst hr
  nlinarith [sq_nonneg (F ^ 2 * U), sq_nonneg ((1 - F) ^ 2 * V)]

/-- The masses below `m + 1/2`: the law of `m - Y` on `{0, …, m}` conditioned there has
`E[(Y + 1/2)²] ≤ 2 (E[Y + 1/2])²`, by log-concavity. -/
private theorem sum_range_mul_sum_range_sq_mul_le (r : ℝ≥0) (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), Po(r).real {j}) *
        ∑ j ∈ Finset.range (m + 1), ((m : ℝ) + 1 / 2 - j) ^ 2 * Po(r).real {j} ≤
      2 * (∑ j ∈ Finset.range (m + 1), ((m : ℝ) + 1 / 2 - j) * Po(r).real {j}) ^ 2 := by
  -- Read the masses downwards from `m`.
  have hreflect : ∀ g : ℝ → ℝ,
      ∑ j ∈ Finset.range (m + 1), g ((m : ℝ) + 1 / 2 - j) * Po(r).real {j} =
        ∑ k ∈ Finset.range (m + 1), g ((k : ℝ) + 1 / 2) * Po(r).real {m - k} := by
    intro g
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.add_sub_cancel, Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
    ring_nf
  have h := sum_mul_sum_range_add_half_sq_le (n := m + 1) (w := fun k ↦ Po(r).real {m - k})
    (fun _ _ ↦ measureReal_nonneg) fun a b hab hb ↦ by
      have := poissonMeasure_real_singleton_mul_le r (a := m - (b + 1)) (b := m - (a + 1))
        (by omega)
      rw [show m - (a + 1) + 1 = m - a by omega, show m - (b + 1) + 1 = m - b by omega] at this
      linarith [mul_comm (Po(r).real {m - a}) (Po(r).real {m - (b + 1)}),
        mul_comm (Po(r).real {m - b}) (Po(r).real {m - (a + 1)})]
  have eF := hreflect fun _ ↦ 1
  simp only [one_mul] at eF
  rwa [eF, hreflect fun x ↦ x, hreflect fun x ↦ x ^ 2]

/-- The masses above `m + 1/2`: the law of `Y + m + 1` conditioned on `{m + 1, …}` has
`E[(Y + 1/2)²] ≤ 2 (E[Y + 1/2])²`, as a limit of finite truncations, and `E[Y + 1/2] ≥ 1/2`. -/
private theorem mul_le_sq_of_hasSum_poissonMeasure_real (r : ℝ≥0) (m : ℕ) {G U C : ℝ}
    (hG : HasSum (fun k : ℕ ↦ Po(r).real {k + (m + 1)}) G)
    (hU : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * Po(r).real {k + (m + 1)}) U)
    (hC : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) ^ 2 * Po(r).real {k + (m + 1)}) C) :
    G * C ≤ 2 * U ^ 2 ∧ G / 2 ≤ U := by
  refine ⟨le_of_tendsto_of_tendsto' (hG.tendsto_sum_nat.mul hC.tendsto_sum_nat)
    ((hU.tendsto_sum_nat.pow 2).const_mul 2) fun K ↦
      sum_mul_sum_range_add_half_sq_le (fun _ _ ↦ measureReal_nonneg) fun a b hab _ ↦ by
        simpa only [Nat.add_right_comm _ 1] using
          poissonMeasure_real_singleton_mul_le r (a := a + (m + 1)) (b := b + (m + 1)) (by omega),
    hasSum_le (fun k ↦ ?_) (hG.div_const 2) hU⟩
  have := (measureReal_nonneg : 0 ≤ Po(r).real {k + (m + 1)})
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- Both bounds at once: `F G ≤ r p` and `r (F G)² ≤ (r p)²`. -/
private theorem poissonMeasure_real_Iic_mul_Ioi_aux (r : ℝ≥0) (m : ℕ) :
    Po(r).real (Iic m) * Po(r).real (Ioi m) ≤ r * Po(r).real {m} ∧
      r * (Po(r).real (Iic m) * Po(r).real (Ioi m)) ^ 2 ≤ (r * Po(r).real {m}) ^ 2 := by
  set p : ℕ → ℝ := fun j ↦ Po(r).real {j} with hp
  set c : ℝ := m + 1 / 2 with hc
  set F := ∑ j ∈ Finset.range (m + 1), p j with hF
  set V := ∑ j ∈ Finset.range (m + 1), (c - j) * p j with hV
  set B := ∑ j ∈ Finset.range (m + 1), (c - j) ^ 2 * p j
  -- The sums above `m` are the full moments about `c` minus the sums below.
  have hG : HasSum (fun k ↦ p (k + (m + 1))) (1 - F) := (hasSum_nat_add_iff' (m + 1)).2
    ((hasSum_one_poissonMeasure r).congr_fun fun j ↦ poissonMeasure_real_singleton r j)
  have hshift : ∀ k : ℕ, (((k + (m + 1) : ℕ) : ℝ) - c) = (k : ℝ) + 1 / 2 := fun k ↦ by
    push_cast; rw [hc]; ring
  have hU : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) * p (k + (m + 1))) ((r - c) + V) := by
    convert (hasSum_nat_add_iff' (m + 1)).2 (hasSum_sub_mul_poissonMeasure_real r c) using 1
    · funext k; rw [hshift]
    · have : ∑ j ∈ Finset.range (m + 1), ((j : ℝ) - c) * Po(r).real {j} = -V := by
        rw [hV, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [hp]; ring
      linarith
  have hC : HasSum (fun k : ℕ ↦ ((k : ℝ) + 1 / 2) ^ 2 * p (k + (m + 1)))
      (r + (r - c) ^ 2 - B) := by
    convert (hasSum_nat_add_iff' (m + 1)).2 (hasSum_sub_sq_mul_poissonMeasure_real r c) using 1
    · funext k; rw [hshift]
    · have : ∑ j ∈ Finset.range (m + 1), ((j : ℝ) - c) ^ 2 * Po(r).real {j} = B :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [hp]; ring
      linarith
  obtain ⟨hK₁, hUG⟩ := mul_le_sq_of_hasSum_poissonMeasure_real r m hG hU hC
  have hVF : F / 2 ≤ V := by
    rw [hF, hV, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj : (j : ℝ) ≤ m := Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    nlinarith [(measureReal_nonneg : 0 ≤ p j)]
  have hP : F * ((r - c) + V) + (1 - F) * V = r * p m := by
    rw [← sum_range_sub_mul_poissonMeasure_real r m]
    have : F * (r - c) + V = ∑ j ∈ Finset.range (m + 1), ((r : ℝ) - j) * p j := by
      rw [hF, hV, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hIic : Po(r).real (Iic m) = F := poissonMeasure_real_Iic_eq_sum r m
  have hIoi : Po(r).real (Ioi m) = 1 - F := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hIic]
  rw [hIic, hIoi]
  exact isoperimetric_of_moments (Finset.sum_nonneg fun j _ ↦ measureReal_nonneg)
    (hG.nonneg fun _ ↦ measureReal_nonneg) (by ring) hUG hVF (by ring)
    (sum_range_mul_sum_range_sq_mul_le r m) hK₁ hP

/-- **The Poincaré bound.** For every rate `r` and every `m`,
`Po(r)({0, …, m}) Po(r)({m + 1, …}) ≤ r Po(r){m}`. -/
theorem poissonMeasure_real_Iic_mul_Ioi_le_mul (r : ℝ≥0) (m : ℕ) :
    Po(r).real (Iic m) * Po(r).real (Ioi m) ≤ r * Po(r).real {m} :=
  (poissonMeasure_real_Iic_mul_Ioi_aux r m).1

/-- **The isoperimetric inequality for the Poisson law.** For every rate `r` and every `m`,
`Po(r)({0, …, m}) Po(r)({m + 1, …}) ≤ √r Po(r){m}`. -/
theorem poissonMeasure_real_Iic_mul_Ioi_le_sqrt_mul (r : ℝ≥0) (m : ℕ) :
    Po(r).real (Iic m) * Po(r).real (Ioi m) ≤ √(r : ℝ) * Po(r).real {m} := by
  obtain ⟨h₁, h₂⟩ := poissonMeasure_real_Iic_mul_Ioi_aux r m
  set X := Po(r).real (Iic m) * Po(r).real (Ioi m)
  have hX : 0 ≤ X := by positivity
  have hp : 0 ≤ Po(r).real {m} := measureReal_nonneg
  have hsq : X ^ 2 ≤ r * Po(r).real {m} ^ 2 := by
    rcases (NNReal.coe_nonneg r).lt_or_eq with hr | hr
    · refine le_of_mul_le_mul_left ?_ hr
      linarith
    · rw [← hr, zero_mul] at h₁ ⊢
      nlinarith
  calc X = √(X ^ 2) := (Real.sqrt_sq hX).symm
    _ ≤ √(r * Po(r).real {m} ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(r : ℝ) * Po(r).real {m} := by
      rw [Real.sqrt_mul (NNReal.coe_nonneg r), Real.sqrt_sq hp]

end TauCeti.Probability

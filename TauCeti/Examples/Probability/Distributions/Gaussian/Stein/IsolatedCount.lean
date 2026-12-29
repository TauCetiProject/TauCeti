/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Combinatorics.SimpleGraph.LeafCount
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Analysis.Real.Sqrt.DecimalBounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LeafCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.NeighborSet
import TauCeti.Probability.Distributions.Gaussian.Stein.IsolatedCount

/-!
# Checks for the normal approximation of the number of isolated vertices

Let `X` be the number of isolated vertices of the binomial random graph `G(n, p)`, with mean `μ`
and variance `s²`. This file tests the bound of
`TauCeti.Probability.wassersteinEDist_isolatedCount_le` on the distance of `(X - μ) / s` from the
standard normal law, and the size-bias coupling behind it.

* **Two vertices.** `μ = 2 (1 - p)`, and both the variance of `X` and the variance of the number
  of vertices of degree one are `4 p (1 - p)`.
* **Three vertices.** The number of isolated vertices is `3` with probability `(1 - p)³` and `1`
  with probability `3 p (1 - p)²`; it is `0` otherwise. For `p = 1/2` the moments in the bound are
  `μ = 3/4`, `s² = 15/16`, `e₁ = 1/2`, `e₂ = 3/4` and `V₁ = 3/4`, and the number `Xˢ` of isolated
  vertices after the edges at a vertex are erased is `1` or `3` with probability `1/2` each, the
  size-biased law of `X`.
* **The value of the bound.** For `p = 1/2` the bound is about `3.05`, `7.40` and `162` for
  `n = 6`, `10` and `20`. The distance is at most `√(2/π) + 2 μ / s`, by
  `TauCeti.Probability.wassersteinEDist_isolatedCount_mem_Icc`, so these values carry no
  information.
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval SimpleGraph TauCeti.Probability

namespace TauCeti.Examples.SteinIsolatedCount

variable {V : Type*} [Fintype V] (p : I)

/-! ### Two vertices -/

/-- On two vertices the mean number of isolated vertices is `2 (1 - p)`. -/
example (hV : Fintype.card V = 2) :
    ∫ G, (G.isolatedCount : ℝ) ∂G(V, p) = 2 * (1 - p) := by
  simp [integral_isolatedCount, hV]

/-- On two vertices the variance of the number of isolated vertices is `4 p (1 - p)`. -/
example (hV : Fintype.card V = 2) :
    Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)] = 4 * p * (1 - p) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rw [variance_isolatedCount, hV]
  norm_num
  ring

/-- On two vertices the variance of the number of vertices of degree one is `4 p (1 - p)`. -/
example (hV : Fintype.card V = 2) :
    Var[fun G ↦ (G.leafCount : ℝ); G(V, p)] = 4 * p * (1 - p) := by
  rw [variance_leafCount, hV]
  norm_num
  ring

/-! ### Three vertices -/

section Three

variable (hV : Fintype.card V = 3)
include hV

/-- On three vertices the moments of the number `X` of isolated vertices are those of a variable
with values `0`, `1` and `3`. -/
private theorem isolatedCount_pow_eq {k : ℕ} (hk : k ≠ 0) (G : SimpleGraph V) :
    (G.isolatedCount : ℝ) ^ k =
      {H : SimpleGraph V | H.isolatedCount = 1}.indicator 1 G +
        3 ^ k * {H : SimpleGraph V | H.isolatedCount = 3}.indicator 1 G := by
  classical
  have h2 : G.isolatedCount ≠ 2 := fun h ↦ G.isolatedCount_add_one_ne_card (by omega)
  have h3 : G.isolatedCount ≤ 3 := by
    rw [isolatedCount_eq_card_filter_isIsolated, ← hV]
    exact Finset.card_le_univ _
  obtain h | h | h : G.isolatedCount = 0 ∨ G.isolatedCount = 1 ∨ G.isolatedCount = 3 := by omega
  all_goals simp [h, hk]

private theorem integral_isolatedCount_pow {k : ℕ} (hk : k ≠ 0) :
    ∫ G, (G.isolatedCount : ℝ) ^ k ∂G(V, p) =
      G(V, p).real {G | G.isolatedCount = 1} + 3 ^ k * G(V, p).real {G | G.isolatedCount = 3} := by
  simp_rw [isolatedCount_pow_eq hV hk]
  rw [integral_add .of_finite .of_finite, integral_const_mul, integral_indicator_one .of_discrete,
    integral_indicator_one .of_discrete]

private theorem real_isolatedCount_eq :
    G(V, p).real {G | G.isolatedCount = 3} = (1 - p : ℝ) ^ 3 ∧
      G(V, p).real {G | G.isolatedCount = 1} = 3 * p * (1 - p : ℝ) ^ 2 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  -- the two probabilities are determined by the mean and the variance
  have h1 := integral_isolatedCount_pow p hV one_ne_zero
  have h2 := integral_isolatedCount_pow p hV two_ne_zero
  have hvar := variance_eq_sub (μ := G(V, p))
    (.of_discrete : MemLp (fun G : SimpleGraph V ↦ (G.isolatedCount : ℝ)) 2 G(V, p))
  simp only [Pi.pow_apply, pow_one] at h1 hvar
  rw [variance_isolatedCount, h2, integral_isolatedCount, hV] at hvar
  rw [integral_isolatedCount, hV] at h1
  norm_num at h1 hvar
  exact ⟨by linear_combination (1 / 6) * h1 - (1 / 6) * hvar,
    by linear_combination (1 / 2) * hvar - (3 / 2) * h1⟩

/-- On three vertices all vertices are isolated with probability `(1 - p)³`. -/
theorem binomialRandom_real_setOf_isolatedCount_eq_three_of_card_eq_three :
    G(V, p).real {G | G.isolatedCount = 3} = (1 - p : ℝ) ^ 3 :=
  (real_isolatedCount_eq p hV).1

/-- On three vertices exactly one vertex is isolated with probability `3 p (1 - p)²`. -/
theorem binomialRandom_real_setOf_isolatedCount_eq_one_of_card_eq_three :
    G(V, p).real {G | G.isolatedCount = 1} = 3 * p * (1 - p : ℝ) ^ 2 :=
  (real_isolatedCount_eq p hV).2

/-- **The moments at `n = 3`, `p = 1/2`.** The number `X` of isolated vertices has mean `μ = 3/4`
and variance `s² = 15/16`. -/
example (hp : (p : ℝ) = 1 / 2) :
    ∫ G, (G.isolatedCount : ℝ) ∂G(V, p) = 3 / 4 ∧
      Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)] = 15 / 16 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rw [integral_isolatedCount, variance_isolatedCount, hV, hp]
  norm_num

/-- The number of neighbours of degree one of a vertex has first two moments `e₁ = 1/2` and
`e₂ = 3/4` at `n = 3`, `p = 1/2`. -/
example (hp : (p : ℝ) = 1 / 2) (v : V) :
    ∫ G, (G.leafNeighborCount v : ℝ) ∂G(V, p) = 1 / 2 ∧
      ∫ G, (G.leafNeighborCount v : ℝ) ^ 2 ∂G(V, p) = 3 / 4 := by
  rw [integral_leafNeighborCount, integral_leafNeighborCount_sq, hV, hp]
  norm_num

/-- The number of vertices of degree one has variance `V₁ = 3/4` at `n = 3`, `p = 1/2`. -/
example (hp : (p : ℝ) = 1 / 2) : Var[fun G ↦ (G.leafCount : ℝ); G(V, p)] = 3 / 4 := by
  rw [variance_leafCount, hV, hp]
  norm_num

/-- **The coupling at `n = 3`, `p = 1/2`.** After the edges at a vertex are erased, the number of
isolated vertices is `1` or `3` with probability `1/2` each. -/
theorem binomialRandom_real_setOf_isolatedCount_deleteIncidenceSet_eq_of_card_eq_three
    (hp : (p : ℝ) = 1 / 2) (v : V) :
    G(V, p).real {G | (G.deleteIncidenceSet v).isolatedCount = 1} = 1 / 2 ∧
      G(V, p).real {G | (G.deleteIncidenceSet v).isolatedCount = 3} = 1 / 2 := by
  have h1 := mul_binomialRandom_real_setOf_isolatedCount_deleteIncidenceSet_eq p v 1
  have h3 := mul_binomialRandom_real_setOf_isolatedCount_deleteIncidenceSet_eq p v 3
  rw [binomialRandom_real_setOf_isolatedCount_eq_one_of_card_eq_three p hV, hV, hp] at h1
  rw [binomialRandom_real_setOf_isolatedCount_eq_three_of_card_eq_three p hV, hV, hp] at h3
  norm_num at h1 h3
  exact ⟨by linarith, by linarith⟩

end Three

/-! ### The value of the bound -/

/-- The bound of `TauCeti.Probability.wassersteinEDist_isolatedCount_le` for `n` vertices, with
the standard deviation `s` written out. -/
noncomputable def isolatedCountBound (n : ℕ) (p : ℝ) : ℝ :=
  let r : ℝ := 1 - p
  let μ : ℝ := n * r ^ (n - 1)
  let s : ℝ := √(μ * (1 + (n * p - 1) * r ^ (n - 2)))
  let e₁ : ℝ := (n - 1) * p * r ^ (n - 2)
  let e₂ : ℝ := e₁ + (n - 1) * (n - 2) * p ^ 2 * r ^ (2 * n - 5)
  let V₁ : ℝ := n * e₁ * (1 - e₁) + n * (n - 1) *
    (p * r ^ (2 * n - 4) + (n - 2) ^ 2 * p ^ 2 * r ^ (2 * n - 5) - e₁ ^ 2)
  μ / s ^ 2 * √(2 / π) * (√2 / n) * √(V₁ + s ^ 2) + μ / s ^ 3 * (e₂ + 2 * e₁ + 1 - r ^ (n - 1))

/-- The formula for `isolatedCountBound`. -/
theorem isolatedCountBound_def (n : ℕ) (p : ℝ) :
    isolatedCountBound n p =
      let r : ℝ := 1 - p
      let μ : ℝ := n * r ^ (n - 1)
      let s : ℝ := √(μ * (1 + (n * p - 1) * r ^ (n - 2)))
      let e₁ : ℝ := (n - 1) * p * r ^ (n - 2)
      let e₂ : ℝ := e₁ + (n - 1) * (n - 2) * p ^ 2 * r ^ (2 * n - 5)
      let V₁ : ℝ := n * e₁ * (1 - e₁) + n * (n - 1) *
        (p * r ^ (2 * n - 4) + (n - 2) ^ 2 * p ^ 2 * r ^ (2 * n - 5) - e₁ ^ 2)
      μ / s ^ 2 * √(2 / π) * (√2 / n) * √(V₁ + s ^ 2) +
        μ / s ^ 3 * (e₂ + 2 * e₁ + 1 - r ^ (n - 1)) :=
  (rfl)

/-- For `0 < p < 1` and `n ≥ 2` vertices, the standardized number of isolated vertices is within
`isolatedCountBound n p` of the standard normal law. -/
theorem wassersteinEDist_le_isolatedCountBound [Nontrivial V] (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    wassersteinEDist 1 (G(V, p).map fun G ↦ ((G.isolatedCount : ℝ) -
        Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) /
          √Var[fun G ↦ (G.isolatedCount : ℝ); G(V, p)]) (gaussianReal 0 1) ≤
      ENNReal.ofReal (isolatedCountBound (Fintype.card V) p) := by
  have hpos := variance_isolatedCount_pos (V := V) p hp₀ hp₁
  have h := wassersteinEDist_isolatedCount_le p (sqrt_pos.2 hpos)
    ((sq_sqrt hpos.le).trans (variance_isolatedCount p))
  rw [variance_isolatedCount] at h ⊢
  rw [isolatedCountBound_def]
  exact h

/-- Decimal bounds on `isolatedCountBound n (1 / 2)`, from the exact values of `μ`, `s²`, `V₁` and
of the last factor, and decimal bounds on the two square roots `s` and `√(V₁ + s²)`. -/
private theorem isolatedCountBound_half_mem_Ioo {n : ℕ} {m v w E slo shi tlo thi : ℝ}
    (hm₀ : 0 < m) (hE₀ : 0 < E) (hslo : 0 < slo) (htlo : 0 < tlo) (hshi : 0 < shi) (hthi : 0 < thi)
    (hm : n * (1 - 1 / 2 : ℝ) ^ (n - 1) = m)
    (hv : m * (1 + (n * (1 / 2) - 1) * (1 - 1 / 2 : ℝ) ^ (n - 2)) = v)
    (hw : n * ((n - 1) * (1 / 2) * (1 - 1 / 2 : ℝ) ^ (n - 2)) *
        (1 - (n - 1) * (1 / 2) * (1 - 1 / 2 : ℝ) ^ (n - 2)) + n * (n - 1) *
          (1 / 2 * (1 - 1 / 2 : ℝ) ^ (2 * n - 4) +
            (n - 2) ^ 2 * (1 / 2) ^ 2 * (1 - 1 / 2 : ℝ) ^ (2 * n - 5) -
              ((n - 1) * (1 / 2) * (1 - 1 / 2 : ℝ) ^ (n - 2)) ^ 2) = w)
    (hE : (n - 1) * (1 / 2) * (1 - 1 / 2 : ℝ) ^ (n - 2) +
        (n - 1) * (n - 2) * (1 / 2) ^ 2 * (1 - 1 / 2 : ℝ) ^ (2 * n - 5) +
          2 * ((n - 1) * (1 / 2) * (1 - 1 / 2 : ℝ) ^ (n - 2)) + 1 -
            (1 - 1 / 2 : ℝ) ^ (n - 1) = E)
    (h₁ : slo ^ 2 < v) (h₂ : v < shi ^ 2) (h₃ : tlo ^ 2 < w + v) (h₄ : w + v < thi ^ 2) :
    isolatedCountBound n (1 / 2) ∈
      Set.Ioo (m / v * 0.797884 * (1.414213 / n) * tlo + m / (v * shi) * E)
        (m / v * 0.797885 * (1.414214 / n) * thi + m / (v * slo) * E) := by
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun h ↦ hm₀.ne ?_
    rw [← hm, h, Nat.cast_zero, zero_mul]
  have hv₀ : 0 < v := (sq_nonneg slo).trans_lt h₁
  have hs₁ : slo < √v := lt_sqrt_of_sq_lt h₁
  have hs₂ : √v < shi := (sqrt_lt' hshi).2 h₂
  have ht₁ : tlo < √(w + v) := lt_sqrt_of_sq_lt h₃
  have ht₂ : √(w + v) < thi := (sqrt_lt' hthi).2 h₄
  have hπ₁ := sqrt_two_div_pi_gt_d6
  have hπ₂ := sqrt_two_div_pi_lt_d6
  have h2₁ := sqrt_two_gt_d6
  have h2₂ := sqrt_two_lt_d6
  have : 0 < √v := sqrt_pos.2 hv₀
  simp only [isolatedCountBound_def, hm, hv, hw, hE]
  rw [pow_succ √v 2, sq_sqrt hv₀.le]
  constructor <;> gcongr

/-- At `n = 6`, `p = 1/2` the bound is about `3.05`. -/
theorem isolatedCountBound_six_mem_Ioo : isolatedCountBound 6 (1 / 2) ∈ Set.Ioo 3.04 3.05 := by
  refine Set.Ioo_subset_Ioo ?_ ?_ (isolatedCountBound_half_mem_Ioo (m := 3 / 16) (v := 27 / 128)
    (w := 135 / 128) (E := 189 / 128) (slo := 0.4592) (shi := 0.4593) (tlo := 1.12) (thi := 1.13)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> norm_num

/-- At `n = 10`, `p = 1/2` the bound is about `7.40`. -/
theorem isolatedCountBound_ten_mem_Ioo : isolatedCountBound 10 (1 / 2) ∈ Set.Ioo 7.40 7.41 := by
  refine Set.Ioo_subset_Ioo ?_ ?_ (isolatedCountBound_half_mem_Ioo (m := 5 / 256)
    (v := 325 / 16384) (w := 3105 / 16384) (E := 17225 / 16384) (slo := 0.14084) (shi := 0.140842)
    (tlo := 0.4575) (thi := 0.4576)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> norm_num

/-- At `n = 20`, `p = 1/2` the bound is about `162`. -/
theorem isolatedCountBound_twenty_mem_Ioo : isolatedCountBound 20 (1 / 2) ∈ Set.Ioo 161.9 162 := by
  refine Set.Ioo_subset_Ioo ?_ ?_ (isolatedCountBound_half_mem_Ioo (m := 5 / 131072)
    (v := 1310765 / 34359738368) (w := 24916505 / 34359738368) (E := 68726816939 / 68719476736)
    (slo := 0.0061764) (shi := 0.0061765) (tlo := 0.0276) (thi := 0.0277)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> norm_num

end TauCeti.Examples.SteinIsolatedCount

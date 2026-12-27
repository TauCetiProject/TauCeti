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
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Real.Sqrt.DecimalBounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Real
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
  `n = 6`, `10` and `20`. The distance is at most `√(2/π) + 2 μ / s`, so these values carry no
  information.
* **Fixed `p`.** There is no normal limit here: for fixed `0 < p < 1` the distance tends to
  `√(2/π)`, the distance of the unit mass at `0` from the standard normal law, since `X = 0` with
  probability tending to one.
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval SimpleGraph TauCeti.Probability Filter
open scoped Topology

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
  exact h

/-- Decimal bounds on `isolatedCountBound n (1 / 2)`, from the exact values of `μ`, `s²`, `V₁` and
of the last factor, and decimal bounds on the two square roots `s` and `√(V₁ + s²)`. -/
private theorem isolatedCountBound_half_mem_Ioo {n : ℕ} {m v w E slo shi tlo thi : ℝ}
    (hn : 0 < n) (hm₀ : 0 < m) (hv₀ : 0 < v) (hE₀ : 0 < E) (hslo : 0 < slo) (htlo : 0 < tlo)
    (hshi : 0 < shi) (hthi : 0 < thi)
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
  have hs₁ : slo < √v := lt_sqrt_of_sq_lt h₁
  have hs₂ : √v < shi := (sqrt_lt' hshi).2 h₂
  have ht₁ : tlo < √(w + v) := lt_sqrt_of_sq_lt h₃
  have ht₂ : √(w + v) < thi := (sqrt_lt' hthi).2 h₄
  have hπ₁ := sqrt_two_div_pi_gt_d6
  have hπ₂ := sqrt_two_div_pi_lt_d6
  have h2₁ := sqrt_two_gt_d6
  have h2₂ := sqrt_two_lt_d6
  have : 0 < √v := sqrt_pos.2 hv₀
  simp only [isolatedCountBound, hm, hv, hw, hE]
  rw [pow_succ √v 2, sq_sqrt hv₀.le]
  constructor <;> gcongr

/-- At `n = 6`, `p = 1/2` the bound is about `3.05`. -/
theorem isolatedCountBound_six_mem_Ioo : isolatedCountBound 6 (1 / 2) ∈ Set.Ioo 3.04 3.05 := by
  refine Set.Ioo_subset_Ioo ?_ ?_ (isolatedCountBound_half_mem_Ioo (m := 3 / 16) (v := 27 / 128)
    (w := 135 / 128) (E := 189 / 128) (slo := 0.4592) (shi := 0.4593) (tlo := 1.12) (thi := 1.13)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> norm_num

/-- At `n = 10`, `p = 1/2` the bound is about `7.40`. -/
theorem isolatedCountBound_ten_mem_Ioo : isolatedCountBound 10 (1 / 2) ∈ Set.Ioo 7.40 7.41 := by
  refine Set.Ioo_subset_Ioo ?_ ?_ (isolatedCountBound_half_mem_Ioo (m := 5 / 256)
    (v := 325 / 16384) (w := 3105 / 16384) (E := 17225 / 16384) (slo := 0.14084) (shi := 0.140842)
    (tlo := 0.4575) (thi := 0.4576)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> norm_num

/-- At `n = 20`, `p = 1/2` the bound is about `162`. -/
theorem isolatedCountBound_twenty_mem_Ioo : isolatedCountBound 20 (1 / 2) ∈ Set.Ioo 161.9 162 := by
  refine Set.Ioo_subset_Ioo ?_ ?_ (isolatedCountBound_half_mem_Ioo (m := 5 / 131072)
    (v := 1310765 / 34359738368) (w := 24916505 / 34359738368) (E := 68726816939 / 68719476736)
    (slo := 0.0061764) (shi := 0.0061765) (tlo := 0.0276) (thi := 0.0277)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;> norm_num

/-! ### Fixed edge probability -/

/-- The distance of the standardized number of isolated vertices from the standard normal law
differs from `√(2/π)`, the distance of the unit mass at `0`, by at most `2 μ / s`. -/
theorem wassersteinEDist_isolatedCount_mem_Icc {s : ℝ} (hs : 0 < s) :
    wassersteinEDist 1 (G(V, p).map fun G ↦ ((G.isolatedCount : ℝ) -
        Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) / s) (gaussianReal 0 1) ∈
      Set.Icc
        (ENNReal.ofReal
          (√(2 / π) - 2 * (Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) / s))
        (ENNReal.ofReal
          (√(2 / π) + 2 * (Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)) / s)) := by
  set μ : ℝ := Fintype.card V * (1 - p : ℝ) ^ (Fintype.card V - 1)
  have hμ₀ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (one_sub_nonneg p) _)
  set f : SimpleGraph V → ℝ := fun G ↦ ((G.isolatedCount : ℝ) - μ) / s
  have hf : Measurable f := .of_discrete
  have hint : Integrable (fun x ↦ x) (G(V, p).map f) :=
    (integrable_map_measure aestronglyMeasurable_id hf.aemeasurable).2 .of_finite
  have habs : ∫ x, |x| ∂(G(V, p).map f) ≤ 2 * μ / s := by
    rw [integral_map hf.aemeasurable (by fun_prop)]
    calc ∫ G, |f G| ∂G(V, p) ≤ ∫ G, ((G.isolatedCount : ℝ) + μ) / s ∂G(V, p) := by
          refine integral_mono .of_finite .of_finite fun G ↦ ?_
          simp only [f, abs_div, abs_of_pos hs]
          gcongr
          exact (abs_sub _ _).trans_eq (by rw [Nat.abs_cast, abs_of_nonneg hμ₀])
      _ = 2 * μ / s := by
          rw [integral_div, integral_add .of_finite .of_finite, integral_isolatedCount,
            integral_const, probReal_univ, one_smul, two_mul]
  have hlow := ofReal_sqrt_sub_integral_abs_le_wassersteinEDist_gaussianReal (G(V, p).map f) 1
  have hup := wassersteinEDist_gaussianReal_le_ofReal_sqrt_add_integral_abs hint 1
  rw [NNReal.coe_one, mul_one] at hlow hup
  exact ⟨(ENNReal.ofReal_le_ofReal (by linarith)).trans hlow,
    hup.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- **No normal limit for fixed `p`.** For fixed `0 < p < 1`, the distance of the standardized
number of isolated vertices of `G(n, p)` from the standard normal law tends to `√(2/π)`, the
distance of the unit mass at `0`. -/
theorem tendsto_wassersteinEDist_isolatedCount_of_fixed (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ wassersteinEDist 1 (G(Fin n, p).map fun G ↦ ((G.isolatedCount : ℝ) -
        n * (1 - p : ℝ) ^ (n - 1)) / √Var[fun G ↦ (G.isolatedCount : ℝ); G(Fin n, p)])
        (gaussianReal 0 1)) atTop (𝓝 (ENNReal.ofReal √(2 / π))) := by
  have hr₀ : 0 < 1 - (p : ℝ) := sub_pos.2 hp₁
  -- the mean tends to `0`
  have hμ : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - p : ℝ) ^ (n - 1)) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hr₀.le (by linarith)).div_const (1 - (p : ℝ))
    rw [zero_div] at h
    refine h.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    rw [div_eq_iff hr₀.ne', mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  have hsqrt : Tendsto (fun n : ℕ ↦ 2 * √((n : ℝ) * (1 - p : ℝ) ^ (n - 1))) atTop (𝓝 0) := by
    simpa using (hμ.sqrt).const_mul 2
  have hlow := ENNReal.tendsto_ofReal (hsqrt.const_sub √(2 / π))
  have hup := ENNReal.tendsto_ofReal (hsqrt.const_add √(2 / π))
  rw [sub_zero] at hlow
  rw [add_zero] at hup
  -- once `n p ≥ 1` the variance is at least the mean, so `2 μ / s ≤ 2 √μ`
  have key : ∀ᶠ n : ℕ in atTop, 0 < √Var[fun G ↦ (G.isolatedCount : ℝ); G(Fin n, p)] ∧
      2 * ((n : ℝ) * (1 - p : ℝ) ^ (n - 1)) / √Var[fun G ↦ (G.isolatedCount : ℝ); G(Fin n, p)] ≤
        2 * √((n : ℝ) * (1 - p : ℝ) ^ (n - 1)) := by
    filter_upwards [eventually_ge_atTop 2,
      (tendsto_natCast_atTop_atTop.atTop_mul_const hp₀).eventually_ge_atTop 1] with n hn hnp
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    have hs := sqrt_pos.2 (variance_isolatedCount_pos (V := Fin n) p hp₀ hp₁)
    have hm : 0 ≤ (n : ℝ) * (1 - p : ℝ) ^ (n - 1) := by positivity
    refine ⟨hs, ?_⟩
    rw [div_le_iff₀ hs, mul_assoc]
    nth_rw 1 [← mul_self_sqrt hm]
    gcongr
    rw [variance_isolatedCount, Fintype.card_fin]
    exact le_mul_of_one_le_right hm (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.2 hnp) (pow_nonneg hr₀.le _)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  all_goals
    filter_upwards [key] with n hn
    have h := wassersteinEDist_isolatedCount_mem_Icc (V := Fin n) p hn.1
    rw [Fintype.card_fin] at h
  · exact (ENNReal.ofReal_le_ofReal (by linarith [hn.2])).trans h.1
  · exact h.2.trans (ENNReal.ofReal_le_ofReal (by linarith [hn.2]))

end TauCeti.Examples.SteinIsolatedCount

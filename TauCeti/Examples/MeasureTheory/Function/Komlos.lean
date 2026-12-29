/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Convex.StdSimplex.Combination
import TauCeti.MeasureTheory.Function.Komlos

/-!
# Examples for the Komlós lemma with values in `[0, ∞]`

The Komlós lemma `TauCeti.komlos_ennreal` gives, for a sequence `X n` of measurable functions with
values in `[0, ∞]`, convex combinations of the tails `X n, X (n + 1), …` which converge almost
everywhere to a limit with values in `[0, ∞]`. These examples show that neither the infinite values
of the limit nor the convex combinations can be avoided.

* For the constants `X n = n`, every sequence of convex combinations of the tails tends to `∞`
  everywhere.
* For `X n = 1 + r n`, with `r n` independent random signs, no subsequence of `X n` converges
  almost everywhere, but the averages `(X n + ⋯ + X (n ^ 2 - 1)) / (n ^ 2 - n)`, which are convex
  combinations of the tails for `n ≥ 2`, tend to `1` almost everywhere.
-/

public section

open Convexity Filter Finset MeasureTheory ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.Komlos

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Constants tending to infinity -/

/-- Every sequence of convex combinations of the tails of `X n = n` tends to `∞` everywhere: the
limit in the Komlós lemma may be infinite, whatever the choice of the convex combinations. -/
theorem tendsto_top_of_mem_convexHull_natCast {Y : ℕ → Ω → ℝ≥0∞}
    (hY : ∀ n, Y n ∈ convexHull ℝ≥0∞ (Set.range fun (m : ℕ) (_ : Ω) ↦ ((n + m : ℕ) : ℝ≥0∞)))
    (ω : Ω) : Tendsto (Y · ω) atTop (𝓝 ∞) := by
  refine tendsto_nhds_top_mono' ENNReal.tendsto_nat_nhds_top fun n ↦ ?_
  have hconv : Convex ℝ≥0∞ {Z : Ω → ℝ≥0∞ | (n : ℝ≥0∞) ≤ Z ω} :=
    (convex_Ici (n : ℝ≥0∞)).is_linear_preimage (LinearMap.proj (R := ℝ≥0∞) ω).isLinear
  exact convexHull_min (Set.range_subset_iff.2 fun m ↦ by simp) hconv (hY n)

/-! ### Random signs -/

section RandomSigns

variable {r : ℕ → Ω → ℝ}

/-- No subsequence of independent random signs converges almost everywhere. -/
private theorem not_ae_tendsto_sign (hlaw : ∀ n, HasLaw (r n) rademacherMeasure P)
    (hindep : iIndepFun r P) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ¬ ∀ᵐ ω ∂P, ∃ z, Tendsto (fun n ↦ r (φ n) ω) atTop (𝓝 z) := by
  intro h
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  -- the products of consecutive terms have integral `0`, but they tend to `1`
  have hint (n : ℕ) : ∫ ω, r (φ n) ω * r (φ (n + 1)) ω ∂P = 0 := by
    rw [(hindep.indepFun (hφ n.lt_succ_self).ne).integral_fun_mul_eq_mul_integral
      (hlaw _).aemeasurable.aestronglyMeasurable (hlaw _).aemeasurable.aestronglyMeasurable,
      (hlaw _).integral_rademacherMeasure, zero_mul]
  have hlim : Tendsto (fun n ↦ ∫ ω, r (φ n) ω * r (φ (n + 1)) ω ∂P) atTop (𝓝 (∫ _, 1 ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ ((hlaw _).aemeasurable.mul (hlaw _).aemeasurable).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ ?_) ?_
    · filter_upwards [(hlaw (φ n)).ae_norm_eq_one_of_rademacherMeasure,
        (hlaw (φ (n + 1))).ae_norm_eq_one_of_rademacherMeasure] with ω h1 h2
      simp [norm_mul, h1, h2]
    · filter_upwards [h, ae_all_iff.2 fun n ↦ (hlaw n).ae_sq_eq_one_of_rademacherMeasure]
        with ω ⟨z, hz⟩ hsq
      have hz1 : z ^ 2 = 1 := tendsto_nhds_unique (hz.pow 2) (by simp [hsq])
      simpa [← hz1, sq] using hz.mul (hz.comp (tendsto_add_atTop_nat 1))
  simp [hint] at hlim

/-- For independent random signs `r n`, no subsequence of `1 + r n` converges almost everywhere:
convex combinations are needed in the Komlós lemma. -/
theorem not_ae_tendsto_one_add_sign (hlaw : ∀ n, HasLaw (r n) rademacherMeasure P)
    (hindep : iIndepFun r P) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ¬ ∀ᵐ ω ∂P, ∃ z, Tendsto (fun n ↦ ENNReal.ofReal (1 + r (φ n) ω)) atTop (𝓝 z) := by
  refine fun h ↦ not_ae_tendsto_sign hlaw hindep hφ ?_
  filter_upwards [h, ae_all_iff.2 fun n ↦ (hlaw n).ae_norm_eq_one_of_rademacherMeasure]
    with ω ⟨z, hz⟩ hr
  have hbound (n : ℕ) : -1 ≤ r n ω ∧ r n ω ≤ 1 := abs_le.1 (hr n).le
  have hz_top : z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
    le_of_tendsto' (b := ENNReal.ofReal 2) hz fun n ↦
      ENNReal.ofReal_le_ofReal (by linarith [hbound (φ n)])
  refine ⟨z.toReal - 1, (((ENNReal.tendsto_toReal hz_top).comp hz).sub_const 1).congr fun n ↦ ?_⟩
  simp [ENNReal.toReal_ofReal (show 0 ≤ 1 + r (φ n) ω by linarith [hbound (φ n)])]

/-- If the averages of the first `n` terms of a real sequence converge, the averages of its terms
of index `n ≤ k < n ^ 2` converge to the same limit. -/
private lemma tendsto_average_Ico_sq {x : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, x k) / n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Ico n (n ^ 2), x k) / ((n ^ 2 - n : ℕ) : ℝ)) atTop (𝓝 a) := by
  -- the average over `[n, n ^ 2)` is `A (n ^ 2) + (A (n ^ 2) - A n) / (n - 1)`
  have hsq : Tendsto (fun n : ℕ ↦ n ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hlim := (h.comp hsq).add (((h.comp hsq).sub h).mul hinv)
  rw [sub_self, zero_mul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hle : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  rw [sum_Ico_eq_sub _ hle, Nat.cast_sub hle]
  simp only [Function.comp_apply, Nat.cast_pow]
  field_simp
  ring

/-- For independent random signs `r n`, the averages of `1 + r k` over `n ≤ k < n ^ 2` tend to `1`
almost everywhere. -/
theorem ae_tendsto_average_one_add_sign (hlaw : ∀ n, HasLaw (r n) rademacherMeasure P)
    (hindep : iIndepFun r P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n ^ 2 - n : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ k ∈ Ico n (n ^ 2), ENNReal.ofReal (1 + r k ω)) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hint : Integrable (r 0) P := (hlaw 0).integrable_comp_rademacherMeasure id
  have hmean : ∫ ω, 1 + r 0 ω ∂P = 1 := by
    rw [integral_add (integrable_const _) hint, (hlaw 0).integral_rademacherMeasure]
    simp
  have hlln := strong_law_ae_real (fun n ω ↦ 1 + r n ω) ((integrable_const 1).add hint)
    (fun i j hij ↦ (hindep.indepFun hij).comp (measurable_const_add 1) (measurable_const_add 1))
    fun i ↦ ((hlaw i).identDistrib (hlaw 0)).comp (measurable_const_add 1)
  filter_upwards [hlln, ae_all_iff.2 fun n ↦ (hlaw n).ae_norm_eq_one_of_rademacherMeasure]
    with ω hω hr
  rw [hmean] at hω
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.tendsto_ofReal (tendsto_average_Ico_sq hω)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < n ^ 2 - n := Nat.sub_pos_of_lt (lt_self_pow₀ hn one_lt_two)
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by linarith [(abs_le.1 (hr k).le).1],
    ENNReal.div_eq_inv_mul]

end RandomSigns

/-- The averages of `X k` over `n ≤ k < n ^ 2`, for `n ≥ 2`, are convex combinations of
`X n, X (n + 1), …`. -/
theorem average_mem_convexHull (X : ℕ → Ω → ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n) :
    (fun ω ↦ ((n ^ 2 - n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Ico n (n ^ 2), X k ω) ∈
      convexHull ℝ≥0∞ (Set.range fun m ↦ X (n + m)) := by
  have hpos : n ^ 2 - n ≠ 0 := (Nat.sub_pos_of_lt (lt_self_pow₀ hn one_lt_two)).ne'
  let w : StdSimplex ℝ≥0 ℕ :=
    { weights := Finsupp.indicator (Ico n (n ^ 2)) fun _ _ ↦ ((n ^ 2 - n : ℕ) : ℝ≥0)⁻¹
      nonneg := zero_le
      total := by
        rw [Finsupp.sum_indicator_index _ fun _ _ ↦ rfl, sum_const, Nat.card_Ico, nsmul_eq_mul,
          mul_inv_cancel₀ (by exact_mod_cast hpos)] }
  convert ((convex_convexHull ℝ≥0∞ (Set.range fun m ↦ X (n + m))).lift ℝ≥0).sum_weights_smul_mem
    (w := w) (x := X) fun k hk ↦ ?_ using 1
  · ext ω
    simp only [w]
    rw [Finsupp.sum_indicator_index (h := fun k c ↦ c • X k) _ fun _ _ ↦ zero_smul _ _]
    simp only [Finset.sum_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_sum,
      ENNReal.coe_inv (Nat.cast_ne_zero.2 hpos), ENNReal.coe_natCast]
  · have hk' : k ∈ Ico n (n ^ 2) := by
      by_contra hk'
      exact hk (Finsupp.indicator_of_notMem hk' _)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 hk').1
    exact subset_convexHull ℝ≥0∞ _ (Set.mem_range_self m)

end TauCeti.Examples.Komlos

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Convex.StdSimplex.Combination
import TauCeti.Analysis.SpecificLimits.Cesaro.Tauberian
import TauCeti.Geometry.Convex.ConvexSpace.NNReal

/-!
# Examples for the Komlós lemma with values in `[0, ∞]`

The Komlós lemma `TauCeti.komlos_ennreal` gives, for an s-finite measure and a sequence `X n` of
almost everywhere measurable functions with values in `[0, ∞]`, convex combinations of the tails
`X n, X (n + 1), …` which converge almost everywhere to a limit with values in `[0, ∞]`. These
examples show that neither the infinite values of the limit nor the convex combinations can be
avoided.

* For the constants `X n = n`, every sequence of convex combinations of the tails tends to `∞`
  everywhere.
* For `X n = 1 + r n`, with `r n` pairwise independent random signs, no subsequence of `X n`
  converges almost everywhere, but the averages `(X n + ⋯ + X (n ^ 2 - 1)) / (n ^ 2 - n)`, which are
  convex combinations of the tails for `n ≥ 2`, tend to `1` almost everywhere.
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

variable {r : Ω → ℕ → ℝ} {m : ℕ}

/-- For pairwise independent random signs `r n`, no subsequence of `1 + r n` converges almost
everywhere: convex combinations are needed in the Komlós lemma. -/
theorem not_ae_tendsto_one_add_sign (hr : HasKWiseIndepSigns P r m) (hm : 2 ≤ m)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ¬ ∀ᵐ ω ∂P, ∃ z, Tendsto (fun n ↦ ENNReal.ofReal (1 + r ω (φ n))) atTop (𝓝 z) := by
  refine fun h ↦ hr.not_ae_exists_tendsto hm (fun n ↦ (hφ n.lt_succ_self).ne) ?_
  filter_upwards [h, hr.ae_forall_abs_eq_one] with ω ⟨z, hz⟩ hω
  have hbound (n : ℕ) : -1 ≤ r ω n ∧ r ω n ≤ 1 := abs_le.1 (hω n).le
  have hz_top : z ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
    le_of_tendsto' (b := ENNReal.ofReal 2) hz fun n ↦
      ENNReal.ofReal_le_ofReal (by linarith [hbound (φ n)])
  refine ⟨z.toReal - 1, (((ENNReal.tendsto_toReal hz_top).comp hz).sub_const 1).congr fun n ↦ ?_⟩
  simp [ENNReal.toReal_ofReal (show 0 ≤ 1 + r ω (φ n) by linarith [hbound (φ n)])]

/-- For pairwise independent random signs `r n`, the averages of `1 + r k` over `n ≤ k < n ^ 2`
tend to `1` almost everywhere. -/
theorem ae_tendsto_average_one_add_sign (hr : HasKWiseIndepSigns P r m) (hm : 2 ≤ m) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n ^ 2 - n : ℕ) : ℝ≥0∞)⁻¹ *
      ∑ k ∈ Ico n (n ^ 2), ENNReal.ofReal (1 + r ω k)) atTop (𝓝 1) := by
  have : IsProbabilityMeasure P := (hr.hasLaw 0).isProbabilityMeasure
  have hint : Integrable (r · 0) P := (hr.hasLaw 0).integrable_comp_rademacherMeasure id
  have hmean : ∫ ω, 1 + r ω 0 ∂P = 1 := by
    rw [integral_add (integrable_const _) hint, (hr.hasLaw 0).integral_rademacherMeasure]
    simp
  have hlln := strong_law_ae_real (fun n ω ↦ 1 + r ω n) ((integrable_const 1).add hint)
    (fun i j hij ↦ (hr.indepFun_of_two_le hm hij).comp (measurable_const_add 1)
      (measurable_const_add 1))
    fun i ↦ ((hr.hasLaw i).identDistrib (hr.hasLaw 0)).comp (measurable_const_add 1)
  filter_upwards [hlln, hr.ae_forall_abs_eq_one] with ω hω hsign
  simp only [hmean, div_eq_inv_mul, ← smul_eq_mul] at hω
  -- for `n ≥ 2` the window `[n, n ^ 2)` has at least half the length of `[0, n ^ 2)`
  have hwindow := tendsto_inv_smul_sum_Ico_of_cesaro hω (m := fun n ↦ n ^ 2 - n) tendsto_id
    (C := 2) <| by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Nat.cast_sub (Nat.le_self_pow two_ne_zero n), Nat.cast_pow, id_eq]
      nlinarith
  rw [← ENNReal.ofReal_one]
  refine (ENNReal.tendsto_ofReal hwindow).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < n ^ 2 - n := Nat.sub_pos_of_lt (lt_self_pow₀ hn one_lt_two)
  rw [id_eq, Nat.add_sub_cancel' (Nat.le_self_pow two_ne_zero n), smul_eq_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast hpos),
    ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by linarith [(abs_le.1 (hsign k).le).1]]

end RandomSigns

/-- The averages of `X k` over `n ≤ k < n ^ 2`, for `n ≥ 2`, are convex combinations of
`X n, X (n + 1), …`. -/
theorem average_mem_convexHull (X : ℕ → Ω → ℝ≥0∞) {n : ℕ} (hn : 2 ≤ n) :
    (fun ω ↦ ((n ^ 2 - n : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Ico n (n ^ 2), X k ω) ∈
      convexHull ℝ≥0∞ (Set.range fun m ↦ X (n + m)) := by
  have hlt : n < n ^ 2 := lt_self_pow₀ hn one_lt_two
  have hpos : n ^ 2 - n ≠ 0 := (Nat.sub_pos_of_lt hlt).ne'
  have : Nonempty (Ico n (n ^ 2)) := ⟨⟨n, left_mem_Ico.2 hlt⟩⟩
  convert ((convex_convexHull ℝ≥0∞ (Set.range fun m ↦ X (n + m))).lift ℝ≥0).sum_weights_smul_mem
    (w := (StdSimplex.barycenter : StdSimplex ℝ (Ico n (n ^ 2))).toNNReal)
    (x := fun k : Ico n (n ^ 2) ↦ X k) fun k _ ↦ ?_ using 1
  · ext ω
    rw [Finsupp.sum_fintype _ (fun (k : Ico n (n ^ 2)) c ↦ c • X k) fun _ ↦ zero_smul _ _]
    simp only [weights_toNNReal_barycenter_apply, Fintype.card_coe, Nat.card_Ico, Finset.sum_apply,
      Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv (Nat.cast_ne_zero.2 hpos),
      ENNReal.coe_natCast, ← mul_sum]
    rw [Finset.sum_coe_sort (Ico n (n ^ 2)) fun k ↦ X k ω]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (mem_Ico.1 k.property).1
    exact subset_convexHull ℝ≥0∞ _ ⟨m, by rw [hm]⟩

end TauCeti.Examples.Komlos

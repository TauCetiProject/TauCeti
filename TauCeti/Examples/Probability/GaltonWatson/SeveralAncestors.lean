/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.LocalLimit
public import TauCeti.Probability.GaltonWatson.SeveralAncestors
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.FirstHit
import TauCeti.Probability.LocalLimit.Stable.NormalAttraction

/-!
# Examples: the total progeny of Galton–Watson processes with several ancestors

Worked cases of the local limit theorems for the total number of vertices `|F_r|` of `r` independent
Bienaymé–Galton–Watson trees, which is also the total progeny of the Galton–Watson process started
from `r` individuals.

* Geometric offspring of parameter `½`, of variance `2` and span `1`: the total progeny of the
  process started from `r` individuals, divided by `r²`, is locally close to the Lévy law of
  scale `½`.
* Offspring law `½ δ₀ + ½ δ₂`, of variance `1` and span `2`: `n^(3/2) P(|F_r| = n)` tends to
  `2 r / √(2π)` along the `n` with the parity of `r`, and the Lévy limit fails without the parity
  condition.
* Offspring laws whose characteristic function agrees at `0`, up to `o(|t| ^ α)`, with that of a
  stable law of index `α`, any index being allowed: the estimate that is uniform in the number of
  trees, with the norming constants `n ^ (1 / α)`.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter Asymptotics TauCeti TauCeti.Probability
open unitInterval (half)
open scoped NNReal Topology

namespace TauCeti.Examples.GaltonWatsonSeveralAncestors

open GaltonWatsonLocalLimit

/-! ### Geometric offspring -/

/-- For geometric offspring of parameter `½`, of variance `2`, the total progeny `T` of the
Galton–Watson process started from `r` individuals satisfies `r² P_r(T = n) - ℓ(n / r²) → 0`
uniformly in `n`, where `ℓ` is the density of the Lévy law of scale `½`. -/
example : ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ,
    |r ^ 2 * (markovChainLaw (dirac r) (geometricMeasure half).gwKernel).real
        {x | totalProgeny x = n} - levyPDFReal 0 2⁻¹ (n / r ^ 2)| ≤ ε := by
  intro ε hε
  have hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (geometricMeasure half) :=
    memLp_two_of_variance_ne_zero .of_discrete (by simp [variance_geometricMeasure_half])
  filter_upwards [localLimit_bgwForestLaw_levyPDFReal _ offspringMean_geometricMeasure_half hν ε hε]
    with r hr n
  have h := hr n (by rw [offspringSpan_geometricMeasure_half]; exact Nat.modEq_one)
  rwa [offspringSpan_geometricMeasure_half, variance_geometricMeasure_half, Nat.cast_one, div_one,
    measureReal_def, ← markovChainLaw_gwKernel_totalProgeny_eq_bgwForestLaw, ← measureReal_def] at h

/-! ### Binary offspring -/

open GaltonWatsonConditionedTree (binary offspringMean_binary offspringSpan_binary)

/-- For the offspring law `½ δ₀ + ½ δ₂`, of span `2`, `n^(3/2) P(|F_r| = n) → 2 r / √(2π)` along the
`n` with the parity of `r`. -/
example (r : ℕ) :
    Tendsto (fun n : ℕ ↦ n * √(n : ℝ) *
        (bgwForestLaw binary r).real {F | ∑ i, (F i).vertexCount = n})
      (atTop ⊓ 𝓟 {n | n ≡ r [MOD 2]}) (𝓝 (r * (2 / √(2 * Real.pi)))) := by
  simpa [offspringSpan_binary, variance_binary] using
    tendsto_mul_sqrt_mul_bgwForestLaw binary offspringMean_binary r

/-- The congruence is needed: for the offspring law `½ δ₀ + ½ δ₂`, `r` trees never have `r² + 1`
vertices in total, while the density at `(r² + 1) / r² ∈ [1, 2]` is bounded away from `0`. -/
example : ¬ ∀ ε > 0, ∀ᶠ r : ℕ in atTop, ∀ n : ℕ,
    |r ^ 2 / 2 * (bgwForestLaw binary r).real {F | ∑ i, (F i).vertexCount = n} -
      levyPDFReal 0 1 (n / r ^ 2)| ≤ ε := by
  intro H
  have hzero (r : ℕ) :
      (bgwForestLaw binary r).real {F | ∑ i, (F i).vertexCount = (r ^ 2 + 1 : ℕ)} = 0 := by
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
    refine .inl (by_contra fun h ↦ ?_)
    have hmod := modEq_offspringSpan_of_bgwForestLaw_sum_vertexCount_ne_zero h
    rw [offspringSpan_binary, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at hmod
    have := Int.even_mul_succ_self (r : ℤ)
    push_cast at hmod
    grind
  -- On `[1, 2]` the density is bounded below by a positive constant `c`.
  set c : ℝ := √(1 / (2 * Real.pi)) * 2 ^ (-(3 / 2) : ℝ) * Real.exp (-1 / (2 * 1))
  have hc : 0 < c := by positivity
  have hlow (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2) : c ≤ levyPDFReal 0 1 x := by
    have hrpow : (2 : ℝ) ^ (-(3 / 2) : ℝ) ≤ x ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by norm_num)
    have hexp : -1 / (2 * 1) ≤ -1 / (2 * x) := by
      rw [neg_div, neg_div]
      gcongr
    rw [levyPDFReal_of_lt (one_pos.trans_le h1), sub_zero]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by positivity)) (Real.exp_le_exp.2 hexp)
      (by positivity) (by positivity)
  obtain ⟨r, hr, hr0⟩ := ((H _ (half_pos hc)).and (eventually_gt_atTop 0)).exists
  have h := hr (r ^ 2 + 1)
  rw [hzero, mul_zero, zero_sub, abs_neg] at h
  have hr1 : (1 : ℝ) ≤ r ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hr0)
  have hlow' := hlow (((r ^ 2 + 1 : ℕ) : ℝ) / r ^ 2)
    (by rw [le_div_iff₀ (by positivity)]; push_cast; linarith)
    (by rw [div_le_iff₀ (by positivity)]; push_cast; linarith)
  linarith [(le_abs_self _).trans h]

/-! ### Offspring laws attracted by a stable law -/

/-- Let `ν` be an offspring law of span `d` charging `0`, that is, with finite trees possible, and
suppose that the characteristic function of `ξ - 1`, for `ξ` of law `ν`, agrees with that of a
stable law of index `α` and positive scale up to `o(|t| ^ α)` at `0`. With `f` the density of the
stable law and `b n` its centering constants,
`|(n^(1/α) / d) n P(|F_r| = n) - r f((-r - b n) / n^(1/α))| ≤ ε r` for large `n`, uniformly over the
`r ≡ n (mod d)`. -/
example {α β m : ℝ} {s : ℝ≥0} (hs : 0 < s) (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : ν {0} ≠ 0)
    (hφ : (fun t ↦ charFun (ν.map fun k : ℕ ↦ (k : ℝ) - 1) t - charFun (stableMeasure α β s m) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≡ r [MOD ν.offspringSpan] →
      |(n : ℝ) ^ α⁻¹ / ν.offspringSpan * n *
          (bgwForestLaw ν r).real {F | ∑ i, (F i).vertexCount = n} -
        r * stablePDFReal α β s m ((-r - stableCentering α β s m n) / (n : ℝ) ^ α⁻¹)| ≤ ε * r := by
  intro ε hε
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℤ) - 1) .of_discrete
  have hlaw := ((ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℝ) - 1) .of_discrete).map_eq 0
  -- The span is `0` only for `δ₀`, whose characteristic function does not decay at `0`.
  have hd : ν.offspringSpan ≠ 0 := fun hd ↦ by
    have hae : (fun k : ℕ ↦ (k : ℝ) - 1) =ᵐ[ν] fun _ ↦ -1 := ae_iff_of_countable.2 fun k hk ↦ by
      simp [offspringSpan_eq_zero_iff.1 hd k hk]
    rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul] at hφ
    obtain ⟨t, ht, ht0⟩ := ((eventually_norm_le_exp_of_isLittleO_sub_charFun_stableMeasure hs
      (by simp) hφ).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    have hlt : 0 < (s : ℝ) ^ α / 2 * |t| ^ α := by
      have := abs_pos.2 ht0
      positivity
    have hone : ‖charFun (dirac (-1 : ℝ)) t‖ = 1 := by
      simp [charFun_dirac, Complex.norm_exp]
    rw [hone, Real.one_le_exp_iff] at ht
    linarith
  have hloc := iIndepFun.localLimit_lattice_of_isLittleO_sub_charFun_stableMeasure
    (X := fun i (x : ℕ → ℕ) ↦ (x i : ℤ) - 1) hiid.iIndepFun (fun i ↦ hiid.identDistrib i 0)
    (hasMaximalSpan_map_sub_one_eval_infinitePi h0 hd 0) hs (α := α) (β := β) (m := m) (by
      simpa [← hlaw, Function.comp_def] using hφ)
  filter_upwards [iIndepFun.localLimit_firstHit_of_localLimit
    (Y := fun i (x : ℕ → ℕ) ↦ (x i : ℤ) - 1) hiid.iIndepFun (fun i ↦ hiid.identDistrib i 0)
    (ae_of_all _ fun x ↦ by omega) hloc ε hε] with n hn r hr
  have h := hn r (by simpa [← sub_eq_add_neg] using Nat.modEq_iff_dvd.1 hr)
  rwa [measureReal_def, bgwForestLaw_sum_vertexCount_eq_firstHit, ← measureReal_def]

end TauCeti.Examples.GaltonWatsonSeveralAncestors

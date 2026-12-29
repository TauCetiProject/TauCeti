/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.LocalLimit.Basic
public import TauCeti.Probability.GaltonWatson.SeveralAncestors
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.Stable.NormalAttraction

/-!
# Examples: the total progeny of Galton–Watson processes with several ancestors

Worked cases of the local limit theorems for the total number of vertices `|F_r|` of `r` independent
Bienaymé–Galton–Watson trees, which is also the total progeny of the Galton–Watson process started
from `r` individuals.

* Offspring law `½ δ₀ + ½ δ₂`, of variance `1` and span `2`: `n^(3/2) P(|F_r| = n)` tends to
  `2 r / √(2π)` along the `n` with the parity of `r`.
* Offspring laws whose characteristic function agrees at `0`, up to `o(|t| ^ α)`, with that of a
  stable law of index `α`, any index being allowed: the estimate that is uniform in the number of
  trees, with the norming constants `n ^ (1 / α)`.
-/

public section

open MeasureTheory Measure ProbabilityTheory Filter Asymptotics TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.GaltonWatsonSeveralAncestors

open GaltonWatsonLocalLimit

/-! ### Binary offspring -/

open GaltonWatsonConditionedTree (binary offspringMean_binary offspringSpan_binary)

/-- For the offspring law `½ δ₀ + ½ δ₂`, of span `2`, `n^(3/2) P(|F_r| = n) → 2 r / √(2π)` along the
`n` with the parity of `r`. -/
example (r : ℕ) :
    Tendsto (fun n : ℕ ↦ n * √(n : ℝ) *
        (bgwForestLaw binary r).real {F | ∑ i, (F i).vertexCount = n})
      (atTop ⊓ 𝓟 {n | n ≡ r [MOD 2]}) (𝓝 (r * (2 / √(2 * Real.pi)))) := by
  simpa [offspringSpan_binary, variance_binary] using
    tendsto_mul_sqrt_mul_bgwForestLaw_sum_vertexCount binary offspringMean_binary r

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
  exact localLimit_bgwForestLaw_sum_vertexCount_of_localLimit (by simpa using hloc)

end TauCeti.Examples.GaltonWatsonSeveralAncestors

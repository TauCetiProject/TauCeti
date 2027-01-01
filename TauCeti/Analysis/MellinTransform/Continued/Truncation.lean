/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.MellinTransform.Continued.Basic
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Continued Mellin transforms of truncations (DLMF 2.5.27–2.5.28)

Let `f` have the terms `∑_{k<n} b_k t^{-β_k}` of an expansion at `+∞` subtracted. The continued
Mellin transform `TauCeti.mellinContAtTop f b β n` is the sum of the Mellin transform of the
truncation `(Ioc 0 1).indicator f` and of the continued transform of the truncation
`(Ioi 1).indicator f`. The latter is the Mellin transform of the truncation at every point to the
left of all the exponents `β_k`, `k < n`, where the remainder integral converges absolutely.

## Main results

* `TauCeti.mellinContAtTop_indicator_Ioi_eq_integral_sub_sum`: the continued transform of
  `(Ioi 1).indicator f`, written out (DLMF 2.5.27).
* `TauCeti.mellin_indicator_Ioc_add_mellinContAtTop_indicator_Ioi`: the continued transform of `f`
  as the sum over the two truncations (DLMF 2.5.28).
* `TauCeti.hasMellin_indicator_Ioi_mellinContAtTop`: the continued transform of
  `(Ioi 1).indicator f` is its Mellin transform to the left of the subtracted exponents.

* `TauCeti.analyticAt_mellinContAtTop_indicator_Ioi` gives analyticity of the continued
  tail transform away from the subtracted poles.
* `TauCeti.hasMellin_indicator_Ioi_mellinContAtTop_of_isBigO` gives a growth criterion for
  convergence to the continued transform.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §2.5(ii),
  <https://dlmf.nist.gov/2.5.ii>.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℝ → E} {b : ℕ → E}
  {β : ℕ → ℂ} {n : ℕ} {z : ℂ}

/-- **DLMF 2.5.27.** The continuation of the Mellin transform of the truncation
`(Ioi 1).indicator f` through `n` terms of an expansion at `+∞`, written out:
`∫₁^∞ t^{z-1} (f(t) - ∑_{k<n} b_k t^{-β_k}) dt - ∑_{k<n} b_k/(z - β_k)`. -/
theorem mellinContAtTop_indicator_Ioi_eq_integral_sub_sum (f : ℝ → E) (b : ℕ → E) (β : ℕ → ℂ)
    (n : ℕ) (z : ℂ) :
    mellinContAtTop ((Ioi 1).indicator f) b β n z =
      (∫ t : ℝ in Ioi 1, (t : ℂ) ^ (z - 1) •
        (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k)) -
        ∑ k ∈ Finset.range n, (z - β k)⁻¹ • b k := by
  rw [mellinContAtTop_indicator_Ioi, mellinContAtTop_def]
  abel

/-- **DLMF 2.5.28.** The continued transform of `f` is the Mellin transform of the truncation
`(Ioc 0 1).indicator f` plus the continued transform of `(Ioi 1).indicator f`. -/
theorem mellin_indicator_Ioc_add_mellinContAtTop_indicator_Ioi (f : ℝ → E) (b : ℕ → E)
    (β : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    mellin ((Ioc 0 1).indicator f) z + mellinContAtTop ((Ioi 1).indicator f) b β n z =
      mellinContAtTop f b β n z := by
  rw [mellinContAtTop_indicator_Ioi, mellin_indicator_of_subset_Ioi f measurableSet_Ioc
    Ioc_subset_Ioi_self, add_sub_cancel]

/-- To the left of all exponents `β_k`, `k < n`, and where the remainder integral over `(1, ∞)`
converges absolutely, the Mellin transform of the truncation `(Ioi 1).indicator f` converges
absolutely and equals its continuation through `n` terms. Only the remainder after `n` terms
enters, so no order of the `Re β_k` is assumed. -/
theorem hasMellin_indicator_Ioi_mellinContAtTop [CompleteSpace E]
    (h1 : IntegrableOn (fun t : ℝ ↦
      (t : ℂ) ^ (z - 1) • (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k)) (Ioi 1))
    (hz : ∀ k < n, z.re < (β k).re) :
    HasMellin ((Ioi 1).indicator f) z (mellinContAtTop ((Ioi 1).indicator f) b β n z) := by
  have hre (k : ℕ) (hk : k ∈ Finset.range n) : (z + -β k).re < 0 := by
    simpa using hz k (Finset.mem_range.mp hk)
  have hi (k : ℕ) (hk : k ∈ Finset.range n) :=
    integrableOn_Ioi_cpow_smul_cpow_smul (hre k hk) (b k)
  have hsplit : (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • f t) = fun t : ℝ ↦
      (t : ℂ) ^ (z - 1) • (f t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) +
        ∑ k ∈ Finset.range n, (t : ℂ) ^ (z - 1) • ((t : ℂ) ^ (-β k) • b k) := by
    funext t
    rw [smul_sub, Finset.smul_sum, sub_add_cancel]
  refine ⟨(mellinConvergent_indicator_Ioi_iff zero_le_one).mpr ?_, ?_⟩
  · rw [hsplit]
    exact h1.add (integrable_finsetSum _ hi)
  · rw [mellin_indicator_Ioi _ zero_le_one, hsplit, integral_add h1 (integrable_finsetSum _ hi),
      integral_finsetSum _ hi, mellinContAtTop_indicator_Ioi_eq_integral_sub_sum,
      sub_eq_add_neg (∫ _ in _, _), ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [integral_Ioi_cpow_smul_cpow_smul (hre k hk), sub_eq_add_neg z]

open Asymptotics Filter Topology

variable {h : ℝ → E}

/-- To the left of `β_0, …, β_n`, the continued transform of `(Ioi 1).indicator h` is its Mellin
transform. -/
theorem hasMellin_indicator_Ioi_mellinContAtTop_of_isBigO [CompleteSpace E]
    (hh : LocallyIntegrableOn h (Ioi 0))
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n)) {z : ℂ} (hz : ∀ k ≤ n, z.re < (β k).re) :
    HasMellin ((Ioi 1).indicator h) z (mellinContAtTop ((Ioi 1).indicator h) b β n z) :=
  hasMellin_indicator_Ioi_mellinContAtTop (integrableOn_Ioi_cpow_smul_of_isBigO
    (hh.sub (locallyIntegrableOn_sum_cpow_smul _ b n))
      (hn.trans_ofReal_cpow_rpow (eventually_gt_atTop 0) (neg_re _)) (hz n le_rfl))
    fun k hk ↦ hz k hk.le

/-- The continued transform of `(Ioi 1).indicator h` is analytic on `Re z < Re β_n` off the points
`β_k`, `k < n`. -/
theorem analyticAt_mellinContAtTop_indicator_Ioi
    (hn : (fun t : ℝ ↦ h t - ∑ k ∈ Finset.range n, (t : ℂ) ^ (-β k) • b k) =O[atTop]
      fun t ↦ (t : ℂ) ^ (-β n)) {z : ℂ} (hz : z.re < (β n).re) (hzβ : ∀ k < n, z ≠ β k) :
    AnalyticAt ℂ (mellinContAtTop ((Ioi 1).indicator h) b β n) z := by
  rw [funext (mellinContAtTop_indicator_Ioi_eq_integral_sub_sum h b β n)]
  exact Contour.analyticAt_sub_sum (Finset.range n) (analyticAt_integral_Ioi_cpow_smul_of_isBigO
    (hn.trans_ofReal_cpow_rpow (eventually_gt_atTop 0) (neg_re _)) hz)
    fun k hk ↦ hzβ k (Finset.mem_range.mp hk)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Limit

/-!
# Weighted cross variation of a coordinate vector Brownian motion

For a coordinate vector pre-Brownian motion `B` relative to a filtration and an adapted real
process `H` with almost surely continuous paths, the left-weighted cross sums

`∑ₖ H(tₖ) (Bᵢ(tₖ₊₁) - Bᵢ(tₖ)) (Bⱼ(tₖ₊₁) - Bⱼ(tₖ))`

along deterministic grids with vanishing mesh converge in probability to `∫ H` when `i = j` and
to `0` when `i ≠ j`
(`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_mul_sub`).
These are the second-order terms in the partition proof of the multidimensional Itô formula.

For `i ≠ j` the proof polarizes: `(Bᵢ ± Bⱼ) / √2` are again pre-Brownian motions relative to the
filtration (`IsFilteredPreBrownianVector.isFilteredPreBrownianReal_sum_mul`), and the product of
increments is half the difference of their squared increments. No continuity of `B` and no moment
bound on `H` is needed.

## References

* I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open Finset hiding Iic mem_Iic
open scoped Topology NNReal

namespace TauCeti.Probability.IsFilteredPreBrownianVector

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ι → ℝ≥0 → Ω → ℝ}

/-- For distinct coordinates `i ≠ j` and `s ^ 2 = 1`, the combination `c Bᵢ + s c Bⱼ` with
`c ^ 2 = 1 / 2` is a pre-Brownian motion relative to the filtration. -/
private theorem isFilteredPreBrownianReal_pair [Finite ι]
    (hB : IsFilteredPreBrownianVector ℱ B P) {i j : ι} (hij : i ≠ j) {c s : ℝ}
    (hc : c ^ 2 = 1 / 2) (hs : s ^ 2 = 1) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ c * B i t ω + s * c * B j t ω) P := by
  classical
  have := Fintype.ofFinite ι
  let u : ι → ℝ := fun k ↦ if k = i then c else if k = j then s * c else 0
  have hsum (g : ι → ℝ) : ∑ k, u k * g k = c * g i + s * c * g j := by
    rw [Fintype.sum_eq_add i j hij fun k hk ↦ by simp [u, hk.1, hk.2]]
    simp [u, hij.symm]
  have hu : ∑ k, u k ^ 2 = 1 := by
    rw [Fintype.sum_eq_add i j hij fun k hk ↦ by simp [u, hk.1, hk.2]]
    simp only [u, ↓reduceIte, hij.symm]
    linear_combination (1 + s ^ 2) * hc + hs / 2
  simpa only [hsum fun k ↦ B k _ _] using hB.isFilteredPreBrownianReal_sum_mul hu

/-- **Weighted cross variation of a vector Brownian motion.** For an adapted process `H` with
almost surely continuous paths, the left-weighted sums of the products of the increments of the
coordinates `i` and `j` converge in probability to the samplewise time integral of `H` if `i = j`,
and to `0` otherwise. The grids are deterministic, may repeat dates and need not be nested.
Neither continuity of `B` nor any moment bound on `H` is assumed. -/
theorem tendstoInMeasure_sum_mul_mul_sub [Finite ι] [DecidableEq ι]
    (hB : IsFilteredPreBrownianVector ℱ B P)
    {H : ℝ≥0 → Ω → ℝ} (hH : ∀ u, Measurable[ℱ u] (H u))
    (hcont : ∀ᵐ ω ∂P, Continuous (H · ω)) {a b : ℝ≥0}
    {κ : Type*} {l : Filter κ} {n : κ → ℕ} {t : κ → ℕ → ℝ≥0}
    (ht : ∀ k, MonotoneOn (t k) (Iic (n k)))
    (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (n k) = b)
    {δ : κ → ℝ}
    (hmesh : ∀ k m, m < n k → (t k (m + 1) : ℝ) - t k m ≤ δ k)
    (hlim : Tendsto δ l (𝓝 0)) (i j : ι) :
    TendstoInMeasure P (fun k ω ↦ ∑ m ∈ range (n k), H (t k m) ω *
        ((B i (t k (m + 1)) ω - B i (t k m) ω) * (B j (t k (m + 1)) ω - B j (t k m) ω))) l
      (fun ω ↦ if i = j then ∫ u in (a : ℝ)..b, H u.toNNReal ω else 0) := by
  rcases eq_or_ne i j with rfl | hij
  · simpa only [↓reduceIte, ← sq] using
      (hB.isFilteredPreBrownianReal i).tendstoInMeasure_sum_mul_sq_sub_of_continuous hH hcont
        ht ha hb hmesh hlim
  -- Polarization through the normalized sum and difference of the two coordinates.
  set c : ℝ := √(1 / 2)
  have hc : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hlimit (s : ℝ) (hs : s ^ 2 = 1) :=
    (isFilteredPreBrownianReal_pair hB hij hc hs).tendstoInMeasure_sum_mul_sq_sub_of_continuous
      hH hcont ht ha hb hmesh hlim
  refine (((hlimit 1 (one_pow 2)).sub (hlimit (-1) (by norm_num))).const_smul
    (1 / 2 : ℝ)).congr_left (fun k ↦ ae_of_all _ fun ω ↦ ?_) |>.congr_right
    (ae_of_all _ fun ω ↦ by simp [hij])
  simp only [smul_eq_mul, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  linear_combination (2 * H (t k m) ω * (B i (t k (m + 1)) ω - B i (t k m) ω) *
    (B j (t k (m + 1)) ω - B j (t k m) ω)) * hc

end TauCeti.Probability.IsFilteredPreBrownianVector

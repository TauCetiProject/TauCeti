/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
public import TauCeti.Probability.Process.Stratonovich

/-!
# Brownian Stratonovich symmetric sums

For Brownian motion `B` and a `C¹` function `h` with primitive `H`, the symmetric-endpoint sums
`Σ (h(B_{tᵢ}) + h(B_{tᵢ₊₁})) / 2 * (B_{tᵢ₊₁} - B_{tᵢ})` along deterministic partitions of
`[a, b]` with vanishing mesh converge in probability to `H(B_b) - H(B_a)`. So the Brownian
Stratonovich integral `∫ h(B) ∘ dB` satisfies the ordinary chain rule, with no second-order
term. For `h = id` the limit is `(B_b² - B_a²) / 2`.

The partitions need not be nested and may repeat dates. Only the Brownian laws and almost-sure
continuity of the paths are used, through the convergence of the Brownian quadratic sums to the
elapsed time; no filtration and no stochastic integral is involved.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter V, §5.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace ProbabilityTheory.IsBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **Brownian Stratonovich symmetric sums.** For a `C¹` function `h` with primitive `H`, along
nondecreasing grids from `a` to `b` whose mesh tends to zero, the symmetric-endpoint sums
`Σ (h(B_{tᵢ}) + h(B_{tᵢ₊₁})) / 2 * (B_{tᵢ₊₁} - B_{tᵢ})` converge in probability to
`H(B_b) - H(B_a)`. The grids may repeat dates and need not be nested. -/
theorem tendstoInMeasure_stratonovich_symmetric_sum (hB : IsBrownianReal B P)
    {h H : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hH : ∀ y, HasDerivAt H (h y) y)
    {N : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0} {a b : ℝ≥0} {δ : ℕ → ℝ}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (ha : ∀ k, grid k 0 = a) (hb : ∀ k, grid k (N k) = b)
    (hmesh : ∀ k, ∀ i < N k, (grid k (i + 1) : ℝ) - grid k i ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ i ∈ Finset.range (N k),
        (h (B (grid k i) ω) + h (B (grid k (i + 1)) ω)) / 2 *
          (B (grid k (i + 1)) ω - B (grid k i) ω))
      atTop (fun ω ↦ H (B b ω) - H (B a ω)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hmem (k i : ℕ) (hi : i ≤ N k) : grid k i ∈ Icc a b :=
    ⟨ha k ▸ hgrid k (Nat.zero_le (N k)) hi (Nat.zero_le i),
      hb k ▸ hgrid k hi (mem_Iic.2 le_rfl) hi⟩
  have hQ := hB.toIsPreBrownianReal.tendstoInMeasure_quadraticSum
    (grid := fun k (i : Fin (N k + 1)) ↦ grid k i) (a := a) (b := b)
    (fun k i j hij ↦ hgrid k (by simpa using i.isLt) (by simpa using j.isLt) hij)
    (by simp [ha]) (by simp [hb]) (fun k i ↦ by simpa using hmesh k i i.isLt) hδ
  refine TauCeti.Probability.tendstoInMeasure_stratonovich_symmetric_sum
    (hB.cont.mono fun _ hω ↦ hω.continuousOn) hh hH
    (fun _ _ _ ↦ (hB.aemeasurable _).aestronglyMeasurable) hmem ha hb (fun k i hi ↦ ?_) hδ
    (A := fun _ ↦ (b : ℝ) - a) ?_
  · rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2
      (hgrid k hi.le hi (Nat.le_succ i))))]
    exact hmesh k i hi
  · simpa only [TauCeti.Probability.quadraticSum_def, Fin.val_succ, Fin.val_castSucc,
      Finset.sum_range] using hQ

end ProbabilityTheory.IsBrownianReal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.Taylor.Trapezoidal

/-!
# Stratonovich symmetric sums of a continuous process

Let `X` be a real process whose paths are almost surely continuous on `[a, b]`, and let `h` be
`C¹` with primitive `H`. Along deterministic grids of `[a, b]` with vanishing mesh, suppose the
sums of squared increments of `X` converge in probability to a finite limit, as they do for
continuous semimartingales. Then the symmetric-endpoint sums
`Σ (h(X_{tᵢ}) + h(X_{tᵢ₊₁})) / 2 * (X_{tᵢ₊₁} - X_{tᵢ})` converge in probability to
`H(X_b) - H(X_a)`: the Stratonovich integral of `h(X)` against `X` obeys the ordinary chain
rule.

Each step contributes the trapezoidal residual of `H`, which is `o((X_{tᵢ₊₁} - X_{tᵢ})²)`
uniformly on the compact range of the path, so the residuals sum to an error controlled by the
quadratic sums. The limit is identified without constructing a stochastic integral and without
any filtration or martingale hypothesis; the grids need not be nested or ordered. The passage
from pathwise estimates to convergence in probability is the subsequence argument of
`ProbabilityTheory.IsBrownianReal.tendstoInMeasure_sum_sub_taylorWithinEval_two_param`.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter V, §5.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **The Stratonovich chain rule along partitions.** Let `X` have measurable values at the grid
points and paths almost surely continuous on `[a, b]`, and let `h` be `C¹` with primitive `H`. If
the quadratic sums of `X` along grids of `[a, b]` from `a` to `b` with vanishing mesh converge in
probability to a real limit, then the symmetric-endpoint sums
`Σ (h(X_{tᵢ}) + h(X_{tᵢ₊₁})) / 2 * (X_{tᵢ₊₁} - X_{tᵢ})` converge in probability to
`H(X_b) - H(X_a)`. -/
theorem tendstoInMeasure_stratonovich_symmetric_sum [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc a b))
    {h H : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hH : ∀ y, HasDerivAt H (h y) y)
    {N : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (hX : ∀ k, ∀ i ≤ N k, AEStronglyMeasurable (X (grid k i)) P)
    (hgrid : ∀ k, ∀ i ≤ N k, grid k i ∈ Icc a b) (ha : ∀ k, grid k 0 = a)
    (hb : ∀ k, grid k (N k) = b)
    (hmesh : ∀ k, ∀ i < N k, dist (grid k (i + 1)) (grid k i) ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) {A : Ω → ℝ}
    (hQ : TendstoInMeasure P (fun k ω ↦ ∑ i ∈ Finset.range (N k),
      (X (grid k (i + 1)) ω - X (grid k i) ω) ^ 2) atTop A) :
    TendstoInMeasure P (fun k ω ↦ ∑ i ∈ Finset.range (N k),
        (h (X (grid k i) ω) + h (X (grid k (i + 1)) ω)) / 2 *
          (X (grid k (i + 1)) ω - X (grid k i) ω))
      atTop (fun ω ↦ H (X b ω) - H (X a ω)) := by
  have hderiv : deriv H = h := funext fun y ↦ (hH y).deriv
  have hH2 : ContDiff ℝ 2 H := by
    rw [← one_add_one_eq_two, contDiff_succ_iff_deriv, hderiv]
    exact ⟨fun y ↦ (hH y).differentiableAt, by simp, hh⟩
  have hm (k : ℕ) : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.range (N k),
      (h (X (grid k i) ω) + h (X (grid k (i + 1)) ω)) / 2 *
        (X (grid k (i + 1)) ω - X (grid k i) ω)) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦
      (show Continuous fun p : ℝ × ℝ ↦ (h p.1 + h p.2) / 2 * (p.2 - p.1) by
        have := hh.continuous; fun_prop).comp_aestronglyMeasurable
        ((hX k i (Finset.mem_range.1 hi).le).prodMk (hX k (i + 1) (Finset.mem_range.1 hi)))
  -- On a further subsequence the quadratic sums converge almost surely, hence are eventually
  -- bounded pathwise, and the deterministic trapezoidal estimate applies to each such path.
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).2
  intro φ hφ
  obtain ⟨ψ, hψ, hQae⟩ := (hQ.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hcont, hQae] with ω hc hQω
  have hk : Tendsto (fun j ↦ φ (ψ j)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have key := TauCeti.tendsto_sum_trapezoidal_sub_of_continuousOn (f := H) (g := (X · ω))
    (fun _ _ ↦ hH2.contDiffAt) isCompact_Icc hc (l := atTop) (n := fun j ↦ N (φ (ψ j)))
    (t := fun j ↦ grid (φ (ψ j))) (δ := fun j ↦ δ (φ (ψ j))) (K := A ω + 1)
    (Eventually.of_forall fun j ↦ hgrid _) (Eventually.of_forall fun j ↦ hmesh _) (hδ.comp hk)
    (((tendsto_order.1 hQω).2 _ (lt_add_one _)).mono fun _ hj ↦ hj.le)
  simp only [hderiv, ha, hb] at key
  exact tendsto_sub_nhds_zero_iff.1 key

end TauCeti.Probability

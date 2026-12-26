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
import TauCeti.Analysis.Calculus.Taylor.Partitions
import TauCeti.Analysis.Calculus.Taylor.Trapezoidal
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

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
`ProbabilityTheory.IsBrownianReal.tendstoInMeasure_sum_sub_taylorWithinEval_two_param`. It is
stated once for any continuous residual that is uniformly `o((y - x)²)` on compact sets, summed
with bounded deterministic coefficients, in
`TauCeti.Probability.tendstoInMeasure_sum_mul_of_forall_abs_le_mul_sq`.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter V, §5.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Residuals controlled by the quadratic sums vanish.** Let `X` have measurable values at the
grid points and paths almost surely continuous on `[a, b]`, and let the continuous residual `r` be
uniformly `o((y - x) ^ 2)` for steps starting in any compact set. If the quadratic sums of `X`
along grids of `[a, b]` with vanishing mesh converge in probability to a real limit, then the sums
`Σ cᵢ r(X_{tᵢ}, X_{tᵢ₊₁})` with uniformly bounded deterministic coefficients converge in probability
to `0`. -/
theorem tendstoInMeasure_sum_mul_of_forall_abs_le_mul_sq [IsFiniteMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {a b : ℝ≥0} (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc a b))
    {r : ℝ → ℝ → ℝ} (hrc : Continuous fun p : ℝ × ℝ ↦ r p.1 p.2)
    (hr : ∀ K : Set ℝ, IsCompact K → ∀ ε > 0, ∃ η > 0, ∀ x ∈ K, ∀ y, |y - x| < η →
      |r x y| ≤ ε * (y - x) ^ 2)
    {N : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0} {δ : ℕ → ℝ}
    (hX : ∀ k, ∀ i ≤ N k, AEStronglyMeasurable (X (grid k i)) P)
    (hgrid : ∀ k, ∀ i ≤ N k, grid k i ∈ Icc a b)
    (hmesh : ∀ k, ∀ i < N k, dist (grid k (i + 1)) (grid k i) ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) {A : Ω → ℝ}
    (hQ : TendstoInMeasure P (fun k ω ↦ ∑ i ∈ Finset.range (N k),
      (X (grid k (i + 1)) ω - X (grid k i) ω) ^ 2) atTop A)
    {c : ℕ → ℕ → ℝ} {C : ℝ} (hc : ∀ k, ∀ i < N k, |c k i| ≤ C) :
    TendstoInMeasure P (fun k ω ↦ ∑ i ∈ Finset.range (N k),
      c k i * r (X (grid k i) ω) (X (grid k (i + 1)) ω)) atTop (fun _ ↦ 0) := by
  have hm (k : ℕ) : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.range (N k),
      c k i * r (X (grid k i) ω) (X (grid k (i + 1)) ω)) P :=
    Finset.aestronglyMeasurable_fun_sum _ fun i hi ↦ aestronglyMeasurable_const.mul
      (hrc.comp_aestronglyMeasurable
        ((hX k i (Finset.mem_range.1 hi).le).prodMk (hX k (i + 1) (Finset.mem_range.1 hi))))
  -- On a further subsequence the quadratic sums converge almost surely, hence are eventually
  -- bounded pathwise, and the deterministic residual estimate applies to each such path.
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).2
  intro φ hφ
  obtain ⟨ψ, hψ, hQae⟩ := (hQ.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hcont, hQae] with ω hω hQω
  have hk : Tendsto (fun j ↦ φ (ψ j)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hsum := TauCeti.tendsto_sum_of_forall_abs_le_mul_sq_of_continuousOn
    (r := fun x y ↦ |r x y|) (fun ε hε ↦ by
      simpa only [abs_abs] using hr _ (isCompact_Icc.image_of_continuousOn hω) ε hε)
    isCompact_Icc hω (n := fun j ↦ N (φ (ψ j))) (t := fun j ↦ grid (φ (ψ j)))
    (δ := fun j ↦ δ (φ (ψ j))) (K := A ω + 1)
    (Eventually.of_forall fun j ↦ hgrid _) (Eventually.of_forall fun j ↦ hmesh _) (hδ.comp hk)
    (((tendsto_order.1 hQω).2 _ (lt_add_one _)).mono fun _ hj ↦ hj.le)
  refine squeeze_zero_norm (fun j ↦ (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (Finset.mul_sum ..).symm)
    (by simpa using hsum.const_mul C)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc _ i (Finset.mem_range.1 hi)) (abs_nonneg _)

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
  -- The symmetric-endpoint sums are the endpoint increment of `H` plus the trapezoidal residuals.
  have hres := tendstoInMeasure_sum_mul_of_forall_abs_le_mul_sq hcont
    (r := fun x y ↦ (h x + h y) / 2 * (y - x) - (H y - H x))
    (by have := hh.continuous; have := hH2.continuous; fun_prop)
    (fun K hK ε hε ↦ by
      simpa only [hderiv] using TauCeti.exists_pos_forall_abs_trapezoidal_sub_le_of_isCompact
        (fun _ _ ↦ hH2.contDiffAt) hK hε)
    hX hgrid hmesh hδ hQ (c := fun _ _ ↦ 1) (C := 1) (fun _ _ _ ↦ by simp)
  refine (hres.add (tendstoInMeasure_const fun ω ↦ H (X b ω) - H (X a ω))).congr
    (fun k ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ zero_add _)
  rw [← ha k, ← hb k, ← Finset.sum_range_sub fun i ↦ H (X (grid k i) ω),
    ← Finset.sum_add_distrib]
  simp

end TauCeti.Probability

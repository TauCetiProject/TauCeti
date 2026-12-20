/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
public import TauCeti.Probability.Process.Stratonovich
import TauCeti.Analysis.Calculus.Taylor.Trapezoidal
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Limit
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# Brownian Stratonovich sums

For Brownian motion `B` and a `C¹` function `h` with primitive `H`, the symmetric-endpoint sums
`Σ (h(B_{tᵢ}) + h(B_{tᵢ₊₁})) / 2 * (B_{tᵢ₊₁} - B_{tᵢ})` along deterministic partitions of
`[a, b]` with vanishing mesh converge in probability to `H(B_b) - H(B_a)`. So the Brownian
Stratonovich integral `∫ h(B) ∘ dB` satisfies the ordinary chain rule, with no second-order
term. For `h = id` the limit is `(B_b² - B_a²) / 2`. Only the Brownian laws and almost-sure
continuity of the paths are used, through the convergence of the Brownian quadratic sums to the
elapsed time; no filtration and no stochastic integral is involved.

The temporal-midpoint sums `Σ h(B_{(tᵢ + tᵢ₊₁) / 2}) * (B_{tᵢ₊₁} - B_{tᵢ})` have the same limit.
Splitting each increment at the midpoint compares them with the symmetric-endpoint sums of the
grid refined by the midpoints. The difference is half the alternating sum, over the refined
cells, of `(h(B_{sⱼ₊₁}) - h(B_{sⱼ}))(B_{sⱼ₊₁} - B_{sⱼ})`, which is `h'(B_{sⱼ})` times the squared
increment up to `o` of the quadratic sums. The Brownian squared increments of a left half cell and
of the following right half cell have the same mean, so the alternating sum vanishes. This uses
the Brownian increment laws, not only path continuity and quadratic variation: for a Brownian
motion run along a deterministic clock that gives the two halves of a cell unequal elapsed times,
the midpoint limit can differ.

In both theorems the partitions need not be nested and may repeat dates.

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
  exact TauCeti.Probability.tendstoInMeasure_stratonovich_symmetric_sum
    (hB.cont.mono fun _ hω ↦ hω.continuousOn) hh hH
    (fun _ _ _ ↦ (hB.aemeasurable _).aestronglyMeasurable) hmem ha hb
    (fun k _ hi ↦ NNReal.dist_succ_le_of_monotoneOn (hgrid k) (hmesh k) hi) hδ
    (hB.toIsPreBrownianReal.tendstoInMeasure_sum_range_sub_sq hgrid ha hb hmesh hδ)

/-- Refining a grid by the midpoints of its cells splits the temporal-midpoint sums into the
symmetric-endpoint sums of the refined grid, half the alternating sum of the first-order residuals
`(h(y') - h(y))(y' - y) - h'(y)(y' - y)²` of the refined cells, the alternating centered quadratic
sums weighted by `h'`, and a quarter of the difference of the left-point and midpoint Riemann sums
of `h' ∘ y`. -/
private theorem sum_midpoint_eq (h h' : ℝ → ℝ) (y : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    let s := NNReal.midpointRefinement t
    ∑ i ∈ Finset.range n, h (y ((t i + t (i + 1)) / 2)) * (y (t (i + 1)) - y (t i)) =
      ∑ j ∈ Finset.range (2 * n),
          (h (y (s j)) + h (y (s (j + 1)))) / 2 * (y (s (j + 1)) - y (s j)) +
        ∑ j ∈ Finset.range (2 * n), (-1) ^ j / 2 * ((h (y (s (j + 1))) - h (y (s j))) *
          (y (s (j + 1)) - y (s j)) - h' (y (s j)) * (y (s (j + 1)) - y (s j)) ^ 2) +
        ∑ j ∈ Finset.range (2 * n), (-1) ^ j / 2 * h' (y (s j)) *
          ((y (s (j + 1)) - y (s j)) ^ 2 - ((s (j + 1) : ℝ) - s j)) +
        (∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) *
          (h' (y (t i)) - h' (y ((t i + t (i + 1)) / 2)))) / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [Finset.sum_range_succ]
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, NNReal.midpointRefinement_two_mul,
      NNReal.midpointRefinement_two_mul, NNReal.midpointRefinement_two_mul_add_one]
    simp only [pow_succ, pow_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    ring

/-- Along vanishing-mesh grids, the left-point and midpoint Riemann sums of `g ∘ X` have the same
limit for a continuous `g` and a process `X` with almost surely continuous paths, so their
difference vanishes in probability. -/
private theorem tendstoInMeasure_sum_mul_sub_midpoint [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hX : ∀ᵐ ω ∂P, Continuous (X · ω)) {g : ℝ → ℝ}
    (hg : Continuous g) {N : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0} {a b : ℝ≥0} {δ : ℕ → ℝ}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (ha : ∀ k, grid k 0 = a) (hb : ∀ k, grid k (N k) = b)
    (hmesh : ∀ k, ∀ i < N k, (grid k (i + 1) : ℝ) - grid k i ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ (∑ i ∈ Finset.range (N k),
      ((grid k (i + 1) : ℝ) - grid k i) * (g (X (grid k i) ω) -
        g (X ((grid k i + grid k (i + 1)) / 2) ω))) / 4) atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_of_tendsto_ae (fun k ↦ (Measurable.div_const (Finset.measurable_sum _
    fun i _ ↦ (measurable_const.mul ((hg.measurable.comp (hXm _)).sub
      (hg.measurable.comp (hXm _))))) _).aestronglyMeasurable) ?_
  filter_upwards [hX] with ω hω
  have hc : ContinuousOn (fun u ↦ g (X u ω)) (Icc a b) := (hg.comp hω).continuousOn
  have hle (k i : ℕ) (hi : i < N k) : grid k i ≤ grid k (i + 1) :=
    hgrid k (mem_Iic.2 hi.le) (mem_Iic.2 hi) (Nat.le_succ i)
  have hL := hc.tendsto_sum_tagged_sub_smul_toNNReal hgrid ha hb (ξ := grid)
    (fun k i hi ↦ ⟨le_rfl, hle k i hi⟩) hmesh hδ
  have hM := hc.tendsto_sum_tagged_sub_smul_toNNReal hgrid ha hb
    (ξ := fun k i ↦ (grid k i + grid k (i + 1)) / 2) (fun k i hi ↦ by
      have := NNReal.coe_le_coe.2 (hle k i hi)
      constructor <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith) hmesh hδ
  simpa only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, sub_self, zero_div] using
    (hL.sub hM).div_const 4

/-- The temporal-midpoint theorem for a Brownian motion whose values are measurable at every
time, so that its natural filtration exists. -/
private theorem tendstoInMeasure_stratonovich_midpoint_sum_of_stronglyMeasurable
    (hB : IsBrownianReal B P) (hBm : ∀ t, StronglyMeasurable (B t))
    {h H : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hH : ∀ y, HasDerivAt H (h y) y)
    {N : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0} {a b : ℝ≥0} {δ : ℕ → ℝ}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (ha : ∀ k, grid k 0 = a) (hb : ∀ k, grid k (N k) = b)
    (hmesh : ∀ k, ∀ i < N k, (grid k (i + 1) : ℝ) - grid k i ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ i ∈ Finset.range (N k),
        h (B ((grid k i + grid k (i + 1)) / 2) ω) * (B (grid k (i + 1)) ω - B (grid k i) ω))
      atTop (fun ω ↦ H (B b ω) - H (B a ω)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hh' : Continuous (deriv h) := hh.continuous_deriv le_rfl
  -- Refine each grid by the midpoints of its cells; the refined mesh is half the original one.
  let s (k : ℕ) := NNReal.midpointRefinement (grid k)
  have hsmono (k : ℕ) : MonotoneOn (s k) (Iic (2 * N k)) :=
    NNReal.monotoneOn_midpointRefinement (hgrid k)
  have hsa (k : ℕ) : s k 0 = a := by simp [s, ha]
  have hsb (k : ℕ) : s k (2 * N k) = b := (NNReal.midpointRefinement_two_mul _ _).trans (hb k)
  have hsmesh (k j : ℕ) (hj : j < 2 * N k) : (s k (j + 1) : ℝ) - s k j ≤ δ k / 2 :=
    NNReal.midpointRefinement_succ_sub_le (hmesh k) hj
  have hδ2 : Tendsto (fun k ↦ δ k / 2) atTop (𝓝 0) := by simpa using hδ.div_const 2
  -- The symmetric-endpoint sums of the refined grids converge to the chain-rule limit, and the
  -- three corrections vanish: the residuals are `o` of the quadratic sums, the alternating
  -- centered quadratic sums vanish by the Brownian increment laws, and the left-point and
  -- midpoint Riemann sums of `h' ∘ B` have the same limit.
  have hsym := hB.tendstoInMeasure_stratonovich_symmetric_sum hh hH (N := fun k ↦ 2 * N k)
    (grid := s) hsmono hsa hsb hsmesh hδ2
  have hE₁ := TauCeti.Probability.tendstoInMeasure_sum_mul_of_forall_abs_le_mul_sq
    (hB.cont.mono fun _ hω ↦ hω.continuousOn)
    (r := fun x y ↦ (h y - h x) * (y - x) - deriv h x * (y - x) ^ 2)
    (by have := hh.continuous; fun_prop)
    (fun K hK ε hε ↦ TauCeti.exists_pos_forall_abs_sub_mul_sub_sub_deriv_mul_sq_le_of_isCompact
      (fun z _ ↦ hh.contDiffAt) hK hε)
    (fun _ _ _ ↦ (hBm _).aestronglyMeasurable) (fun k j hj ↦ ⟨hsa k ▸
      hsmono k (Nat.zero_le _) hj (Nat.zero_le j), hsb k ▸ hsmono k hj (mem_Iic.2 le_rfl) hj⟩)
    (fun k _ hj ↦ NNReal.dist_succ_le_of_monotoneOn (hsmono k) (hsmesh k) hj) hδ2
    (hB.toIsPreBrownianReal.tendstoInMeasure_sum_range_sub_sq hsmono hsa hsb hsmesh hδ2)
    (c := fun _ j ↦ (-1) ^ j / 2) (C := 1) (fun k j _ ↦ by norm_num [abs_div])
  have hE₂ := (hB.toIsPreBrownianReal.isFilteredPreBrownianReal_natural hBm)
    |>.tendstoInMeasure_sum_mul_comp_mul_sq_sub_sub hB.cont hh' (n := fun k ↦ 2 * N k) (t := s)
      hsmono (fun k ↦ (hsb k).le) hsmesh hδ2 (c := fun _ j ↦ (-1) ^ j / 2) (C := 1)
      (fun k j _ ↦ by norm_num [abs_div])
  have hE₃ := tendstoInMeasure_sum_mul_sub_midpoint (P := P) (fun t ↦ (hBm t).measurable) hB.cont
    hh' hgrid ha hb hmesh hδ
  refine (((hsym.add hE₁).add hE₂).add hE₃).congr (fun k ↦ ae_of_all _ fun ω ↦
    (sum_midpoint_eq h (deriv h) (B · ω) (grid k) (N k)).symm) (ae_of_all _ fun ω ↦ by simp)

/-- **Brownian Stratonovich temporal-midpoint sums.** For a `C¹` function `h` with primitive `H`,
along nondecreasing grids from `a` to `b` whose mesh tends to zero, the temporal-midpoint sums
`Σ h(B_{(tᵢ + tᵢ₊₁) / 2}) * (B_{tᵢ₊₁} - B_{tᵢ})` converge in probability to `H(B_b) - H(B_a)`, the
same limit as the symmetric-endpoint sums. The grids may repeat dates and need not be nested. -/
theorem tendstoInMeasure_stratonovich_midpoint_sum (hB : IsBrownianReal B P)
    {h H : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hH : ∀ y, HasDerivAt H (h y) y)
    {N : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0} {a b : ℝ≥0} {δ : ℕ → ℝ}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (ha : ∀ k, grid k 0 = a) (hb : ∀ k, grid k (N k) = b)
    (hmesh : ∀ k, ∀ i < N k, (grid k (i + 1) : ℝ) - grid k i ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ i ∈ Finset.range (N k),
        h (B ((grid k i + grid k (i + 1)) / 2) ω) * (B (grid k (i + 1)) ω - B (grid k i) ω))
      atTop (fun ω ↦ H (B b ω) - H (B a ω)) := by
  -- Pass to an indistinguishable version measurable at every time.
  obtain ⟨W, hWm, -, -, hW, hWB⟩ := hB.exists_stronglyMeasurable_continuous_indist
  refine (tendstoInMeasure_stratonovich_midpoint_sum_of_stronglyMeasurable hW hWm hh hH hgrid ha
    hb hmesh hδ).congr (fun k ↦ ?_) ?_ <;>
  filter_upwards [hWB] with ω hω <;> simp only [hω]

end ProbabilityTheory.IsBrownianReal

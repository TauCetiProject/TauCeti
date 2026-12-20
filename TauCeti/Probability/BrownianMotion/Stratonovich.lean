/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
public import TauCeti.Probability.Process.Stratonovich
import TauCeti.Analysis.Calculus.Taylor.Partitions
import TauCeti.Analysis.Calculus.Taylor.Trapezoidal
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Version
import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Limit
import TauCeti.Topology.MetricSpace.Pseudo.Constructions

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

/-- On a nondecreasing grid, a bound on the cell lengths bounds the distances between consecutive
grid points. -/
private theorem dist_succ_le_of_monotoneOn {t : ℕ → ℝ≥0} {n : ℕ} {δ : ℝ}
    (ht : MonotoneOn t (Iic n)) (hmesh : ∀ i < n, (t (i + 1) : ℝ) - t i ≤ δ) {i : ℕ}
    (hi : i < n) : dist (t (i + 1)) (t i) ≤ δ :=
  (dist_comm _ _).trans_le ((NNReal.dist_eq_sub_of_le
    (ht (mem_Iic.2 hi.le) (mem_Iic.2 hi) (Nat.le_succ i))).trans_le (hmesh i hi))

/-- Along nondecreasing grids from `a` to `b` whose mesh tends to zero, the Brownian quadratic
sums `Σ (B_{tᵢ₊₁} - B_{tᵢ})²` converge in probability to the elapsed time `b - a`. -/
private theorem tendstoInMeasure_sum_range_sq (hB : IsBrownianReal B P)
    {N : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0} {a b : ℝ≥0} {δ : ℕ → ℝ}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k)))
    (ha : ∀ k, grid k 0 = a) (hb : ∀ k, grid k (N k) = b)
    (hmesh : ∀ k, ∀ i < N k, (grid k (i + 1) : ℝ) - grid k i ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ i ∈ Finset.range (N k),
      (B (grid k (i + 1)) ω - B (grid k i) ω) ^ 2) atTop (fun _ ↦ (b : ℝ) - a) := by
  simpa only [TauCeti.Probability.quadraticSum_def, Fin.val_succ, Fin.val_castSucc,
    Finset.sum_range] using hB.toIsPreBrownianReal.tendstoInMeasure_quadraticSum
      (grid := fun k (i : Fin (N k + 1)) ↦ grid k i) (a := a) (b := b)
      (fun k i j hij ↦ hgrid k (by simpa using i.isLt) (by simpa using j.isLt) hij)
      (by simp [ha]) (by simp [hb]) (fun k i ↦ by simpa using hmesh k i i.isLt) hδ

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
    (fun k _ hi ↦ dist_succ_le_of_monotoneOn (hgrid k) (hmesh k) hi) hδ
    (tendstoInMeasure_sum_range_sq hB hgrid ha hb hmesh hδ)

/-- The refinement of a grid by the midpoints of its cells: it lists the grid points and the
midpoints alternately. -/
private noncomputable def midpointRefinement (t : ℕ → ℝ≥0) (j : ℕ) : ℝ≥0 :=
  (t (j / 2) + t ((j + 1) / 2)) / 2

private theorem midpointRefinement_two_mul (t : ℕ → ℝ≥0) (i : ℕ) :
    midpointRefinement t (2 * i) = t i := by
  simp only [midpointRefinement, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
    ← two_mul]
  exact mul_div_cancel_left₀ _ two_ne_zero

private theorem midpointRefinement_two_mul_add_one (t : ℕ → ℝ≥0) (i : ℕ) :
    midpointRefinement t (2 * i + 1) = (t i + t (i + 1)) / 2 := by
  simp only [midpointRefinement, show (2 * i + 1) / 2 = i by omega,
    show (2 * i + 1 + 1) / 2 = i + 1 by omega]

private theorem monotoneOn_midpointRefinement {t : ℕ → ℝ≥0} {n : ℕ}
    (ht : MonotoneOn t (Iic n)) : MonotoneOn (midpointRefinement t) (Iic (2 * n)) :=
  fun j hj j' hj' hjj' ↦ by
    simp only [mem_Iic] at hj hj'
    exact div_le_div_of_nonneg_right (add_le_add
      (ht (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))
      (ht (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (by omega))) zero_le_two

private theorem midpointRefinement_succ_sub_le {t : ℕ → ℝ≥0} {n : ℕ} {δ : ℝ}
    (hmesh : ∀ i < n, (t (i + 1) : ℝ) - t i ≤ δ) {j : ℕ} (hj : j < 2 * n) :
    (midpointRefinement t (j + 1) : ℝ) - midpointRefinement t j ≤ δ / 2 := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · have := hmesh i (by omega)
    rw [midpointRefinement_two_mul_add_one, midpointRefinement_two_mul]
    push_cast
    linarith
  · have := hmesh i (by omega)
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, midpointRefinement_two_mul,
      midpointRefinement_two_mul_add_one]
    push_cast
    linarith

/-- Refining a grid by the midpoints of its cells splits the temporal-midpoint sums into the
symmetric-endpoint sums of the refined grid, half the alternating sum of the first-order residuals
`(h(y') - h(y))(y' - y) - h'(y)(y' - y)²` of the refined cells, the alternating centered quadratic
sums weighted by `h'`, and a quarter of the difference of the left-point and midpoint Riemann sums
of `h' ∘ y`. -/
private theorem sum_midpoint_eq (h h' : ℝ → ℝ) (y : ℝ≥0 → ℝ) (t : ℕ → ℝ≥0) (n : ℕ) :
    let s := midpointRefinement t
    ∑ i ∈ Finset.range n, h (y ((t i + t (i + 1)) / 2)) * (y (t (i + 1)) - y (t i)) =
      ∑ j ∈ Finset.range (2 * n),
          (h (y (s j)) + h (y (s (j + 1)))) / 2 * (y (s (j + 1)) - y (s j)) +
        (∑ j ∈ Finset.range (2 * n), (-1) ^ j * ((h (y (s (j + 1))) - h (y (s j))) *
          (y (s (j + 1)) - y (s j)) - h' (y (s j)) * (y (s (j + 1)) - y (s j)) ^ 2)) / 2 +
        ∑ j ∈ Finset.range (2 * n), (-1) ^ j / 2 * h' (y (s j)) *
          ((y (s (j + 1)) - y (s j)) ^ 2 - ((s (j + 1) : ℝ) - s j)) +
        (∑ i ∈ Finset.range n, ((t (i + 1) : ℝ) - t i) *
          (h' (y (t i)) - h' (y ((t i + t (i + 1)) / 2)))) / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [Finset.sum_range_succ]
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, midpointRefinement_two_mul,
      midpointRefinement_two_mul, midpointRefinement_two_mul_add_one]
    simp only [pow_succ, pow_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    ring

/-- For a `C¹` function `h` with primitive `H`, the first-order residuals
`(h(B_{sⱼ₊₁}) - h(B_{sⱼ}))(B_{sⱼ₊₁} - B_{sⱼ}) - h'(B_{sⱼ})(B_{sⱼ₊₁} - B_{sⱼ})²`, summed with
alternating signs along vanishing-mesh grids, vanish in probability. -/
private theorem tendstoInMeasure_sum_neg_one_pow_mul_residual (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {h H : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hH : ∀ y, HasDerivAt H (h y) y) {n : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0} {a b : ℝ≥0} {δ : ℕ → ℝ}
    (hs : ∀ k, MonotoneOn (s k) (Iic (n k))) (ha : ∀ k, s k 0 = a) (hb : ∀ k, s k (n k) = b)
    (hmesh : ∀ k, ∀ j < n k, (s k (j + 1) : ℝ) - s k j ≤ δ k) (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ (∑ j ∈ Finset.range (n k), (-1) ^ j *
      ((h (B (s k (j + 1)) ω) - h (B (s k j) ω)) * (B (s k (j + 1)) ω - B (s k j) ω) -
        deriv h (B (s k j) ω) * (B (s k (j + 1)) ω - B (s k j) ω) ^ 2)) / 2)
      atTop (fun _ ↦ 0) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hderiv : deriv H = h := funext fun y ↦ (hH y).deriv
  have hH2 : ContDiff ℝ 2 H := by
    rw [← one_add_one_eq_two, contDiff_succ_iff_deriv, hderiv]
    exact ⟨fun y ↦ (hH y).differentiableAt, by simp, hh⟩
  have hcont (j : ℕ) : Continuous fun p : ℝ × ℝ ↦ (-1 : ℝ) ^ j *
      ((h p.2 - h p.1) * (p.2 - p.1) - deriv h p.1 * (p.2 - p.1) ^ 2) := by
    have := hh.continuous
    have := hh.continuous_deriv le_rfl
    fun_prop
  refine (exists_seq_tendstoInMeasure_atTop_iff fun k ↦ (Measurable.div_const
    (Finset.measurable_sum _ fun j _ ↦ (hcont j).measurable.comp
      ((hBm _).prodMk (hBm _))) _).aestronglyMeasurable).2 fun φ hφ ↦ ?_
  -- On a further subsequence the quadratic sums converge almost surely, hence are eventually
  -- bounded pathwise, and the residuals are uniformly `o` of the squared increments.
  obtain ⟨ψ, hψ, hQae⟩ := ((tendstoInMeasure_sum_range_sq hB hs ha hb hmesh hδ).comp
    hφ.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [hB.cont, hQae] with ω hc hQω
  have hk : Tendsto (fun j ↦ φ (ψ j)) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hsum := TauCeti.tendsto_sum_of_forall_abs_le_mul_sq_of_continuousOn
    (r := fun x y ↦ |(h y - h x) * (y - x) - deriv h x * (y - x) ^ 2|) (fun ε hε ↦ by
      simpa only [hderiv, abs_abs] using
        TauCeti.exists_pos_forall_abs_deriv_sub_mul_sub_le_of_isCompact (f := H)
          (fun z _ ↦ hH2.contDiffAt) (isCompact_Icc.image hc) hε)
    isCompact_Icc hc.continuousOn (n := fun m ↦ n (φ (ψ m))) (t := fun m ↦ s (φ (ψ m)))
    (K := (b : ℝ) - a + 1) (Eventually.of_forall fun m j hj ↦ ⟨ha (φ (ψ m)) ▸
      hs _ (mem_Iic.2 (Nat.zero_le _)) (mem_Iic.2 hj) (Nat.zero_le j),
        hb (φ (ψ m)) ▸ hs _ (mem_Iic.2 hj) (mem_Iic.2 le_rfl) hj⟩)
    (Eventually.of_forall fun m _ hj ↦ dist_succ_le_of_monotoneOn (hs _) (hmesh _) hj)
    (hδ.comp hk) (((tendsto_order.1 hQω).2 _ (lt_add_one _)).mono fun _ hm ↦ hm.le)
  rw [← zero_div (2 : ℝ)]
  exact (squeeze_zero_norm (fun m ↦ (norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun j _ ↦ by simp)) hsum).div_const 2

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
  let s (k : ℕ) := midpointRefinement (grid k)
  have hsmono (k : ℕ) : MonotoneOn (s k) (Iic (2 * N k)) :=
    monotoneOn_midpointRefinement (hgrid k)
  have hsa (k : ℕ) : s k 0 = a := by
    simpa only [mul_zero, ha] using midpointRefinement_two_mul (grid k) 0
  have hsb (k : ℕ) : s k (2 * N k) = b := (midpointRefinement_two_mul _ _).trans (hb k)
  have hsmesh (k j : ℕ) (hj : j < 2 * N k) : (s k (j + 1) : ℝ) - s k j ≤ δ k / 2 :=
    midpointRefinement_succ_sub_le (hmesh k) hj
  have hδ2 : Tendsto (fun k ↦ δ k / 2) atTop (𝓝 0) := by simpa using hδ.div_const 2
  -- The symmetric-endpoint sums of the refined grids converge to the chain-rule limit, and the
  -- three corrections vanish: the residuals are `o` of the quadratic sums, the alternating
  -- centered quadratic sums vanish by the Brownian increment laws, and the left-point and
  -- midpoint Riemann sums of `h' ∘ B` have the same limit.
  have hsym := hB.tendstoInMeasure_stratonovich_symmetric_sum hh hH (N := fun k ↦ 2 * N k)
    (grid := s) hsmono hsa hsb hsmesh hδ2
  have hE₁ := tendstoInMeasure_sum_neg_one_pow_mul_residual hB (fun t ↦ (hBm t).measurable) hh hH
    hsmono hsa hsb hsmesh hδ2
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

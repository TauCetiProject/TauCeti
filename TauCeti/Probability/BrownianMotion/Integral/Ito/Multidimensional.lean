/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import TauCeti.Probability.Process.TimeMeasure
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Order.AtTopBotIxx
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.QuadraticSums.ItoFormula
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Covariation
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Topology.Instances.NNReal.UniformGrid
import TauCeti.Topology.Order.GridCell

/-!
# Itô's formula for Brownian motion with drift in a normed space

Let `B = (B i)ᵢ` be a finite family of independent pre-Brownian motions relative to a filtration
`ℱ` with almost surely continuous paths, let `v i` be vectors of a real Banach space `E`, and let
`X` be an adapted process in `E` of the form

`X t = X 0 + ∑ i, B i t • v i + ∫_(0,t] b s ds`

for a drift `b` whose paths are integrable on every finite horizon. For a `C²` function
`f : E → ℝ`, every family of Itô integrals `I i` of `Df(X)(v i)` against `B i` satisfies, outside
one null set and simultaneously for all times `t`,

`f (X t) = f (X 0) + ∑ i, I i t + ∫_(0,t] (Df(X s)(b s) + 1/2 ∑ i, D²f(X s)(v i, v i)) ds`

(`TauCeti.Probability.IsFilteredPreBrownianVector.ito_formula`). The time integrand is the density
of the finite-variation part of `f (X)`. If the integrands `Df(X)(v i)` are predictable, such Itô
integrals exist and are local martingales
(`TauCeti.Probability.IsFilteredPreBrownianVector.exists_isItoIntegral_ito_formula`). No growth
or moment condition on `f`, on its derivatives or on the drift is assumed, and `E` need not be
finite-dimensional.

This is Itô's formula for a process driven by several Brownian coordinates with constant diffusion
coefficients, such as a solution of a stochastic differential equation with additive noise. The
mixed second derivatives `D²f(X)(v i, v j)` with `i ≠ j` do not contribute, because distinct
coordinates have zero covariation.

## Proof

At a fixed time `t`, consider the uniform grids of `[0, t]`. Write `w = X 0 + ∑ i, B i • v i` for
the Brownian part of `X`. Along every continuous path `x = w + ∫ b`, the Taylor sums
`∑ₘ (Df(x tₘ)(Δw) + 1/2 D²f(x tₘ)(Δw, Δw))` over the increments of `w` converge to
`f (x t) - f (x 0) - ∫ Df(x s)(b s) ds` as soon as the sums of the `‖Δw‖ ^ 2` stay bounded. This is
a deterministic statement. It follows from Föllmer's pathwise Taylor expansion
(`IsCadlag.tendsto_sum_fderiv_add_fderiv_fderiv`), since the increments of `∫ b` over the cells are
controlled by the integral of `‖b‖` and so only contribute through the first-order term.

The Brownian sums converge in probability: the first-order sums to `∑ i, I i t`
(`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub`), the second-order sums to
`∑ i, ∫ D²f(X s)(v i, v i) ds` by the weighted covariation of the coordinates
(`IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub_of_continuous`),
and the sums of squared increments to `t` for each coordinate. Along a subsequence all three
converge almost surely, and the deterministic statement identifies the limits. Both sides of the
formula have almost surely continuous paths, so equality at each fixed time gives equality at all
times outside one null set.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3, Theorem 3.6.
* H. Föllmer, *Calcul d'Itô sans probabilités*, Séminaire de Probabilités XV, Lecture Notes in
  Mathematics 850, Springer, 1981, pp. 143–150.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic
open scoped NNReal Topology

namespace TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-! ### Pathwise Taylor sums along a path with an absolutely continuous part -/

section Pathwise

variable {κ : Type*} {l : Filter κ} {N : κ → ℕ} {u : κ → ℕ → ℝ≥0} {t : ℝ≥0} {δ : κ → ℝ}

/-- A continuous linear functional depending continuously on time, applied to a function integrable
on a finite horizon, is integrable on that horizon. -/
private theorem integrable_apply_timeMeasure {φ : ℝ≥0 → E →L[ℝ] ℝ} (hφ : Continuous φ)
    {g : ℝ≥0 → E} (hg : Integrable g (timeMeasure t)) :
    Integrable (fun s ↦ φ s (g s)) (timeMeasure t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hφ.continuousOn
  refine Integrable.mono' (hg.norm.const_mul C) ?_ ?_
  · simpa using (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂
      hg.aestronglyMeasurable hφ.aestronglyMeasurable
  · filter_upwards [ae_mem_Ioc_timeMeasure t] with s hs
    calc ‖φ s (g s)‖ ≤ ‖φ s‖ * ‖g s‖ := (φ s).le_opNorm _
      _ ≤ C * ‖g s‖ := by gcongr; exact hC s ⟨zero_le, hs.2⟩

/-- Along grids of `[0, t]` whose mesh tends to zero, the oscillation of a continuous path over the
cells tends to zero. -/
private theorem eventually_forall_dist_le {F : Type*} [PseudoMetricSpace F] {ψ : ℝ≥0 → F}
    (hψ : Continuous ψ) (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = 0)
    (huN : ∀ k, u k (N k) = t) (hmesh : ∀ k m, m < N k → (u k (m + 1) : ℝ) - u k m ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∀ m < N k, ∀ r ∈ Icc (u k m) (u k (m + 1)), dist (ψ r) (ψ (u k m)) ≤ ε := by
  obtain ⟨d, hd, hψd⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ≥0) t) hψ.continuousOn) ε hε
  filter_upwards [hδ.eventually (gt_mem_nhds hd)] with k hk m hm r hr
  have hm' := (hu k).mem_Icc_of_map_zero_of_map_last (hu0 k) (huN k) hm.le
  have hm'' := (hu k).mem_Icc_of_map_zero_of_map_last (hu0 k) (huN k) hm
  refine (hψd r ⟨zero_le, hr.2.trans hm''.2⟩ (u k m) hm' ?_).le
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hr.1))]
  exact lt_of_le_of_lt ((sub_le_sub_right (NNReal.coe_le_coe.2 hr.2) _).trans (hmesh k m hm)) hk

variable {g : ℝ≥0 → E}

/-- The increment of the time integral of `g` over `(s, s']` is at most the increment of the time
integral of `‖g‖`. -/
private theorem norm_integral_timeMeasure_sub_le (hg : ∀ T, Integrable g (timeMeasure T))
    {s s' : ℝ≥0} (hss : s ≤ s') :
    ‖(∫ r, g r ∂timeMeasure s') - ∫ r, g r ∂timeMeasure s‖ ≤
      (∫ r, ‖g r‖ ∂timeMeasure s') - ∫ r, ‖g r‖ ∂timeMeasure s := by
  have hG (T : ℝ≥0) := integrable_timeMeasure_iff.1 (hg T)
  have hG' (T : ℝ≥0) := integrable_timeMeasure_iff.1 (hg T).norm
  simp only [integral_timeMeasure]
  rw [intervalIntegral.integral_interval_sub_left (hG s') (hG s),
    intervalIntegral.integral_interval_sub_left (hG' s') (hG' s)]
  exact intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_le_coe.2 hss)

variable [CompleteSpace E]

/-- On a cell `(s, s']` on which the continuous linear functionals `φ r` stay within `η` of `L`, the
increment of the time integral of `φ r (g r)` differs from `L` applied to the increment of the time
integral of `g` by at most `η` times the increment of the time integral of `‖g‖`. -/
private theorem abs_apply_integral_timeMeasure_sub_sub_le {φ : ℝ≥0 → E →L[ℝ] ℝ}
    (hφ : Continuous φ) (hg : ∀ T, Integrable g (timeMeasure T)) {s s' : ℝ≥0} (hss : s ≤ s')
    (L : E →L[ℝ] ℝ) {η : ℝ} (hη : ∀ r ∈ Icc s s', ‖L - φ r‖ ≤ η) :
    |L ((∫ r, g r ∂timeMeasure s') - ∫ r, g r ∂timeMeasure s) -
        ((∫ r, φ r (g r) ∂timeMeasure s') - ∫ r, φ r (g r) ∂timeMeasure s)| ≤
      η * ((∫ r, ‖g r‖ ∂timeMeasure s') - ∫ r, ‖g r‖ ∂timeMeasure s) := by
  have hG (T : ℝ≥0) := integrable_timeMeasure_iff.1 (hg T)
  have hG' (T : ℝ≥0) := integrable_timeMeasure_iff.1 (hg T).norm
  have hφG (T : ℝ≥0) := integrable_timeMeasure_iff.1 (integrable_apply_timeMeasure hφ (hg T))
  have hLG (T : ℝ≥0) := integrable_timeMeasure_iff.1
    (integrable_apply_timeMeasure (φ := fun _ ↦ L) continuous_const (hg T))
  have hcell := (hG s).symm.trans (hG s')
  simp only [integral_timeMeasure]
  rw [intervalIntegral.integral_interval_sub_left (hG s') (hG s),
    intervalIntegral.integral_interval_sub_left (hG' s') (hG' s),
    intervalIntegral.integral_interval_sub_left (hφG s') (hφG s),
    ← L.intervalIntegral_comp_comm hcell,
    ← intervalIntegral.integral_sub ((hLG s).symm.trans (hLG s')) ((hφG s).symm.trans (hφG s')),
    ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le (NNReal.coe_le_coe.2 hss)
    (.of_forall fun r hr ↦ ?_) (((hG' s).symm.trans (hG' s')).const_mul η)
  have hr' : r.toNNReal ∈ Icc s s' :=
    ⟨by simpa using Real.toNNReal_le_toNNReal hr.1.le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩
  have hsub : L (g r.toNNReal) - φ r.toNNReal (g r.toNNReal) = (L - φ r.toNNReal) (g r.toNNReal) :=
    by simp
  rw [hsub]
  exact ((L - φ r.toNNReal).le_opNorm _).trans (by gcongr; exact hη _ hr')

/-- The increments of a nondecreasing grid are nonnegative. -/
private theorem grid_le_succ (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) {k : κ} {m : ℕ}
    (hm : m < N k) : u k m ≤ u k (m + 1) :=
  hu k (mem_Iic.2 hm.le) (mem_Iic.2 hm) (Nat.le_succ m)

omit [CompleteSpace E] in
/-- Over a grid of `[0, t]`, the sum of the squared increments of the time integral of `g` is at
most the square of the time integral of `‖g‖` on `(0, t]`. -/
private theorem sum_norm_integral_timeMeasure_sub_sq_le (hg : ∀ T, Integrable g (timeMeasure T))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = 0) (huN : ∀ k, u k (N k) = t)
    (k : κ) :
    ∑ m ∈ range (N k), ‖(∫ r, g r ∂timeMeasure (u k (m + 1))) - ∫ r, g r ∂timeMeasure (u k m)‖ ^ 2 ≤
      (∫ r, ‖g r‖ ∂timeMeasure t) ^ 2 := by
  set Φ := fun s ↦ ∫ r, ‖g r‖ ∂timeMeasure s
  have hc (m : ℕ) (hm : m ∈ range (N k)) :=
    norm_integral_timeMeasure_sub_le hg (grid_le_succ hu (mem_range.1 hm))
  calc _ ≤ ∑ m ∈ range (N k), (Φ (u k (m + 1)) - Φ (u k m)) ^ 2 :=
        sum_le_sum fun m hm ↦ pow_le_pow_left₀ (norm_nonneg _) (hc m hm) 2
    _ ≤ (∑ m ∈ range (N k), (Φ (u k (m + 1)) - Φ (u k m))) ^ 2 :=
        sum_sq_le_sq_sum_of_nonneg fun m hm ↦ (norm_nonneg _).trans (hc m hm)
    _ = Φ t ^ 2 := by
        rw [sum_range_sub (fun m ↦ Φ (u k m)), huN, hu0]
        simp [Φ, timeMeasure_zero]

/-- **Drift sums.** Along grids of `[0, t]` whose mesh tends to zero, the sums of a continuous
family of linear functionals `φ`, taken at the left endpoints of the cells and applied to the
increments of the time integral of `g`, converge to the time integral of `φ s (g s)` on `(0, t]`. -/
private theorem tendsto_sum_apply_integral_timeMeasure_sub {φ : ℝ≥0 → E →L[ℝ] ℝ}
    (hφ : Continuous φ) (hg : ∀ T, Integrable g (timeMeasure T))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = 0) (huN : ∀ k, u k (N k) = t)
    (hmesh : ∀ k m, m < N k → (u k (m + 1) : ℝ) - u k m ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ m ∈ range (N k), φ (u k m)
      ((∫ r, g r ∂timeMeasure (u k (m + 1))) - ∫ r, g r ∂timeMeasure (u k m))) l
      (𝓝 (∫ s, φ s (g s) ∂timeMeasure t)) := by
  -- The time integral of `φ s (g s)` is the sum of its increments over the cells.
  have hJ (k : κ) : ∑ m ∈ range (N k), ((∫ r, φ r (g r) ∂timeMeasure (u k (m + 1))) -
      ∫ r, φ r (g r) ∂timeMeasure (u k m)) = ∫ s, φ s (g s) ∂timeMeasure t := by
    rw [sum_range_sub (fun m ↦ ∫ r, φ r (g r) ∂timeMeasure (u k m)), huN, hu0, timeMeasure_zero,
      integral_zero_measure, sub_zero]
  set Γ := ∫ r, ‖g r‖ ∂timeMeasure t
  have hΓ : 0 ≤ Γ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (2 * (Γ + 1)) := by positivity
  filter_upwards [eventually_forall_dist_le hφ hu hu0 huN hmesh hδ hη] with k hk
  rw [Real.dist_eq, ← hJ k, ← sum_sub_distrib]
  calc _ ≤ ∑ m ∈ range (N k), ε / (2 * (Γ + 1)) * ((∫ r, ‖g r‖ ∂timeMeasure (u k (m + 1))) -
        ∫ r, ‖g r‖ ∂timeMeasure (u k m)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
        have hm := mem_range.1 hm
        exact abs_apply_integral_timeMeasure_sub_sub_le hφ hg (grid_le_succ hu hm) _
          fun r hr ↦ by rw [← dist_eq_norm, dist_comm]; exact hk m hm r hr
    _ = ε / (2 * (Γ + 1)) * Γ := by
        rw [← mul_sum, sum_range_sub (fun m ↦ ∫ r, ‖g r‖ ∂timeMeasure (u k m)), huN, hu0,
          timeMeasure_zero, integral_zero_measure, sub_zero]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

omit [CompleteSpace E] in
/-- The cross terms `ψ a c + ψ c a + ψ c c` of a bilinear form of norm at most `M` are at most
`3 M η γ` when `‖a‖ ≤ η` and `‖c‖ ≤ γ ≤ η`. -/
private theorem abs_apply_add_apply_add_apply_le {ψ : E →L[ℝ] E →L[ℝ] ℝ} {M η γ : ℝ}
    (hψ : ‖ψ‖ ≤ M) {a c : E} (ha : ‖a‖ ≤ η) (hc : ‖c‖ ≤ γ) (hγ : γ ≤ η) :
    |ψ a c + ψ c a + ψ c c| ≤ 3 * M * η * γ := by
  have hM0 : 0 ≤ M := ψ.opNorm_nonneg.trans hψ
  have hη : 0 ≤ η := (norm_nonneg _).trans ha
  have hb (a b : E) : |ψ a b| ≤ M * ‖a‖ * ‖b‖ := by
    rw [← Real.norm_eq_abs]
    exact (ψ.le_opNorm₂ a b).trans (by gcongr)
  refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
  refine (add_le_add (add_le_add (hb _ _) (hb _ _)) (hb _ _)).trans ?_
  have h1 : ‖a‖ * ‖c‖ ≤ η * γ := mul_le_mul ha hc (norm_nonneg _) hη
  have h2 : ‖c‖ * ‖c‖ ≤ η * γ := mul_le_mul (hc.trans hγ) hc (norm_nonneg _) hη
  nlinarith [mul_le_mul_of_nonneg_left h1 hM0, mul_le_mul_of_nonneg_left h2 hM0]

omit [CompleteSpace E] in
/-- **Cross terms.** Along grids of `[0, t]` whose mesh tends to zero, the second-order terms of a
continuous family `ψ` of bilinear forms that involve an increment of the time integral of `g` are
negligible, against the increments of a continuous path `w`. -/
private theorem tendsto_sum_cross_integral_timeMeasure {ψ : ℝ≥0 → E →L[ℝ] E →L[ℝ] ℝ}
    (hψ : Continuous ψ) {w : ℝ≥0 → E} (hw : Continuous w) (hg : ∀ T, Integrable g (timeMeasure T))
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = 0) (huN : ∀ k, u k (N k) = t)
    (hmesh : ∀ k m, m < N k → (u k (m + 1) : ℝ) - u k m ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ m ∈ range (N k),
      (ψ (u k m) (w (u k (m + 1)) - w (u k m))
          ((∫ r, g r ∂timeMeasure (u k (m + 1))) - ∫ r, g r ∂timeMeasure (u k m)) +
        ψ (u k m) ((∫ r, g r ∂timeMeasure (u k (m + 1))) - ∫ r, g r ∂timeMeasure (u k m))
          (w (u k (m + 1)) - w (u k m)) +
        ψ (u k m) ((∫ r, g r ∂timeMeasure (u k (m + 1))) - ∫ r, g r ∂timeMeasure (u k m))
          ((∫ r, g r ∂timeMeasure (u k (m + 1))) - ∫ r, g r ∂timeMeasure (u k m)))) l (𝓝 0) := by
  set A := fun s ↦ ∫ r, g r ∂timeMeasure s
  set Φ := fun s ↦ ∫ r, ‖g r‖ ∂timeMeasure s
  have hΦ : Continuous Φ := continuous_integral_timeMeasure fun T ↦ (hg T).norm
  set Γ := Φ t
  have hΓ : 0 ≤ Γ := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := ψ) (s := Icc 0 t)
    hψ.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη : 0 < ε / (4 * (M + 1) * (Γ + 1)) := by positivity
  filter_upwards [eventually_forall_dist_le hw hu hu0 huN hmesh hδ hη,
    eventually_forall_dist_le hΦ hu hu0 huN hmesh hδ hη] with k hkw hkΦ
  set η := ε / (4 * (M + 1) * (Γ + 1))
  rw [dist_zero_right, Real.norm_eq_abs]
  have hterm (m : ℕ) (hm : m < N k) :
      |ψ (u k m) (w (u k (m + 1)) - w (u k m)) (A (u k (m + 1)) - A (u k m)) +
        ψ (u k m) (A (u k (m + 1)) - A (u k m)) (w (u k (m + 1)) - w (u k m)) +
        ψ (u k m) (A (u k (m + 1)) - A (u k m)) (A (u k (m + 1)) - A (u k m))| ≤
        3 * M * η * (Φ (u k (m + 1)) - Φ (u k m)) := by
    have hle := grid_le_succ hu hm
    have hr : u k (m + 1) ∈ Icc (u k m) (u k (m + 1)) := ⟨hle, le_rfl⟩
    refine abs_apply_add_apply_add_apply_le
      (hM _ ((hu k).mem_Icc_of_map_zero_of_map_last (hu0 k) (huN k) hm.le)) ?_
      (norm_integral_timeMeasure_sub_le hg hle)
      ((le_abs_self _).trans ((Real.dist_eq _ _).symm.trans_le (hkΦ m hm _ hr)))
    rw [← dist_eq_norm]
    exact hkw m hm _ hr
  calc _ ≤ ∑ m ∈ range (N k), 3 * M * η * (Φ (u k (m + 1)) - Φ (u k m)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ hterm m (mem_range.1 hm))
    _ = 3 * M * η * Γ := by
        rw [← mul_sum, sum_range_sub (fun m ↦ Φ (u k m)), huN, hu0]
        simp [Φ, Γ, timeMeasure_zero]
    _ < ε := by
        have key : (M + 1) * (Γ + 1) * η = ε / 4 := by
          simp only [η]
          field_simp
        have hMΓ : M * Γ * η ≤ (M + 1) * (Γ + 1) * η :=
          mul_le_mul_of_nonneg_right (by nlinarith) hη.le
        nlinarith

/-- **Pathwise Taylor sums.** Let `x = w + ∫ g` be the sum of a continuous path `w` and the time
integral of a function `g` integrable on every finite horizon, and let `f` be `C²`. Along grids
of `[0, t]` whose mesh tends to zero and on which the sums of the `‖Δw‖ ^ 2` stay bounded, the
Taylor sums `∑ₘ (Df(x tₘ)(Δw) + 1/2 D²f(x tₘ)(Δw, Δw))` over the increments of `w` converge to
`f (x t) - f (x 0) - ∫_(0,t] Df(x s)(g s) ds`. -/
private theorem tendsto_sum_taylor_of_eq_add_integral (hf : ContDiff ℝ 2 f) {w x : ℝ≥0 → E}
    (hw : Continuous w) (hg : ∀ T, Integrable g (timeMeasure T))
    (hx : ∀ s, x s = w s + ∫ r, g r ∂timeMeasure s)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = 0) (huN : ∀ k, u k (N k) = t)
    (hmesh : ∀ k m, m < N k → (u k (m + 1) : ℝ) - u k m ≤ δ k) (hδ : Tendsto δ l (𝓝 0))
    {C : ℝ} (hC : ∀ᶠ k in l, ∑ m ∈ range (N k), ‖w (u k (m + 1)) - w (u k m)‖ ^ 2 ≤ C) :
    Tendsto (fun k ↦ ∑ m ∈ range (N k),
      (fderiv ℝ f (x (u k m)) (w (u k (m + 1)) - w (u k m)) +
        2⁻¹ * fderiv ℝ (fderiv ℝ f) (x (u k m)) (w (u k (m + 1)) - w (u k m))
          (w (u k (m + 1)) - w (u k m)))) l
      (𝓝 (f (x t) - f (x 0) - ∫ s, fderiv ℝ f (x s) (g s) ∂timeMeasure t)) := by
  set A := fun s ↦ ∫ r, g r ∂timeMeasure s
  set Φ := fun s ↦ ∫ r, ‖g r‖ ∂timeMeasure s
  have hxc : Continuous x := by
    rw [show x = fun s ↦ w s + A s from funext hx]
    exact hw.add (continuous_integral_timeMeasure hg)
  have hΔx (k : κ) (m : ℕ) : x (u k (m + 1)) - x (u k m) =
      (w (u k (m + 1)) - w (u k m)) + (A (u k (m + 1)) - A (u k m)) := by
    rw [hx, hx]
    abel
  -- The sums of the squared increments of `x` stay bounded.
  have hCx : ∀ᶠ k in l, ∑ m ∈ range (N k), ‖x (u k (m + 1)) - x (u k m)‖ ^ 2 ≤
      2 * C + 2 * Φ t ^ 2 := by
    filter_upwards [hC] with k hk
    have hA := sum_norm_integral_timeMeasure_sub_sq_le hg hu hu0 huN k
    calc _ ≤ ∑ m ∈ range (N k), (2 * ‖w (u k (m + 1)) - w (u k m)‖ ^ 2 +
          2 * ‖A (u k (m + 1)) - A (u k m)‖ ^ 2) := sum_le_sum fun m _ ↦ by
          rw [hΔx]
          nlinarith [norm_add_le (w (u k (m + 1)) - w (u k m)) (A (u k (m + 1)) - A (u k m)),
            norm_nonneg (w (u k (m + 1)) - w (u k m) + (A (u k (m + 1)) - A (u k m))),
            sq_nonneg (‖w (u k (m + 1)) - w (u k m)‖ - ‖A (u k (m + 1)) - A (u k m)‖)]
      _ ≤ 2 * C + 2 * Φ t ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          linarith
  -- Föllmer's pathwise Taylor expansion along the continuous path `x`.
  have hT := hxc.isCadlag.tendsto_sum_fderiv_add_fderiv_fderiv (f' := x)
    (fun s _ ↦ ((hxc.tendsto s).mono_left nhdsWithin_le_nhds).comp (map_coe_Iio_atTop s).le) hf
    hu hu0 huN (fun s hs U hU ↦ TauCeti.eventually_exists_mem_of_dist_le hu hu0 huN
      (fun k i hi ↦ by
        rw [dist_comm, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2
          (NNReal.coe_le_coe.2 (grid_le_succ hu hi)))]
        exact hmesh k i hi) hδ hs hU) hCx
  simp only [sub_self, map_zero, smul_eq_mul, mul_zero, tsum_zero, sub_zero] at hT
  -- The first-order drift terms and the cross terms.
  have hD := tendsto_sum_apply_integral_timeMeasure_sub
    ((hf.continuous_fderiv two_ne_zero).comp hxc) hg hu hu0 huN hmesh hδ
  have hX := tendsto_sum_cross_integral_timeMeasure
    (((hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero).comp hxc) hw hg hu hu0 huN
    hmesh hδ
  have h := (hT.sub hD).sub (hX.const_mul 2⁻¹)
  rw [mul_zero, sub_zero] at h
  refine h.congr fun k ↦ ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [Function.comp_apply, hΔx, map_add, add_apply]
  ring

omit [CompleteSpace E] in
/-- The first and second-order Taylor terms of a linear combination `∑ i, c i • v i`, expanded in
the directions `v i`. -/
private theorem apply_sum_smul_add_apply_sum_smul {ι : Type*} [Fintype ι] {v : ι → E}
    (D : E →L[ℝ] ℝ) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (c : ι → ℝ) :
    D (∑ i, c i • v i) + 2⁻¹ * H (∑ i, c i • v i) (∑ i, c i • v i) =
      ∑ i, D (v i) * c i + 2⁻¹ * ∑ i, ∑ j, H (v i) (v j) * (c i * c j) := by
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ ↦ mul_comm _ _
  · rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

omit [CompleteSpace E] in
/-- The squared norm of a linear combination `∑ i, c i • v i` is at most `card ι` times
`∑ i, ‖v i‖ ^ 2` times `∑ i, c i ^ 2`. -/
private theorem norm_sum_smul_sq_le {ι : Type*} [Fintype ι] (v : ι → E) (c : ι → ℝ) :
    ‖∑ i, c i • v i‖ ^ 2 ≤ Fintype.card ι * (∑ i, ‖v i‖ ^ 2) * ∑ i, c i ^ 2 := by
  calc ‖∑ i, c i • v i‖ ^ 2 ≤ (∑ i, ‖c i • v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ Fintype.card ι * ∑ i, ‖c i • v i‖ ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖c i • v i‖)
    _ ≤ Fintype.card ι * ((∑ i, ‖v i‖ ^ 2) * ∑ i, c i ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) _)
        rw [mul_sum]
        refine sum_le_sum fun i _ ↦ ?_
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun i ↦ ‖v i‖ ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ i)) (sq_nonneg _)
    _ = _ := by ring

/-- **Pathwise identification of the limits.** Let `x = x₀ + ∑ i, β i • v i + ∫ g` for continuous
coordinates `β i` and a function `g` integrable on every finite horizon, and let `f` be `C²`. If,
along grids of `[0, t]` whose mesh tends to zero, the first-order sums `∑ i, ∑ₘ Df(x tₘ)(v i) Δβ i`
converge to `a`, the second-order sums `∑ i, ∑ j, ∑ₘ D²f(x tₘ)(v i, v j) Δβ i Δβ j` converge to
`c`, and the quadratic sums `∑ i, ∑ₘ (Δβ i) ^ 2` converge, then
`f (x t) = f (x 0) + a + (∫_(0,t] Df(x s)(g s) ds + 1/2 c)`. -/
private theorem eq_add_of_tendsto_sum [l.NeBot] {ι : Type*} [Fintype ι] {v : ι → E}
    (hf : ContDiff ℝ 2 f) {β : ι → ℝ≥0 → ℝ} (hβ : ∀ i, Continuous (β i))
    (hg : ∀ T, Integrable g (timeMeasure T))
    {x : ℝ≥0 → E} {x₀ : E} (hx : ∀ s, x s = x₀ + ∑ i, β i s • v i + ∫ r, g r ∂timeMeasure s)
    (hu : ∀ k, MonotoneOn (u k) (Iic (N k))) (hu0 : ∀ k, u k 0 = 0) (huN : ∀ k, u k (N k) = t)
    (hmesh : ∀ k m, m < N k → (u k (m + 1) : ℝ) - u k m ≤ δ k) (hδ : Tendsto δ l (𝓝 0))
    {a c q : ℝ}
    (ha : Tendsto (fun k ↦ ∑ i, ∑ m ∈ range (N k),
      fderiv ℝ f (x (u k m)) (v i) * (β i (u k (m + 1)) - β i (u k m))) l (𝓝 a))
    (hc : Tendsto (fun k ↦ ∑ i, ∑ j, ∑ m ∈ range (N k),
      fderiv ℝ (fderiv ℝ f) (x (u k m)) (v i) (v j) *
        ((β i (u k (m + 1)) - β i (u k m)) * (β j (u k (m + 1)) - β j (u k m)))) l (𝓝 c))
    (hq : Tendsto (fun k ↦ ∑ i, ∑ m ∈ range (N k), (β i (u k (m + 1)) - β i (u k m)) ^ 2) l
      (𝓝 q)) :
    f (x t) = f (x 0) + a + ((∫ s, fderiv ℝ f (x s) (g s) ∂timeMeasure t) + 2⁻¹ * c) := by
  -- The continuous part `w` of `x` and the bound on its quadratic sums.
  let w (s : ℝ≥0) : E := x₀ + ∑ i, β i s • v i
  have hw : Continuous w :=
    continuous_const.add (continuous_finsetSum _ fun i _ ↦ (hβ i).smul continuous_const)
  have hΔw (s s' : ℝ≥0) : w s' - w s = ∑ i, (β i s' - β i s) • v i := by
    simp only [w, add_sub_add_left_eq_sub, ← sum_sub_distrib, sub_smul]
  have hC : ∀ᶠ k in l, ∑ m ∈ range (N k), ‖w (u k (m + 1)) - w (u k m)‖ ^ 2 ≤
      Fintype.card ι * (∑ i, ‖v i‖ ^ 2) * (q + 1) := by
    filter_upwards [hq.eventually (gt_mem_nhds (lt_add_one _))] with k hk
    calc _ ≤ ∑ m ∈ range (N k), Fintype.card ι * (∑ i, ‖v i‖ ^ 2) *
          ∑ i, (β i (u k (m + 1)) - β i (u k m)) ^ 2 :=
          sum_le_sum fun m _ ↦ by rw [hΔw]; exact norm_sum_smul_sq_le _ _
      _ ≤ _ := by
          rw [← mul_sum, sum_comm]
          exact mul_le_mul_of_nonneg_left hk.le (by positivity)
  have hlim := tendsto_nhds_unique
    (tendsto_sum_taylor_of_eq_add_integral hf hw hg hx hu hu0 huN hmesh hδ hC)
    ((ha.add (hc.const_mul 2⁻¹)).congr fun k ↦ ?_)
  · linarith
  · simp only [hΔw, apply_sum_smul_add_apply_sum_smul]
    rw [sum_add_distrib, ← mul_sum]
    congr 1
    · exact sum_comm
    · congr 1
      rw [sum_comm (s := range (N k))]
      exact sum_congr rfl fun _ _ ↦ sum_comm

end Pathwise

/-! ### Itô's formula -/

namespace IsFilteredPreBrownianVector

variable [CompleteSpace E] {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ} {v : ι → E} {X b : ℝ≥0 → Ω → E}
  {I : ι → ℝ≥0 → Ω → ℝ}

/-- **Itô's formula at a fixed time**, with the drift and second-order terms as separate time
integrals. -/
private theorem ito_formula_ae_eq [MeasurableSpace E] [OpensMeasurableSpace E]
    (hB : IsFilteredPreBrownianVector ℱ B P)
    (hBc : ∀ᵐ ω ∂P, ∀ i, Continuous (B i · ω)) (hX : Adapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hb : ∀ᵐ ω ∂P, ∀ T, Integrable (b · ω) (timeMeasure T))
    (hXeq : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∑ i, B i t ω • v i + ∫ s, b s ω ∂timeMeasure t)
    (hf : ContDiff ℝ 2 f)
    (hI : ∀ i, IsItoIntegral ℱ P (B i) (fun s ω ↦ fderiv ℝ f (X s ω) (v i)) (I i)) (t : ℝ≥0) :
    (fun ω ↦ f (X t ω)) =ᵐ[P] fun ω ↦ f (X 0 ω) + ∑ i, I i t ω +
      ((∫ s, fderiv ℝ f (X s ω) (b s ω) ∂timeMeasure t) +
        2⁻¹ * ∑ i, ∫ s, fderiv ℝ (fderiv ℝ f) (X s ω) (v i) (v i) ∂timeMeasure t) := by
  classical
  -- The uniform grids of `[0, t]` with `k + 1` cells.
  let grid (k : ℕ) : ℕ → ℝ≥0 := NNReal.uniformGrid 0 t (k + 1)
  have hgrid (k : ℕ) : MonotoneOn (grid k) (Iic (k + 1)) :=
    (NNReal.monotone_uniformGrid _ _ _).monotoneOn _
  have hzero (k : ℕ) : grid k 0 = 0 := NNReal.uniformGrid_zero _ _ _
  have hlast (k : ℕ) : grid k (k + 1) = t := NNReal.uniformGrid_self zero_le k.succ_ne_zero
  let δ (k : ℕ) : ℝ := t / ((k + 1 : ℕ) : ℝ)
  have hmesh (k j : ℕ) (_ : j < k + 1) : (grid k (j + 1) : ℝ) - grid k j ≤ δ k := by
    refine (le_abs_self _).trans_eq ?_
    rw [← NNReal.dist_eq, NNReal.dist_uniformGrid_succ, tsub_zero]
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (t : ℝ)).comp (tendsto_add_atTop_nat 1)
  have hD2 (i j : ι) : Continuous fun x ↦ fderiv ℝ (fderiv ℝ f) x (v i) (v j) :=
    hf.continuous_fderiv_fderiv_apply le_rfl _ _
  -- The first-order Brownian sums converge to the Itô integrals.
  have hS1 := TendstoInMeasure.finset_sum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (hI i).tendstoInMeasure_sum_mul_sub (hB.isFilteredPreBrownianReal i) hgrid hzero hlast hmesh hδ
      (hXc.mono fun ω hω s _ ↦
        (((hf.continuous_fderiv two_ne_zero).comp hω).clm_apply
          continuous_const).continuousWithinAt)
      (hXc.mono fun ω hω ↦ isCompact_Icc.bddAbove_image
        (((hf.continuous_fderiv two_ne_zero).comp hω).clm_apply continuous_const).norm.continuousOn)
  -- The second-order Brownian sums converge to the time integrals of the second derivatives.
  have hS2 := TendstoInMeasure.finset_sum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    TendstoInMeasure.finset_sum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
      hB.tendstoInMeasure_sum_mul_sub_mul_sub_of_continuous i j
        (H := fun s ω ↦ fderiv ℝ (fderiv ℝ f) (X s ω) (v i) (v j))
        (fun r ↦ (hD2 i j).measurable.comp (hX r))
        (hXc.mono fun ω hω ↦ (hD2 i j).comp hω) hgrid hzero hlast hmesh hδ
  -- The sums of squared increments of each coordinate converge to `t`.
  have hQ := TendstoInMeasure.finset_sum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (hB.isPreBrownianReal i).tendstoInMeasure_sum_range_sub_sq hgrid hzero hlast
      (fun k j hj ↦ hmesh k j hj) hδ
  -- Along a subsequence, the three families converge almost surely.
  obtain ⟨ns, hns, hae⟩ := ((hS1.prodMk hS2).prodMk hQ).exists_seq_tendsto_ae
  filter_upwards [hae, hXeq, hb, hBc] with ω hω hωX hωb hωB
  have h := eq_add_of_tendsto_sum hf (β := fun i s ↦ B i s ω) hωB hωb (x := (X · ω)) hωX
    (u := fun k ↦ grid (ns k)) (N := fun k ↦ ns k + 1) (fun k ↦ hgrid _) (fun k ↦ hzero _)
    (fun k ↦ hlast _) (fun k m hm ↦ hmesh _ m hm) (hδ.comp hns.tendsto_atTop)
    hω.fst_nhds.fst_nhds hω.fst_nhds.snd_nhds hω.snd_nhds
  simp only [sum_ite_eq, Finset.mem_univ, ite_true, NNReal.coe_zero] at h
  simp only [integral_timeMeasure] at h ⊢
  linarith

omit [CompleteSpace E] in
/-- A process of the form `X 0 + ∑ i, B i • v i + ∫ b` with continuous Brownian coordinates and a
locally integrable drift has continuous paths. -/
private theorem ae_continuous_of_eq_add_integral (hBc : ∀ᵐ ω ∂P, ∀ i, Continuous (B i · ω))
    (hb : ∀ᵐ ω ∂P, ∀ T, Integrable (b · ω) (timeMeasure T))
    (hXeq : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∑ i, B i t ω • v i + ∫ s, b s ω ∂timeMeasure t) :
    ∀ᵐ ω ∂P, Continuous (X · ω) := by
  filter_upwards [hBc, hb, hXeq] with ω hBω hbω hXω
  rw [show (X · ω) = _ from funext hXω]
  exact (continuous_const.add (continuous_finsetSum _ fun i _ ↦
    (hBω i).smul continuous_const)).add (continuous_integral_timeMeasure hbω)

/-- **Itô's formula for Brownian motion with drift in a normed space.** Let `B` be a vector of
independent pre-Brownian motions relative to the filtration, with almost surely continuous paths,
and let `X` be an adapted process which outside a null set satisfies
`X t = X 0 + ∑ i, B i t • v i + ∫_(0,t] b s ds` for a drift `b` integrable on every finite horizon.
If `f` is `C²` and `I i` is an Itô integral of `Df (X) (v i)` against `B i`, then outside one null
set, for all times `t`,
`f (X t) = f (X 0) + ∑ i, I i t + ∫_(0,t] (Df (X s) (b s) + 1/2 ∑ i, D²f (X s) (v i) (v i)) ds`. -/
theorem ito_formula [MeasurableSpace E] [OpensMeasurableSpace E]
    (hB : IsFilteredPreBrownianVector ℱ B P)
    (hBc : ∀ᵐ ω ∂P, ∀ i, Continuous (B i · ω)) (hX : Adapted ℱ X)
    (hb : ∀ᵐ ω ∂P, ∀ T, Integrable (b · ω) (timeMeasure T))
    (hXeq : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∑ i, B i t ω • v i + ∫ s, b s ω ∂timeMeasure t)
    (hf : ContDiff ℝ 2 f)
    (hI : ∀ i, IsItoIntegral ℱ P (B i) (fun s ω ↦ fderiv ℝ f (X s ω) (v i)) (I i)) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X 0 ω) + ∑ i, I i t ω +
      ∫ s, (fderiv ℝ f (X s ω) (b s ω) +
        2⁻¹ * ∑ i, fderiv ℝ (fderiv ℝ f) (X s ω) (v i) (v i)) ∂timeMeasure t := by
  have hXc := ae_continuous_of_eq_add_integral hBc hb hXeq
  have hD1 := hf.continuous_fderiv two_ne_zero
  have hD2 (i : ι) : Continuous fun x ↦ fderiv ℝ (fderiv ℝ f) x (v i) (v i) :=
    hf.continuous_fderiv_fderiv_apply le_rfl _ _
  have hind := TauCeti.indist_of_forall_ae_eq (X := fun t ω ↦ f (X t ω))
    (X' := fun t ω ↦ f (X 0 ω) + ∑ i, I i t ω + ((∫ s, fderiv ℝ f (X s ω) (b s ω) ∂timeMeasure t) +
        2⁻¹ * ∑ i, ∫ s, fderiv ℝ (fderiv ℝ f) (X s ω) (v i) (v i) ∂timeMeasure t))
    (hXc.mono fun ω hω ↦ hf.continuous.comp hω) ?_
    (ito_formula_ae_eq hB hBc hX hXc hb hXeq hf hI)
  · filter_upwards [hind, hXc, hb] with ω hω hXω hbω t
    have h2 (i : ι) : Integrable (fun s ↦ fderiv ℝ (fderiv ℝ f) (X s ω) (v i) (v i))
        (timeMeasure t) :=
      memLp_one_iff_integrable.1 (((hD2 i).comp hXω).memLp_timeMeasure 1 t)
    have h1 : Integrable (fun s ↦ fderiv ℝ f (X s ω) (b s ω)) (timeMeasure t) :=
      integrable_apply_timeMeasure (hD1.comp hXω) (hbω t)
    rw [hω t, integral_add h1 ((integrable_finsetSum _ fun i _ ↦ h2 i).const_mul _),
      integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ h2 i]
  · filter_upwards [hXc, hb, ae_all_iff.2 fun i ↦ (hI i).ae_continuous] with ω hXω hbω hIω
    refine (continuous_const.add (continuous_finsetSum _ fun i _ ↦ hIω i)).add
      ((continuous_integral_timeMeasure fun T ↦
        integrable_apply_timeMeasure (hD1.comp hXω) (hbω T)).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_integral_timeMeasure
        fun T ↦ memLp_one_iff_integrable.1 (((hD2 i).comp hXω).memLp_timeMeasure 1 T))))

/-- **Existence form of Itô's formula for Brownian motion with drift.** Under the hypotheses of
`TauCeti.Probability.IsFilteredPreBrownianVector.ito_formula`, if moreover each `Df (X) (v i)` is
predictable, then it has a strongly progressive Itô integral `I i` against `B i` which is a local
martingale, and outside one null set, for all times `t`,
`f (X t) = f (X 0) + ∑ i, I i t + ∫_(0,t] (Df (X s) (b s) + 1/2 ∑ i, D²f (X s) (v i) (v i)) ds`. -/
theorem exists_isItoIntegral_ito_formula [MeasurableSpace E] [OpensMeasurableSpace E]
    (hB : IsFilteredPreBrownianVector ℱ B P)
    (hBc : ∀ᵐ ω ∂P, ∀ i, Continuous (B i · ω)) (hX : Adapted ℱ X)
    (hb : ∀ᵐ ω ∂P, ∀ T, Integrable (b · ω) (timeMeasure T))
    (hXeq : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∑ i, B i t ω • v i + ∫ s, b s ω ∂timeMeasure t)
    (hf : ContDiff ℝ 2 f)
    (hpred : ∀ i, IsStronglyPredictable ℱ fun s ω ↦ fderiv ℝ f (X s ω) (v i)) :
    ∃ I : ι → ℝ≥0 → Ω → ℝ,
      (∀ i, IsItoIntegral ℱ P (B i) (fun s ω ↦ fderiv ℝ f (X s ω) (v i)) (I i) ∧
        IsStronglyProgressive ℱ (I i) ∧ Locally (fun Y ↦ Martingale Y ℱ P) ℱ (I i) P) ∧
      ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X 0 ω) + ∑ i, I i t ω +
        ∫ s, (fderiv ℝ f (X s ω) (b s ω) +
          2⁻¹ * ∑ i, fderiv ℝ (fderiv ℝ f) (X s ω) (v i) (v i)) ∂timeMeasure t := by
  have hXc := ae_continuous_of_eq_add_integral hBc hb hXeq
  have hloc (i : ι) : LocallyBrownianIntegrable ℱ P fun s ω ↦ fderiv ℝ f (X s ω) (v i) :=
    ⟨hpred i, hXc.mono fun ω hω T ↦ by
      simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def] using
        Continuous.memLp_timeMeasure (f := fun s ↦ fderiv ℝ f (X s ω) (v i))
          (((hf.continuous_fderiv two_ne_zero).comp hω).clm_apply continuous_const) 2 T⟩
  choose I hI hprog hmart using fun i ↦
    (hloc i).exists_isItoIntegral (hB.isFilteredPreBrownianReal i)
  exact ⟨I, fun i ↦ ⟨hI i, hprog i, hmart i⟩, ito_formula hB hBc hX hb hXeq hf hI⟩

end IsFilteredPreBrownianVector

end TauCeti.Probability

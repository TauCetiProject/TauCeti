/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
public import TauCeti.Probability.BrownianMotion.Vector.Filtered
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Frechet
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Probability.BrownianMotion.Vector.CrossVariation
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Topology.Instances.NNReal.UniformGrid

/-!
# Itô's formula for vector Brownian motion with drift

Let `B = (Bᵢ)ᵢ` be a coordinate vector pre-Brownian motion relative to a filtration, with almost
surely continuous coordinates, and let `X` be an adapted process in `ι → ℝ` whose paths solve

`X t = X 0 + σ B t + ∫_0^t v r dr`

for a constant `σ` and a drift `v` that is pathwise locally integrable. For a `C²` function
`f : (ι → ℝ) → ℝ` and Itô integrals `Iᵢ` of `∂ᵢ f (X)` against `Bᵢ`, almost surely and
simultaneously for all times `t`,

`f (X t) = f (X 0) + σ ∑ᵢ Iᵢ t + ∫_0^t (Df(X r) (v r) + σ² / 2 ∑ᵢ ∂ᵢ² f (X r)) dr`

(`TauCeti.Probability.IsFilteredPreBrownianVector.ito_formula`). No growth bound on `f` or its
derivatives, no moment assumption on the drift, and no usual conditions on the filtration are
needed. The generator `Df(x) v + σ² / 2 Δf(x)` appearing here is the one of diffusions such as
Dyson Brownian motion.

At a fixed time the proof splits the increment of `f (X)` over the uniform grids of `[0, t]`.
Pathwise, along partitions on which the quadratic sums of the driver stay bounded, the second-order
expansion with respect to the driver increments converges to the drift term
(`TauCeti.tendsto_sub_sum_fderiv_sub_sum_fderiv_fderiv_of_eq_add_integral`). In probability,
the first-order sums converge to `∑ᵢ Iᵢ t`
(`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub`) and the second-order sums to
the time integral of the Laplacian
(`TauCeti.Probability.IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_mul_sub`). An almost
surely convergent subsequence identifies the limits. Both sides have almost surely continuous
paths, so equality at each fixed time gives equality at all times outside one null set.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3, Theorem 3.6.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic
open scoped NNReal Topology

namespace TauCeti.Probability

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {B : ι → ℝ≥0 → Ω → ℝ}

namespace IsFilteredPreBrownianVector

variable [Fintype ι] [DecidableEq ι] {X v : ℝ≥0 → Ω → ι → ℝ} {f : (ι → ℝ) → ℝ}
  {I : ι → ℝ≥0 → Ω → ℝ}

omit [DecidableEq ι] in
/-- The drift term `Df(x r) (y r)` of Itô's formula is locally integrable along a continuous path
with locally integrable drift. -/
private theorem intervalIntegrable_fderiv_apply (hf : ContDiff ℝ 2 f) {x y : ℝ≥0 → ι → ℝ}
    (hx : Continuous x) {t : ℝ} (hy : IntervalIntegrable (fun r : ℝ ↦ y r.toNNReal) volume 0 t) :
    IntervalIntegrable (fun r : ℝ ↦ fderiv ℝ f (x r.toNNReal) (y r.toNNReal)) volume 0 t :=
  hy.continuousOn_clm_apply ((hf.continuous_fderiv two_ne_zero).comp
    (hx.comp continuous_real_toNNReal)).continuousOn

/-- The Laplacian term `σ² / 2 ∑ᵢ ∂ᵢ² f (x r)` of Itô's formula is continuous along a continuous
path. -/
private theorem continuous_laplacian_term (hf : ContDiff ℝ 2 f) (σ : ℝ) {x : ℝ≥0 → ι → ℝ}
    (hx : Continuous x) : Continuous fun r : ℝ ↦
      σ ^ 2 / 2 * ∑ i, fderiv ℝ (fderiv ℝ f) (x r.toNNReal) (Pi.single i 1) (Pi.single i 1) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
    (hf.continuous_fderiv_fderiv_apply le_rfl _ _).comp (hx.comp continuous_real_toNNReal))

/-- The first-order sums of Itô's formula converge to the sum of the Itô integrals. -/
private theorem tendstoInMeasure_sum_fderiv (hB : IsFilteredPreBrownianVector ℱ B P)
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hf : ContDiff ℝ 2 f)
    (hI : ∀ i, IsItoIntegral ℱ P (B i) (fun s ω ↦ fderiv ℝ f (X s ω) (Pi.single i 1)) (I i))
    {t : ℝ≥0} {N : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k))) (hzero : ∀ k, grid k 0 = 0)
    (hlast : ∀ k, grid k (N k) = t) {δ : ℕ → ℝ}
    (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k), fderiv ℝ f (X (grid k j) ω)
        (fun i ↦ B i (grid k (j + 1)) ω - B i (grid k j) ω)) atTop
      (fun ω ↦ ∑ i, I i t ω) := by
  have hf1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv two_ne_zero
  refine (TendstoInMeasure.finset_sum univ fun i _ ↦ (hI i).tendstoInMeasure_sum_mul_sub
    (hB.isFilteredPreBrownianReal i) hgrid hzero hlast hmesh hδ
    (hXc.mono fun ω hω s _ ↦ ((hf1.comp hω).clm_apply continuous_const).continuousWithinAt)
    (hXc.mono fun ω hω ↦ isCompact_Icc.bddAbove_image
      ((hf1.comp hω).clm_apply continuous_const).norm.continuousOn)).congr_left
    fun k ↦ ae_of_all _ fun ω ↦ ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  conv_rhs => rw [pi_eq_sum_univ' fun i ↦ B i (grid k (j + 1)) ω - B i (grid k j) ω, map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- The second-order sums of Itô's formula converge to the time integral of the Laplacian. -/
private theorem tendstoInMeasure_sum_fderiv_fderiv (hB : IsFilteredPreBrownianVector ℱ B P)
    (hX : Adapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hf : ContDiff ℝ 2 f)
    {a b : ℝ≥0} {N : ℕ → ℕ} {grid : ℕ → ℕ → ℝ≥0}
    (hgrid : ∀ k, MonotoneOn (grid k) (Iic (N k))) (hzero : ∀ k, grid k 0 = a)
    (hlast : ∀ k, grid k (N k) = b) {δ : ℕ → ℝ}
    (hmesh : ∀ k j, j < N k → (grid k (j + 1) : ℝ) - grid k j ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0)) :
    TendstoInMeasure P (fun k ω ↦ ∑ j ∈ range (N k), fderiv ℝ (fderiv ℝ f) (X (grid k j) ω)
        (fun i ↦ B i (grid k (j + 1)) ω - B i (grid k j) ω)
        (fun i ↦ B i (grid k (j + 1)) ω - B i (grid k j) ω)) atTop
      (fun ω ↦ ∫ r in (a : ℝ)..b,
        ∑ i, fderiv ℝ (fderiv ℝ f) (X r.toNNReal ω) (Pi.single i 1) (Pi.single i 1)) := by
  have hH := hf.continuous_fderiv_fderiv_apply le_rfl
  have h := TendstoInMeasure.finset_sum univ fun i _ ↦ TendstoInMeasure.finset_sum univ
    fun j _ ↦ hB.tendstoInMeasure_sum_mul_mul_sub
      (H := fun s ω ↦ fderiv ℝ (fderiv ℝ f) (X s ω) (Pi.single i 1) (Pi.single j 1))
      (fun u ↦ (hH _ _).measurable.comp (hX u)) (hXc.mono fun ω hω ↦ (hH _ _).comp hω)
      hgrid hzero hlast hmesh hδ i j
  refine (h.congr_left fun k ↦ ae_of_all _ fun ω ↦ ?_).congr_right (hXc.mono fun ω hω ↦ ?_)
  · -- Expand the second derivative on the diagonal in the coordinate basis.
    have hexp (L : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ) (y : ι → ℝ) :
        L y y = ∑ i, ∑ j, L (Pi.single i 1) (Pi.single j 1) * (y i * y j) := by
      conv_lhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    simp only [hexp]
    symm
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [intervalIntegral.integral_finsetSum (f := fun i (r : ℝ) ↦
      fderiv ℝ (fderiv ℝ f) (X r.toNNReal ω) (Pi.single i 1) (Pi.single i 1)) fun i _ ↦
      ((hH _ _).comp (hω.comp continuous_real_toNNReal)).intervalIntegrable _ _]

/-- **Itô's formula at a fixed time.** -/
private theorem ito_formula_ae_eq (hB : IsFilteredPreBrownianVector ℱ B P)
    (hBc : ∀ᵐ ω ∂P, ∀ i, Continuous (B i · ω)) (hX : Adapted ℱ X) {σ : ℝ}
    (hv : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ ↦ v r.toNNReal ω) volume 0 t)
    (hpath : ∀ᵐ ω ∂P, ∀ t,
      X t ω = X 0 ω + σ • (fun i ↦ B i t ω) + ∫ r in (0 : ℝ)..t, v r.toNNReal ω)
    (hXc : ∀ᵐ ω ∂P, Continuous (X · ω)) (hf : ContDiff ℝ 2 f)
    (hI : ∀ i, IsItoIntegral ℱ P (B i) (fun s ω ↦ fderiv ℝ f (X s ω) (Pi.single i 1)) (I i))
    (t : ℝ≥0) :
    (fun ω ↦ f (X t ω)) =ᵐ[P] fun ω ↦ f (X 0 ω) + σ * ∑ i, I i t ω +
      ∫ r in (0 : ℝ)..t, (fderiv ℝ f (X r.toNNReal ω) (v r.toNNReal ω) + σ ^ 2 / 2 *
        ∑ i, fderiv ℝ (fderiv ℝ f) (X r.toNNReal ω) (Pi.single i 1) (Pi.single i 1)) := by
  -- The uniform grids of `[0, t]` with `k + 1` steps.
  obtain ⟨grid, δ, hgrid, hzero, hlast, hmesh, hδ⟩ := TauCeti.exists_uniform_grids t
  -- First- and second-order sums, and the quadratic sums of the driver, converge in probability;
  -- select a common almost surely convergent subsequence.
  have hL := tendstoInMeasure_sum_fderiv hB hXc hf hI hgrid hzero hlast hmesh hδ
  have hQ := tendstoInMeasure_sum_fderiv_fderiv hB hX hXc hf hgrid hzero hlast hmesh hδ
  have hN := TendstoInMeasure.finset_sum univ fun i _ ↦ hB.tendstoInMeasure_sum_mul_mul_sub
    (H := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (ae_of_all _ fun _ ↦ continuous_const)
    hgrid hzero hlast hmesh hδ i i
  obtain ⟨φ, hφ, hae⟩ := ((hL.prodMk hQ).prodMk hN).exists_seq_tendsto_ae
  filter_upwards [hae, hBc, hv, hpath, hXc] with ω hae hBω hvω hpω hXω
  -- Along the subsequence, the quadratic sums of the driver are eventually bounded.
  have hK := hae.snd_nhds.eventually (gt_mem_nhds (lt_add_one _))
  have hσ0 : σ • (fun i ↦ B i 0 ω) = 0 := by
    have h0 := hpω 0
    rw [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at h0
    calc σ • (fun i ↦ B i 0 ω) = X 0 ω + σ • (fun i ↦ B i 0 ω) - X 0 ω := by abel
      _ = 0 := by rw [← h0, sub_self]
  -- The quadratic sums of the driver are at most the sums over its coordinates.
  have hQ (j : ℕ) : ∑ m ∈ range (φ j + 1),
      ‖(fun i ↦ B i (grid (φ j) (m + 1)) ω) - fun i ↦ B i (grid (φ j) m) ω‖ ^ 2 ≤
      ∑ i, ∑ m ∈ range (φ j + 1), 1 * ((B i (grid (φ j) (m + 1)) ω - B i (grid (φ j) m) ω) *
        (B i (grid (φ j) (m + 1)) ω - B i (grid (φ j) m) ω)) := by
    rw [Finset.sum_comm]
    refine sum_le_sum fun m _ ↦ (Pi.norm_pow_le_sum_norm_pow _ two_ne_zero).trans_eq ?_
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq, abs_mul_abs_self, one_mul]
  -- The pathwise second-order expansion with respect to the driver increments, in real time.
  have hdet := TauCeti.tendsto_sub_sum_fderiv_sub_sum_fderiv_fderiv_of_eq_add_integral
    (f := f) (x := fun s : ℝ ↦ X s.toNNReal ω) (w := fun s : ℝ ↦ fun i ↦ B i s.toNNReal ω)
    (v := fun s : ℝ ↦ v s.toNNReal ω) (σ := σ) (a := 0) (b := t) (fun s _ ↦ hf.contDiffAt)
    (continuous_pi fun i ↦ (hBω i).comp continuous_real_toNNReal).continuousOn (hvω t)
    (fun s hs ↦ by
      rw [Real.toNNReal_zero, smul_sub, hσ0, sub_zero]
      simpa only [Real.coe_toNNReal s hs.1] using hpω s.toNNReal)
    (l := atTop) (n := fun j ↦ φ j + 1) (t := fun j m ↦ grid (φ j) m)
    (fun j ↦ NNReal.coe_mono.comp_monotoneOn (hgrid _)) (fun j ↦ by simp [hzero])
    (fun j ↦ congrArg NNReal.toReal (hlast _)) (δ := fun j ↦ δ (φ j))
    (fun j m hm ↦ hmesh _ m hm) (hδ.comp hφ.tendsto_atTop)
    (hK.mono fun j hj ↦ by simpa only [Real.toNNReal_coe] using (hQ j).trans hj.le)
  simp only [Real.toNNReal_coe, Real.toNNReal_zero] at hdet
  have hlim := (tendsto_const_nhds (x := f (X t ω) - f (X 0 ω))).sub
    (hae.fst_nhds.fst_nhds.const_smul σ) |>.sub (hae.fst_nhds.snd_nhds.const_smul (σ ^ 2 / 2))
  have huniq := tendsto_nhds_unique hdet hlim
  simp only [smul_eq_mul, NNReal.coe_zero] at huniq
  rw [intervalIntegral.integral_add
    (intervalIntegrable_fderiv_apply (x := fun s ↦ X s ω) (y := fun s ↦ v s ω) hf hXω (hvω t))
    ((continuous_laplacian_term (x := fun s ↦ X s ω) hf σ hXω).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  linarith

/-- **Itô's formula for vector Brownian motion with drift.** Let `B` be a coordinate vector
pre-Brownian motion relative to the filtration with almost surely continuous coordinates, and let
`X` be an adapted process whose paths solve `X t = X 0 + σ B t + ∫_0^t v r dr` with a pathwise
locally integrable drift `v`. For a `C²` function `f` and Itô integrals `Iᵢ` of `∂ᵢ f (X)`
against `Bᵢ`, outside one null set and simultaneously for all times `t`,
`f (X t) = f (X 0) + σ ∑ᵢ Iᵢ t + ∫_0^t (Df(X r) (v r) + σ² / 2 ∑ᵢ ∂ᵢ² f (X r)) dr`. No growth
or moment condition on `f`, on its derivatives or on the drift is needed. -/
theorem ito_formula (hB : IsFilteredPreBrownianVector ℱ B P)
    (hBc : ∀ i, ∀ᵐ ω ∂P, Continuous (B i · ω)) (hX : Adapted ℱ X) {σ : ℝ}
    (hv : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ ↦ v r.toNNReal ω) volume 0 t)
    (hpath : ∀ᵐ ω ∂P, ∀ t,
      X t ω = X 0 ω + σ • (fun i ↦ B i t ω) + ∫ r in (0 : ℝ)..t, v r.toNNReal ω)
    (hf : ContDiff ℝ 2 f)
    (hI : ∀ i, IsItoIntegral ℱ P (B i) (fun s ω ↦ fderiv ℝ f (X s ω) (Pi.single i 1)) (I i)) :
    ∀ᵐ ω ∂P, ∀ t, f (X t ω) = f (X 0 ω) + σ * ∑ i, I i t ω +
      ∫ r in (0 : ℝ)..t, (fderiv ℝ f (X r.toNNReal ω) (v r.toNNReal ω) + σ ^ 2 / 2 *
        ∑ i, fderiv ℝ (fderiv ℝ f) (X r.toNNReal ω) (Pi.single i 1) (Pi.single i 1)) := by
  have hBc' : ∀ᵐ ω ∂P, ∀ i, Continuous (B i · ω) := ae_all_iff.2 hBc
  have hXc : ∀ᵐ ω ∂P, Continuous (X · ω) := by
    filter_upwards [hBc', hv, hpath] with ω hBω hvω hpω
    have h : Continuous fun t : ℝ≥0 ↦
        X 0 ω + σ • (fun i ↦ B i t ω) + ∫ r in (0 : ℝ)..t, v r.toNNReal ω :=
      (continuous_const.fun_add (continuous_const.fun_smul (continuous_pi hBω))).fun_add
        (intervalIntegral.continuous_primitive_toNNReal (g := fun t ↦ v t ω) hvω)
    exact h.congr fun t ↦ (hpω t).symm
  refine TauCeti.indist_of_forall_ae_eq (hXc.mono fun ω hω ↦ hf.continuous.comp hω) ?_
    (ito_formula_ae_eq hB hBc' hX hv hpath hXc hf hI)
  filter_upwards [hXc, ae_all_iff.2 fun i ↦ (hI i).ae_continuous, hv] with ω hXω hIω hvω
  exact (continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ hIω i))).add
    (intervalIntegral.continuous_primitive_toNNReal (g := fun s ↦ fderiv ℝ f (X s ω) (v s ω) +
      σ ^ 2 / 2 * ∑ i, fderiv ℝ (fderiv ℝ f) (X s ω) (Pi.single i 1) (Pi.single i 1)) fun s ↦
        (intervalIntegrable_fderiv_apply (x := fun s ↦ X s ω) (y := fun s ↦ v s ω) hf hXω
          (hvω s)).add
          ((continuous_laplacian_term (x := fun s ↦ X s ω) hf σ hXω).intervalIntegrable _ _))

end IsFilteredPreBrownianVector

end TauCeti.Probability

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
public import TauCeti.Probability.BrownianMotion.Vector.Filtered
public import TauCeti.Probability.Process.TimeMeasure
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic
import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Covariation
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Probability.Process.PathwiseTaylor
import TauCeti.Topology.Instances.NNReal.UniformGrid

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
a deterministic statement (`TauCeti.Probability.tendsto_sum_taylor_of_eq_add_integral`), which
follows from Föllmer's pathwise Taylor expansion.

The Brownian sums converge in probability: the first-order sums to `∑ i, I i t`
(`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub`), the second-order sums to
`∑ i, ∫ D²f(X s)(v i, v i) ds` by the weighted covariation of the coordinates
(`IsFilteredPreBrownianVector.tendstoInMeasure_sum_mul_sub_mul_sub`),
and the sums of squared increments to `t` for each coordinate. Along a subsequence all three
converge almost surely, and the deterministic statement identifies the limits
(`TauCeti.Probability.apply_eq_add_integral_of_tendsto_sum`). Both sides of the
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

namespace IsFilteredPreBrownianVector

variable [CompleteSpace E] {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ} {v : ι → E} {X b : ℝ≥0 → Ω → E}
  {I : ι → ℝ≥0 → Ω → ℝ}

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

/-- **Itô's formula at a fixed time**, with the drift and second-order terms as separate time
integrals. -/
private theorem ito_formula_ae_eq [MeasurableSpace E] [OpensMeasurableSpace E]
    (hB : IsFilteredPreBrownianVector ℱ B P)
    (hBc : ∀ᵐ ω ∂P, ∀ i, Continuous (B i · ω)) (hX : Adapted ℱ X)
    (hb : ∀ᵐ ω ∂P, ∀ T, Integrable (b · ω) (timeMeasure T))
    (hXeq : ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∑ i, B i t ω • v i + ∫ s, b s ω ∂timeMeasure t)
    (hf : ContDiff ℝ 2 f)
    (hI : ∀ i, IsItoIntegral ℱ P (B i) (fun s ω ↦ fderiv ℝ f (X s ω) (v i)) (I i)) (t : ℝ≥0) :
    (fun ω ↦ f (X t ω)) =ᵐ[P] fun ω ↦ f (X 0 ω) + ∑ i, I i t ω +
      ((∫ s, fderiv ℝ f (X s ω) (b s ω) ∂timeMeasure t) +
        2⁻¹ * ∑ i, ∫ s, fderiv ℝ (fderiv ℝ f) (X s ω) (v i) (v i) ∂timeMeasure t) := by
  classical
  have hXc := ae_continuous_of_eq_add_integral hBc hb hXeq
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
      hB.tendstoInMeasure_sum_mul_sub_mul_sub i j
        (H := fun s ω ↦ fderiv ℝ (fderiv ℝ f) (X s ω) (v i) (v j))
        (fun r _ ↦ (hD2 i j).measurable.comp (hX r))
        (hXc.mono fun ω hω ↦ ((hD2 i j).comp hω).continuousOn) hgrid hzero hlast hmesh hδ
  -- The sums of squared increments of each coordinate converge to `t`.
  have hQ := TendstoInMeasure.finset_sum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
    (hB.isPreBrownianReal i).tendstoInMeasure_sum_range_sub_sq hgrid hzero hlast
      (fun k j hj ↦ hmesh k j hj) hδ
  -- Along a subsequence, the three families converge almost surely.
  obtain ⟨ns, hns, hae⟩ := ((hS1.prodMk hS2).prodMk hQ).exists_seq_tendsto_ae
  filter_upwards [hae, hXeq, hb, hBc] with ω hω hωX hωb hωB
  have h := apply_eq_add_integral_of_tendsto_sum hf (β := fun i s ↦ B i s ω) hωB hωb
    (x := (X · ω)) hωX
    (u := fun k ↦ grid (ns k)) (N := fun k ↦ ns k + 1) (fun k ↦ hgrid _) (fun k ↦ hzero _)
    (fun k ↦ hlast _) (fun k m hm ↦ hmesh _ m hm) (hδ.comp hns.tendsto_atTop)
    (by simpa only [smul_eq_mul, mul_comm] using hω.fst_nhds.fst_nhds)
    (by simpa only [smul_eq_mul, mul_comm] using hω.fst_nhds.snd_nhds) hω.snd_nhds
  simp only [sum_ite_eq, Finset.mem_univ, ite_true, NNReal.coe_zero, smul_eq_mul] at h
  simp only [integral_timeMeasure] at h ⊢
  linarith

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
    (ito_formula_ae_eq hB hBc hX hb hXeq hf hI)
  · filter_upwards [hind, hXc, hb] with ω hω hXω hbω t
    have h2 (i : ι) : Integrable (fun s ↦ fderiv ℝ (fderiv ℝ f) (X s ω) (v i) (v i))
        (timeMeasure t) :=
      memLp_one_iff_integrable.1 (((hD2 i).comp hXω).memLp_timeMeasure 1 t)
    have h1 : Integrable (fun s ↦ fderiv ℝ f (X s ω) (b s ω)) (timeMeasure t) :=
      integrable_clm_apply_timeMeasure (hD1.comp hXω).continuousOn (hbω t)
    rw [hω t, integral_add h1 ((integrable_finsetSum _ fun i _ ↦ h2 i).const_mul _),
      integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun i _ ↦ h2 i]
  · filter_upwards [hXc, hb, ae_all_iff.2 fun i ↦ (hI i).ae_continuous] with ω hXω hbω hIω
    refine (continuous_const.add (continuous_finsetSum _ fun i _ ↦ hIω i)).add
      ((continuous_integral_timeMeasure fun T ↦
        integrable_clm_apply_timeMeasure (hD1.comp hXω).continuousOn (hbω T)).add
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
  have hloc (i : ι) := (hpred i).locallyBrownianIntegrable_of_ae_continuous (hXc.mono fun ω hω ↦
    ((hf.continuous_fderiv two_ne_zero).comp hω).clm_apply continuous_const)
  choose I hI hprog hmart using fun i ↦
    (hloc i).exists_isItoIntegral (hB.isFilteredPreBrownianReal i)
  exact ⟨I, fun i ↦ ⟨hI i, hprog i, hmart i⟩, ito_formula hB hBc hX hb hXeq hf hI⟩

end IsFilteredPreBrownianVector

end TauCeti.Probability

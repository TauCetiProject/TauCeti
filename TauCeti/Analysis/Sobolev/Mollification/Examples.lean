/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import TauCeti.Analysis.Normed.Group.Real
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Sign.Basic
import TauCeti.MeasureTheory.Function.Sign.LpSeminorm

/-!
# Endpoint example: mollification of `|x|` on `ℝ`

The absolute value `x ↦ |x|` on `ℝ` illustrates the endpoint behaviour of Sobolev mollification:
its mollifications are smooth, agree identically with `|x|` for `|x| ≥ φ.rOut` by symmetry of
the bump (`TauCeti.normed_convolution_abs_eq_of_le_abs`), and have derivatives converging to `sign`
in `Lᵖ(K)` for every `1 ≤ p < ∞` and compact `K`, while any function continuous at `0` — in
particular the derivative of any mollification — stays at `L^∞(B(0, r))` distance at least `1` from
`sign`.

## Main declarations

* `ContDiffBump.deriv_normed_convolution_abs`: derivative of `φ.normed volume ⋆ |·|`.
* `TauCeti.tendsto_eLpNorm_deriv_normed_convolution_abs_sub_sign`: `Lᵖ(K)` convergence to
  `sign` for `1 ≤ p < ∞`.
* `TauCeti.one_le_eLpNorm_top_deriv_normed_convolution_abs_sub_sign`: `L^∞` convergence fails near
  `0`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Chapter 5, §5.3.1.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal Topology

namespace TauCeti

/-- The derivative of `φ.normed volume ⋆ |·|` is `φ.normed volume ⋆ sign`. -/
theorem _root_.ContDiffBump.deriv_normed_convolution_abs (φ : ContDiffBump (0 : ℝ))
    (x : ℝ) :
    deriv (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (abs : ℝ → ℝ)) x =
      (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun y : ℝ => (SignType.sign y : ℝ)) x := by
  have hDu_loc : LocallyIntegrable
      (fun y : ℝ => (SignType.sign y : ℝ) • ContinuousLinearMap.id ℝ ℝ) volume :=
    (memLp_top_of_bound (f := fun y : ℝ => (SignType.sign y : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (measurable_coe_sign.aestronglyMeasurable.smul aestronglyMeasurable_const) 1
      (.of_forall fun y => by
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
        exact SignType.norm_coe_le_one (SignType.sign y))).locallyIntegrable le_top
  have h := hasWeakFDerivOn_abs.fderiv_convolution_right continuous_abs.locallyIntegrable hDu_loc
    (φ.normed volume) φ.contDiff_normed φ.hasCompactSupport_normed x (fun _ _ => trivial)
  rw [convolution_flip, convolution_flip] at h
  change fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (abs : ℝ → ℝ)) x 1 = _
  rw [h]
  have hint : Integrable (fun t : ℝ => φ.normed volume t •
      ((SignType.sign (x - t) : ℝ) • ContinuousLinearMap.id ℝ ℝ)) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed hDu_loc x
  simp only [convolution_def, lsmul_apply]
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

/-- On every compact set `K ⊆ ℝ` and for every `1 ≤ p < ∞`, the derivatives of the mollifications
of `|·|` converge to `sign` in `Lᵖ(K)`. -/
theorem tendsto_eLpNorm_deriv_normed_convolution_abs_sub_sign {K : Set ℝ} (hK : IsCompact K)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ (∞ : ℝ≥0∞)) {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : ℝ)} (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm
      (fun x => deriv ((φ i).normed volume ⋆[lsmul ℝ ℝ, volume] (abs : ℝ → ℝ)) x -
        (SignType.sign x : ℝ)) p (volume.restrict K)) l (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hmem : MemLp (fun y : ℝ => (SignType.sign y : ℝ)) p
      (volume.restrict (thickening 1 K)) := by
    have : IsFiniteMeasure (volume.restrict (thickening 1 K)) :=
      isFiniteMeasure_restrict.2
        ((measure_mono (thickening_subset_cthickening 1 K)).trans_lt
          hK.cthickening.measure_lt_top).ne
    exact (memLp_top_of_bound measurable_coe_sign.aestronglyMeasurable 1
      (.of_forall fun y => SignType.norm_coe_le_one (SignType.sign y))).mono_exponent le_top
  refine (tendsto_eLpNorm_normed_convolution_sub_restrict hp hφ one_pos hmem).congr fun i => ?_
  congr 1
  ext x
  rw [(φ i).deriv_normed_convolution_abs x, Pi.sub_apply]

/-- The derivatives of the mollifications of `|·|` do not converge to `sign` in `L^∞` near `0`:
they stay at `L^∞(B(0, r))` distance at least `1` from `sign` for every `r > 0`. -/
theorem one_le_eLpNorm_top_deriv_normed_convolution_abs_sub_sign {r : ℝ} (hr : 0 < r)
    (φ : ContDiffBump (0 : ℝ)) :
    1 ≤ eLpNorm (fun x : ℝ => deriv (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (abs : ℝ → ℝ)) x -
      (SignType.sign x : ℝ)) ∞ (volume.restrict (ball 0 r)) := by
  have hsm : ContDiff ℝ ∞ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] (abs : ℝ → ℝ)) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
      continuous_abs.locallyIntegrable
  exact one_le_eLpNorm_top_sub_sign_of_continuousAt
    ((hsm.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt hr

end TauCeti

end

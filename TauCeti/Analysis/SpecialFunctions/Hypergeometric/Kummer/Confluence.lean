/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Confluence
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence.Congr

/-!
# Confluence of the regularized Gauss function

As the real upper parameter `t` tends to infinity, the rescaled Gauss function
`𝐅(a, t; c; z/t)` converges to the regularized Kummer function `𝐌(a, c, z)`, locally
uniformly in `z`. Regularization allows every complex lower parameter `c`.

This is the case `𝐚 = (a)`, `𝐛 = (c)` of the upper confluence of the generalized
hypergeometric function, restricted to real `t`: near every point `z` and for large `t`, the
argument `z/t` lies in the unit disk, where the Gauss function is the generalized one.
Every fixed disk eventually lies in the domain of holomorphy of the rescaled functions, so
all argument derivatives converge locally uniformly as well. Scaling the argument by a further
factor of `1/t` gives the constant limit `1/Γ(c)`.

## References

* N. N. Lebedev, *Special Functions and Their Applications*, §9.9, (9.9.3).
-/

public section

open Filter Topology
open scoped BigOperators

namespace Complex

/-- The regularized Gauss functions with upper parameter `t → +∞` and argument `z/t`
converge locally uniformly in `z` to the regularized Kummer function. This is the case
`𝐚 = (a)`, `𝐛 = (c)` of
`Complex.tendstoLocallyUniformly_regularizedGeneralizedHypergeometric_confluence_top`. -/
theorem tendstoLocallyUniformly_regularizedGaussHGFun_div_atTop (a c : ℂ) :
    TendstoLocallyUniformly (fun (t : ℝ) (z : ℂ) ↦ regularizedGaussHGFun a t c (z / t))
      (regularizedHGFun {a} {c}) atTop := by
  have h := (tendstoLocallyUniformly_regularizedGeneralizedHypergeometric_confluence_top
    (a := {a}) (b := {c}) le_rfl).comp_tendsto (RCLike.tendsto_ofReal_atTop_cobounded ℂ)
  rw [funext (regularizedGeneralizedHypergeometric_of_card_ne (a := {a}) (b := {c}) (by simp)),
    ← tendstoLocallyUniformlyOn_univ] at h
  rw [← tendstoLocallyUniformlyOn_univ]
  refine h.congr_eventually fun z _ ↦ ?_
  -- Near `z` and for large `t`, `z / t` lies in the unit disk, where both functions are the
  -- regularized series `𝐅(t, a; c; ·)`.
  have hz : ∀ᶠ w in 𝓝[Set.univ] z, ‖w‖ < ‖z‖ + 1 :=
    nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually_lt continuousAt_const
      (lt_add_one _))
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (‖z‖ + 1)),
    tendsto_snd.eventually hz] with q ht hw
  have ht' : 0 < q.1 := by linarith [norm_nonneg z]
  have hq : ‖q.2 / (q.1 : ℂ)‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg ht'.le, div_lt_one ht']
    exact hw.trans_le ht
  refine (regularizedGeneralizedHypergeometric_eventuallyEq hq).eq_of_nhds.trans ?_
  rw [← Multiset.insert_eq_cons, Multiset.pair_comm, regularizedGaussHGFun,
    regularizedGaussHGFunSeries, regularizedHGFun]
  rfl

/-- Gauss's confluence limit at any fixed complex argument, including at poles of `Γ(c)`. -/
theorem tendsto_regularizedGaussHGFun_div_atTop (a c z : ℂ) :
    Tendsto (fun t : ℝ ↦ regularizedGaussHGFun a t c (z / t)) atTop
      (𝓝 (regularizedHGFun {a} {c} z)) :=
  (tendstoLocallyUniformly_regularizedGaussHGFun_div_atTop a c).tendsto_at z

/-- With argument `z/t²`, the regularized Gauss function tends to the constant term of
the Kummer series. -/
theorem tendsto_regularizedGaussHGFun_div_sq_atTop (a c z : ℂ) :
    Tendsto (fun t : ℝ ↦ regularizedGaussHGFun a t c (z / (t : ℂ) ^ 2)) atTop
      (𝓝 (Gamma c)⁻¹) := by
  have hz : Tendsto (fun t : ℝ ↦ z / (t : ℂ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal.const_mul z
  simpa [div_div, ← sq, regularizedHGFun_zero, regularizedHGFunCoeff_singleton_zero] using
    (tendstoLocallyUniformly_regularizedGaussHGFun_div_atTop a c).tendsto_comp
      (differentiable_regularizedHGFun_of_card_le (by simp)).continuous.continuousAt hz

/-- All argument derivatives of the rescaled Gauss functions converge locally uniformly to
the corresponding Kummer derivatives. In particular this applies to both derivatives in
the hypergeometric differential equation. -/
theorem tendstoLocallyUniformly_iteratedDeriv_regularizedGaussHGFun_div_atTop (a c : ℂ) (k : ℕ) :
    TendstoLocallyUniformly
      (fun t : ℝ ↦ iteratedDeriv k (fun z : ℂ ↦ regularizedGaussHGFun a t c (z / t)))
      (iteratedDeriv k (regularizedHGFun {a} {c})) atTop := by
  rw [← tendstoLocallyUniformlyOn_univ, ← Metric.iUnion_ball_nat (0 : ℂ)]
  refine tendstoLocallyUniformlyOn_iUnion (fun _ ↦ Metric.isOpen_ball) fun n ↦ ?_
  have h := tendstoLocallyUniformly_regularizedGaussHGFun_div_atTop a c
  apply h.tendstoLocallyUniformlyOn.iteratedDeriv _ Metric.isOpen_ball k
  filter_upwards [eventually_gt_atTop (n : ℝ)] with t ht
  intro z hz
  have ht' := (Nat.cast_nonneg n).trans_lt ht
  have hzt : ‖z / (t : ℂ)‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg ht'.le, div_lt_one ht']
    exact (mem_ball_zero_iff.mp hz).trans ht
  exact ((analyticAt_regularizedGaussHGFun a t c hzt).differentiableAt.comp z
    (differentiableAt_id.div_const _)).differentiableWithinAt

end Complex

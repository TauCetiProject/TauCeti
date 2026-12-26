/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.OrnsteinUhlenbeck.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.InformationTheory.KullbackLeibler.SmoothVariational
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.Multivariate
import TauCeti.Probability.Concentration.Poincare.RelativeEntropy
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.OrnsteinUhlenbeck.Commutation
import TauCeti.Probability.OrnsteinUhlenbeck.DirichletForm

/-!
# Decay of relative entropy along the Ornstein–Uhlenbeck semigroup

Let `γ` be the standard Gaussian law on `EuclideanSpace ℝ ι`. If a probability law `μ` evolves by
the Ornstein–Uhlenbeck kernels `ouKernel t`, its relative entropy with respect to `γ` decays at
the exponential rate `2`:

  `klDiv (μ.bind (ouKernel t)) γ ≤ e^(-2t) klDiv μ γ` for `t ≥ 0`.

There is no assumption on `μ`: when `klDiv μ γ = ∞` the bound is trivial. It is an equality for
translates of `γ`. Neither remaining hypothesis can be dropped. The law `γ` itself does not stay
invariant at negative times, and for a finite measure the relative entropy carries a mass
correction which does not decay: twice the Gaussian law is invariant and has positive relative
entropy.

The proof is dual to the usual one, which differentiates the entropy of the density. By the
Donsker–Varadhan formula over smooth compactly supported functions, the decay follows from

  `e^(-2t) log ∫ exp (e^(2t) P_t f) dγ ≤ log ∫ e^f dγ`

for such `f`. Here `G_t = e^(2t) P_t f` solves `∂ₜ G = 2 G + L G`, where `L` is the generator.
After an integration by parts, the derivative of the left side is nonpositive exactly by the
logarithmic Sobolev inequality for the tilt of `γ` by `G_t`. All the functions involved are
bounded and smooth, so no regularization of `μ` is needed. Conversely, the decay applied to the tilt
of `γ` by `G_t` gives the inequality for every bounded measurable `f`.

## Main statements

* `TauCeti.Probability.klDiv_bind_ouKernel_le`: decay of relative entropy.
* `TauCeti.Probability.exp_mul_log_integral_exp_ouSemigroup_le`: the inequality for functions, for
  every bounded measurable `f`.

## References

* R. van Handel, *Probability in High Dimension*, APC 550 lecture notes, Princeton University
  (2016), Theorem 3.20 and Theorem 3.24.
* M. Raginsky and I. Sason, *Concentration of Measure Inequalities in Information Theory,
  Communications and Coding*, arXiv:1212.4663, Section 3.2.3, Corollary 3.2.1.
-/

public section

open Filter InformationTheory Laplacian MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

/-- The logarithmic Sobolev inequality for the tilt of the Gaussian law by `G`, in real form. -/
private theorem integral_mul_exp_sub_log_le {G : EuclideanSpace ℝ ι → ℝ} (hG : ContDiff ℝ 1 G)
    {C D : ℝ} (hC : ∀ x, |G x| ≤ C) (hD : ∀ x, ‖∇ G x‖ ≤ D) :
    2 * ∫ x, Real.exp (G x) * G x ∂γ -
        2 * (∫ x, Real.exp (G x) ∂γ) * Real.log (∫ x, Real.exp (G x) ∂γ) ≤
      ∫ x, Real.exp (G x) * ‖∇ G x‖ ^ 2 ∂γ := by
  have hexp : Integrable (fun x ↦ Real.exp (G x)) γ :=
    integrable_exp_of_ae_abs_le hG.continuous.aemeasurable (ae_of_all _ hC)
  set Z := ∫ x, Real.exp (G x) ∂γ with hZdef
  have hZ : 0 < Z := integral_exp_pos hexp
  have := isProbabilityMeasure_tilted hexp
  have hGi : Integrable G (Measure.tilted γ G) :=
    .of_mem_Icc (-C) C hG.continuous.aemeasurable (ae_of_all _ fun x ↦ abs_le.1 (hC x))
  have hgc : Continuous (∇ G) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hG.continuous_fderiv one_ne_zero)
  have hgm : MemLp (∇ G) 2 (Measure.tilted γ G) :=
    .of_bound hgc.aestronglyMeasurable D (ae_of_all _ hD)
  -- The relative entropy of the tilt is at least the variational objective at `G`.
  have h1 := (ofReal_integral_sub_log_integral_exp_le_klDiv hGi hexp).trans
    ((logSobolevInequality_stdGaussian _).klDiv_tilted_le hG hexp)
  rw [(hgm.integrable_norm_pow two_ne_zero).lintegral_enorm_pow_eq_ofReal_integral,
    ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)),
    integral_tilted, integral_tilted] at h1
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div, ← hZdef, one_mul] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hZ.le
  have h4 (a : ℝ) : Z * (a / Z) = a := mul_div_cancel₀ a hZ.ne'
  rw [mul_sub, h4, ← mul_div_assoc, h4] at h3
  linarith

/-- Integrating the generator by parts in the logarithmic Sobolev inequality: for a bounded function
`G` with bounded first and second derivatives, `∫ e^G (2 G + L G) dγ ≤ 2 Z log Z` where
`Z = ∫ e^G dγ`. -/
private theorem integral_exp_mul_add_ouGenerator_le {G : EuclideanSpace ℝ ι → ℝ}
    (hG : ContDiff ℝ 1 G) (hG' : Differentiable ℝ (fderiv ℝ G)) {C D D' : ℝ}
    (hC : ∀ x, |G x| ≤ C) (hD : ∀ x, ‖fderiv ℝ G x‖ ≤ D)
    (hD' : ∀ x, ‖fderiv ℝ (fderiv ℝ G) x‖ ≤ D')
    (hL : Integrable (fun x ↦ Real.exp (G x) * ouGenerator G x) γ) :
    ∫ x, Real.exp (G x) * (2 * G x + ouGenerator G x) ∂γ ≤
      2 * (∫ x, Real.exp (G x) ∂γ) * Real.log (∫ x, Real.exp (G x) ∂γ) := by
  have hgrad (x) : ∇ (fun x ↦ Real.exp (G x)) x = Real.exp (G x) • ∇ G x := by
    simp only [gradient]
    rw [fderiv_exp (hG.differentiable one_ne_zero x), map_smul]
  have hexp (x) : ‖Real.exp (G x)‖ ≤ Real.exp C := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (le_of_abs_le (hC x))
  have hparts := integral_mul_ouGenerator (f := fun x ↦ Real.exp (G x)) (m₁ := 0) (m₂ := 0)
    (C₁ := Real.exp C * D) (C₂ := D') (hG.exp.differentiable one_ne_zero) (fun x ↦ by
      rw [← norm_gradient_eq_norm_fderiv, hgrad, norm_smul, norm_gradient_eq_norm_fderiv, pow_zero,
        mul_one]
      exact mul_le_mul (hexp x) (hD x) (norm_nonneg _) (Real.exp_pos _).le)
    hG' (fun x ↦ by simpa [← norm_fderiv_fderiv] using hD' x)
  simp_rw [hgrad, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial] at hparts
  have hi : Integrable (fun x ↦ Real.exp (G x) * G x) γ :=
    (Integrable.of_bound hG.continuous.rexp.aestronglyMeasurable _ (ae_of_all _ hexp)).mul_bdd
      hG.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hls := integral_mul_exp_sub_log_le hG hC fun x ↦
    (norm_gradient_eq_norm_fderiv G x).trans_le (hD x)
  calc _ = ∫ x, (2 * (Real.exp (G x) * G x) + Real.exp (G x) * ouGenerator G x) ∂γ :=
        integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    _ ≤ _ := by
        rw [integral_add (hi.const_mul _) hL, integral_const_mul, hparts]
        linarith

/-- A `C²` function of compact support is bounded together with its first two derivatives and its
image under the generator. -/
private theorem exists_bounds_of_hasCompactSupport {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∃ C, ∀ x, |f x| ≤ C ∧ ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧
      |ouGenerator f x| ≤ C := by
  have hLc : HasCompactSupport (ouGenerator f) := by
    refine .intro hfc fun x hx ↦ ?_
    rw [ouGenerator_eq_laplacian_sub_fderiv, laplacian_of_notMem_tsupport hx,
      fderiv_of_notMem_tsupport ℝ hx]
    simp
  obtain ⟨C₀, hC₀⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨C₁, hC₁⟩ :=
    (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv two_ne_zero)
  obtain ⟨C₂, hC₂⟩ :=
    (hfc.iteratedFDeriv 2).exists_bound_of_continuous (hf.continuous_iteratedFDeriv le_rfl)
  obtain ⟨C₃, hC₃⟩ := hLc.exists_bound_of_continuous hf.continuous_ouGenerator
  refine ⟨max (max C₀ C₁) (max C₂ C₃), fun x ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (hC₀ x).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hC₁ x).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (hC₂ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC₃ x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The solution `e^(2s) P_s f` of `∂ₛ G = 2 G + L G` with initial value `f`. -/
private noncomputable def growingFlow (f : EuclideanSpace ℝ ι → ℝ) (s : ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (2 * s) * ouSemigroup s f x

/-- The partition function `∫ exp (e^(2s) P_s f) dγ`. -/
private noncomputable def partitionFlow (f : EuclideanSpace ℝ ι → ℝ) (s : ℝ) : ℝ :=
  ∫ x, Real.exp (growingFlow f s x) ∂γ

section Bounded

variable {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ}

private theorem abs_growingFlow_le (hC : ∀ x, |f x| ≤ C) {s T : ℝ} (hs : s ≤ T)
    (x : EuclideanSpace ℝ ι) : |growingFlow f s x| ≤ Real.exp (2 * T) * C := by
  rw [growingFlow, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (abs_ouSemigroup_le hC s x) (abs_nonneg _)
    (Real.exp_pos _).le

private theorem norm_exp_growingFlow_le (hC : ∀ x, |f x| ≤ C) {s T : ℝ} (hs : s ≤ T)
    (x : EuclideanSpace ℝ ι) :
    ‖Real.exp (growingFlow f s x)‖ ≤ Real.exp (Real.exp (2 * T) * C) := by
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.2 (le_of_abs_le (abs_growingFlow_le hC hs x))

private theorem continuous_growingFlow (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (s : ℝ) :
    Continuous (growingFlow f s) :=
  continuous_const.mul (continuous_ouSemigroup hf hC s)

private theorem integrable_exp_growingFlow (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (s : ℝ) :
    Integrable (fun x ↦ Real.exp (growingFlow f s x)) γ :=
  .of_bound (continuous_growingFlow hf hC s).rexp.aestronglyMeasurable _
    (ae_of_all _ (norm_exp_growingFlow_le hC le_rfl))

private theorem partitionFlow_pos (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) (s : ℝ) :
    0 < partitionFlow f s :=
  integral_exp_pos (integrable_exp_growingFlow hf hC s)

private theorem continuous_partitionFlow (hf : Continuous f) (hC : ∀ x, |f x| ≤ C) :
    Continuous (partitionFlow f) := continuous_iff_continuousAt.2 fun s₀ ↦ by
  refine continuousAt_of_dominated (bound := fun _ ↦ Real.exp (Real.exp (2 * (s₀ + 1)) * C))
    (.of_forall fun s ↦ (integrable_exp_growingFlow hf hC s).aestronglyMeasurable) ?_
    (integrable_const _) (ae_of_all _ fun x ↦ ?_)
  · filter_upwards [Iio_mem_nhds (lt_add_one s₀)] with s hs using
      ae_of_all _ (norm_exp_growingFlow_le hC hs.le)
  · exact (Continuous.rexp ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (2 * s)).mul
      (continuous_ouSemigroup_apply hf (k := 0) (fun y ↦ by simpa using hC y) x))).continuousAt

/-- Differentiation of the partition function under the integral sign. -/
private theorem hasDerivAt_partitionFlow (hf : ContDiff ℝ 2 f) (hC : ∀ x, |f x| ≤ C)
    (hC₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C) (hC₃ : ∀ x, |ouGenerator f x| ≤ C) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (partitionFlow f) (∫ x, Real.exp (growingFlow f s x) *
      (2 * growingFlow f s x + growingFlow (ouGenerator f) s x) ∂γ) s := by
  have hG {r : ℝ} (hr : 0 < r) (x) : HasDerivAt (fun r ↦ growingFlow f r x)
      (2 * growingFlow f r x + growingFlow (ouGenerator f) r x) r := by
    have h := (((hasDerivAt_id r).const_mul 2).exp).mul
      (hasDerivAt_ouSemigroup hf (C := C) (m := 0) (fun x ↦ by simpa using hC₂ x) hr x)
    refine h.congr_deriv ?_
    simp only [growingFlow, id]
    ring
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo 0 (s + 1))
    (bound := fun _ ↦ Real.exp (Real.exp (2 * (s + 1)) * C) *
      (2 * (Real.exp (2 * (s + 1)) * C) + Real.exp (2 * (s + 1)) * C))
    (Ioo_mem_nhds hs (lt_add_one s))
    (.of_forall fun r ↦ (integrable_exp_growingFlow hf.continuous hC r).aestronglyMeasurable)
    (integrable_exp_growingFlow hf.continuous hC s) ?_ (ae_of_all _ fun x r hr ↦ ?_)
    (integrable_const _) (ae_of_all _ fun x r hr ↦ (hG hr.1 x).exp)).2
  · have h := continuous_growingFlow hf.continuous hC s
    exact (h.rexp.mul ((continuous_const.mul h).add
      (continuous_growingFlow hf.continuous_ouGenerator hC₃ s))).aestronglyMeasurable
  · rw [norm_mul]
    refine mul_le_mul (norm_exp_growingFlow_le hC hr.2.le x) ?_ (norm_nonneg _) (Real.exp_pos _).le
    refine (norm_add_le _ _).trans (add_le_add ?_ (abs_growingFlow_le hC₃ hr.2.le x))
    rw [norm_mul, Real.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (abs_growingFlow_le hC hr.2.le x) zero_le_two

/-- `G = e^(2s) P_s f` satisfies the assumptions of `integral_exp_mul_add_ouGenerator_le`, and
`L G = e^(2s) P_s (L f)`. This bounds the derivative of the partition function. -/
private theorem integral_exp_growingFlow_mul_le (hf : ContDiff ℝ 2 f) (hC : ∀ x, |f x| ≤ C)
    (hC₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C) (hC₂ : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C)
    (hC₃ : ∀ x, |ouGenerator f x| ≤ C) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, Real.exp (growingFlow f s x) *
        (2 * growingFlow f s x + growingFlow (ouGenerator f) s x) ∂γ ≤
      2 * partitionFlow f s * Real.log (partitionFlow f s) := by
  have hf0 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hg₁ (x) : ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖) ^ 0 := by simpa using hC₁ x
  have hg₂ (x) : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖) ^ 0 := by simpa using hC₂ x
  have hP := differentiable_ouSemigroup hf0 hg₁ s
  have hD : fderiv ℝ (growingFlow f s) = Real.exp (2 * s) • fderiv ℝ (ouSemigroup s f) :=
    funext fun x ↦ fderiv_const_mul (hP x) _
  have hD2 (x) :
      HasFDerivAt (fderiv ℝ (growingFlow f s)) (∫ y, fderiv ℝ (fderiv ℝ f) y ∂ouKernel s x) x := by
    have h := (hasFDerivAt_fderiv_ouSemigroup hf0 hf1 hg₂ s x).const_smul (Real.exp (2 * s))
    rwa [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul, ← hD] at h
  have hL (x) : growingFlow (ouGenerator f) s x = ouGenerator (growingFlow f s) x := by
    classical
    rw [growingFlow, ← ouGenerator_ouSemigroup hf0 hf1 hg₂ hs, ouGenerator_eq_sum,
      ouGenerator_eq_sum, hD, fderiv_const_smul_field, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
      ring
  have hi : Integrable (fun x ↦ Real.exp (growingFlow f s x) * growingFlow (ouGenerator f) s x) γ :=
    (integrable_exp_growingFlow hf.continuous hC s).mul_bdd
      (continuous_growingFlow hf.continuous_ouGenerator hC₃ s).aestronglyMeasurable
      (ae_of_all _ (abs_growingFlow_le hC₃ le_rfl))
  simp_rw [hL] at hi ⊢
  refine integral_exp_mul_add_ouGenerator_le (contDiff_one_iff_fderiv.2
    ⟨hP.const_mul _, continuous_iff_continuousAt.2 fun x ↦ (hD2 x).continuousAt⟩)
    (fun x ↦ (hD2 x).differentiableAt) (abs_growingFlow_le hC le_rfl)
    (D := Real.exp (2 * s) * (Real.exp (-s) * C)) (D' := C) (fun x ↦ ?_) (fun x ↦ ?_) hi
  · rw [hD, Pi.smul_apply, fderiv_ouSemigroup hf0 hg₁, norm_smul, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    simpa using norm_integral_le_of_norm_le_const (μ := ouKernel s x) (ae_of_all _ hC₁)
  · rw [(hD2 x).fderiv]
    simpa using norm_integral_le_of_norm_le_const (μ := ouKernel s x)
      (ae_of_all _ fun y ↦ (norm_fderiv_fderiv f y).trans_le (hC₂ y))

end Bounded

/-- The exponential form of the entropy decay for a compactly supported `C²` function, by
differentiation in time. This is `exp_mul_log_integral_exp_ouSemigroup_le` for such functions. -/
private theorem exp_mul_log_integral_exp_ouSemigroup_le_of_hasCompactSupport
    {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.exp (-2 * t) *
        Real.log (∫ x, Real.exp (Real.exp (2 * t) * ouSemigroup t f x) ∂γ) ≤
      Real.log (∫ x, Real.exp (f x) ∂γ) := by
  obtain ⟨C, hC⟩ := exists_bounds_of_hasCompactSupport hf hfc
  have hC₀ (x) := (hC x).1
  have hpos (s : ℝ) := partitionFlow_pos hf.continuous hC₀ s
  have hanti : AntitoneOn (fun s ↦ Real.exp (-2 * s) * Real.log (partitionFlow f s)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-2 * s)).mul
        ((continuous_partitionFlow hf.continuous hC₀).log fun s ↦ (hpos s).ne')).continuousOn ?_ ?_
    all_goals
      rw [interior_Ici]
      intro s hs
      have h := (((hasDerivAt_id s).const_mul (-2)).exp).mul
        ((hasDerivAt_partitionFlow hf hC₀ (fun x ↦ (hC x).2.2.1) (fun x ↦ (hC x).2.2.2)
          hs).log (hpos s).ne')
    · exact h.differentiableAt.differentiableWithinAt
    · refine (h.deriv.trans_le ?_ :)
      have h5 := (div_le_iff₀ (hpos s)).2 ((integral_exp_growingFlow_mul_le hf hC₀
        (fun x ↦ (hC x).2.1) (fun x ↦ (hC x).2.2.1) (fun x ↦ (hC x).2.2.2) (le_of_lt hs)).trans_eq
        (by ring : 2 * partitionFlow f s * Real.log (partitionFlow f s) =
          2 * Real.log (partitionFlow f s) * partitionFlow f s))
      have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-2 * s)).le
      simp only [id]
      linarith
  simpa [partitionFlow, growingFlow] using hanti self_mem_Ici ht ht

/-- For a bounded measurable function, integrating against the law at time `t` is integrating its
image under the semigroup against the initial law. -/
private theorem integral_bind_ouKernel {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (t : ℝ) (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ] :
    ∫ x, f x ∂μ.bind (ouKernel t) = ∫ x, ouSemigroup t f x ∂μ := by
  simp only [ouSemigroup_def]
  exact Measure.integral_bind (ouKernel t).measurable.aemeasurable
    (.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC))

private theorem measurable_exp_mul_ouSemigroup {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    (t : ℝ) : Measurable fun x ↦ Real.exp (2 * t) * ouSemigroup t f x := by
  simp only [ouSemigroup_def]
  exact hf.stronglyMeasurable.integral_kernel.measurable.const_mul _

/-- **Decay of relative entropy along the Ornstein–Uhlenbeck semigroup.** For every probability law
`μ` and `t ≥ 0`, the relative entropy with respect to the standard Gaussian law of the law at time
`t` is at most `e^(-2t)` times that of `μ`. -/
theorem klDiv_bind_ouKernel_le {t : ℝ} (ht : 0 ≤ t) (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] :
    klDiv (μ.bind (ouKernel t)) γ ≤ ENNReal.ofReal (Real.exp (-2 * t)) * klDiv μ γ := by
  rw [klDiv_eq_iSup_contDiff_hasCompactSupport_integral_sub_log_integral_exp (μ.bind (ouKernel t))]
  refine iSup₂_le fun f hf ↦ iSup_le fun hfc ↦ ?_
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hfm := hf.continuous.measurable
  have hG := measurable_exp_mul_ouSemigroup hfm t
  have he : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add]; simp
  calc ENNReal.ofReal (∫ x, f x ∂μ.bind (ouKernel t) - Real.log (∫ x, Real.exp (f x) ∂γ))
      ≤ ENNReal.ofReal (Real.exp (-2 * t) * (∫ x, Real.exp (2 * t) * ouSemigroup t f x ∂μ -
          Real.log (∫ x, Real.exp (Real.exp (2 * t) * ouSemigroup t f x) ∂γ))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_bind_ouKernel hfm hC, integral_const_mul, mul_sub, ← mul_assoc, he, one_mul]
        exact sub_le_sub_left
          (exp_mul_log_integral_exp_ouSemigroup_le_of_hasCompactSupport (contDiff_infty.1 hf 2)
            hfc ht) _
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        gcongr
        exact ofReal_integral_sub_log_integral_exp_le_klDiv
          (.of_bound hG.aestronglyMeasurable _ (ae_of_all _ (abs_growingFlow_le hC le_rfl)))
          (integrable_exp_of_ae_abs_le hG.aemeasurable
            (ae_of_all _ (abs_growingFlow_le hC le_rfl)))

/-- **The exponential form of the entropy decay, for functions.** For a bounded measurable function
`f` and `t ≥ 0`, with `γ` the standard Gaussian law,
`e^(-2t) log ∫ exp (e^(2t) P_t f) dγ ≤ log ∫ e^f dγ`. Equivalently the norm of `exp (P_t f)` in
`L^q(γ)`, for `q = e^(2t)`, is at most the norm of `e^f` in `L¹(γ)`. -/
theorem exp_mul_log_integral_exp_ouSemigroup_le {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-2 * t) *
        Real.log (∫ x, Real.exp (Real.exp (2 * t) * ouSemigroup t f x) ∂γ) ≤
      Real.log (∫ x, Real.exp (f x) ∂γ) := by
  have hGm := measurable_exp_mul_ouSemigroup hf t
  have hGC := abs_growingFlow_le hC (le_refl t)
  set G := fun x ↦ Real.exp (2 * t) * ouSemigroup t f x with hGdef
  have hexp : Integrable (fun x ↦ Real.exp (G x)) γ :=
    integrable_exp_of_ae_abs_le hGm.aemeasurable (ae_of_all _ hGC)
  have := isProbabilityMeasure_tilted hexp
  -- The tilt `ν` of `γ` by `G` is optimal in the variational formula: its relative entropy is
  -- `∫ G dν - log ∫ e^G dγ`.
  have hGi : Integrable G (Measure.tilted γ G) :=
    .of_bound hGm.aestronglyMeasurable _ (ae_of_all _ hGC)
  have htop := klDiv_tilted_left_ne_top hGi
  have hν := toReal_klDiv_tilted_right hGi hexp htop
  rw [klDiv_self, ENNReal.toReal_zero] at hν
  -- Test the decay of the relative entropy of `ν` with `f`.
  have h := (ofReal_integral_sub_log_integral_exp_le_klDiv
    (.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC))
    (integrable_exp_of_ae_abs_le hf.aemeasurable (ae_of_all _ hC))).trans
    (klDiv_bind_ouKernel_le ht (Measure.tilted γ G))
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg),
    integral_bind_ouKernel hf hC] at h
  have hG : Real.exp (-2 * t) * ∫ x, G x ∂Measure.tilted γ G =
      ∫ x, ouSemigroup t f x ∂Measure.tilted γ G := by
    rw [hGdef, integral_const_mul, ← mul_assoc, ← Real.exp_add]
    simp
  have hν' := congrArg (Real.exp (-2 * t) * ·) hν
  simp only [mul_zero, mul_add, mul_sub, hG] at hν'
  linarith

end TauCeti.Probability

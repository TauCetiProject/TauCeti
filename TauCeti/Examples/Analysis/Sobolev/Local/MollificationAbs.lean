/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder.Mollification
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Check: mollifications of the absolute value

On the real line, `u(x) = |x|` is in `W^{1,p}_loc` for every `p`, with weak derivative `sign x`
(`TauCeti.Examples.hasWeakFDerivOn_abs`, `TauCeti.Examples.memW1pLoc_abs`). For a normalized smooth
bump `φ` centred at `0` of radius `ε = φ.rOut`:

* `φ ⋆ u` is smooth (`TauCeti.Examples.contDiff_normed_convolution_abs`) and equal to `|x|` for
  `ε ≤ |x|` (`TauCeti.Examples.normed_convolution_abs_eq`);
* as `ε → 0`, the derivatives of `φ ⋆ u` converge to `sign x` in `Lᵖ(s)` for every bounded set `s`
  and `p < ∞` (`TauCeti.Examples.tendsto_eLpNorm_fderiv_normed_convolution_abs_sub`);
* they do not converge in `L^∞`: every continuous function is at distance at least `1` from
  `sign x` in `L^∞` of every neighbourhood of `0`
  (`TauCeti.Examples.one_le_eLpNorm_sub_signForm`), in particular these derivatives are
  (`TauCeti.Examples.one_le_eLpNorm_fderiv_normed_convolution_abs_sub`).

So the restriction `p < ∞` in
`TauCeti.HasWeakFDerivOn.tendsto_eLpNorm_fderiv_normed_convolution_sub` cannot be dropped.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped Convolution ENNReal Topology

namespace TauCeti.Examples

/-- The derivative of `|x|` off the origin, as a field of linear forms on the line. -/
noncomputable abbrev signForm (x : ℝ) : ℝ →L[ℝ] ℝ :=
  toSpanSingleton ℝ (SignType.sign x : ℝ)

/-- The weak derivative of `|x|` on the line is `sign x`. -/
theorem hasWeakFDerivOn_abs (Ω : Opens ℝ) :
    HasWeakFDerivOn volume Ω (fun x : ℝ ↦ |x|) signForm := by
  have hlip : LocallyLipschitzOn (Ω : Set ℝ) fun x : ℝ ↦ |x| :=
    (lipschitzWith_one_norm (E := ℝ)).locallyLipschitz.locallyLipschitzOn
  refine hlip.hasWeakFDerivOn ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx _
  exact (hasDerivAt_abs hx).hasFDerivAt

/-- The function `|x|` is in `W^{1,p}_loc` of every open subset of the line, for every `p`. -/
theorem memW1pLoc_abs (p : ℝ≥0∞) (Ω : Opens ℝ) :
    MemW1pLoc p Ω (fun x : ℝ ↦ |x|) volume := by
  refine (continuous_abs.continuousOn.memW1pLoc_iff).2 ⟨signForm, hasWeakFDerivOn_abs Ω, ?_⟩
  refine (memLpLoc_const (1 : ℝ)).of_le
    (hasWeakFDerivOn_abs Ω).locallyIntegrableOn_deriv.aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [norm_toSpanSingleton, norm_one]
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> simp [*]

variable (φ : ContDiffBump (0 : ℝ))

/-- The mollifications of `|x|` are smooth. -/
theorem contDiff_normed_convolution_abs :
    ContDiff ℝ (⊤ : ℕ∞) (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun x : ℝ ↦ |x|) :=
  φ.contDiff_normed_convolution continuous_abs.locallyIntegrable

/-- The mollification of `|x|` by a bump of radius `ε` is equal to `|x|` for `ε ≤ |x|`. -/
theorem normed_convolution_abs_eq {x : ℝ} (hx : φ.rOut ≤ |x|) :
    (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun x : ℝ ↦ |x|) x = |x| := by
  rcases le_abs'.1 hx with hx' | hx'
  · have h : EqOn (fun y : ℝ ↦ |y|) (fun y ↦ -y) (ball x φ.rOut) := fun y hy ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt] at hy
      exact abs_of_neg (by linarith)
    rw [φ.normed_convolution_eq_of_eqOn h, abs_of_neg (hx'.trans_lt (neg_lt_zero.2 φ.rOut_pos)),
      convolution_def]
    simp only [lsmul_apply, smul_eq_mul, mul_neg, integral_neg, φ.integral_normed_mul_sub]
  · have h : EqOn (fun y : ℝ ↦ |y|) (fun y ↦ y) (ball x φ.rOut) := fun y hy ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt] at hy
      exact abs_of_pos (by linarith)
    rw [φ.normed_convolution_eq_of_eqOn h, abs_of_pos (φ.rOut_pos.trans_le hx'), convolution_def]
    simp only [lsmul_apply, smul_eq_mul, φ.integral_normed_mul_sub]

/-- For `p < ∞`, the derivatives of the mollifications of `|x|` converge to `sign x` in `Lᵖ` of
every bounded set. -/
theorem tendsto_eLpNorm_fderiv_normed_convolution_abs_sub {ι : Type*} {l : Filter ι}
    {φ : ι → ContDiffBump (0 : ℝ)} (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) {p : ℝ≥0∞}
    (hp : p ≠ ∞) {s : Set ℝ} (hs : Bornology.IsBounded s) :
    Tendsto (fun i ↦ eLpNorm (fderiv ℝ ((φ i).normed volume ⋆[lsmul ℝ ℝ, volume]
      fun x : ℝ ↦ |x|) - signForm) p (volume.restrict s)) l (𝓝 0) :=
  (hasWeakFDerivOn_abs ⊤).tendsto_eLpNorm_fderiv_normed_convolution_sub
    ((memW1pLoc_abs p ⊤).memLpLoc_of_hasWeakFDerivOn (hasWeakFDerivOn_abs ⊤)) hp hφ
    hs.isCompact_closure (subset_univ _)

/-- A field of linear forms continuous at `0` is at distance at least `1` from `sign x` in `L^∞` of
every neighbourhood of `0`. -/
theorem one_le_eLpNorm_sub_signForm {g : ℝ → ℝ →L[ℝ] ℝ} (hg : ContinuousAt g 0) {s : Set ℝ}
    (hs : s ∈ 𝓝 0) : 1 ≤ eLpNorm (g - signForm) ∞ (volume.restrict s) := by
  by_contra! hlt
  -- The two one-sided limits of `g - sign` at `0` are `g 0 - 1` and `g 0 + 1`.
  obtain ⟨c, hc, hc1⟩ := exists_between hlt
  have hae : ∀ᵐ x ∂volume.restrict s, ‖(g - signForm) x‖ₑ ≤ c :=
    (ae_le_eLpNormEssSup (f := g - signForm)).mono fun x hx ↦
      hx.trans (eLpNormEssSup_le_eLpNorm_top.trans hc.le)
  have hdense : Dense {x | x ∈ interior s → ‖g x - signForm x‖ₑ ≤ c} :=
    Measure.dense_of_ae (μ := volume) ((ae_restrict_iff' measurableSet_interior).1
      (ae_mono (Measure.restrict_mono interior_subset le_rfl) hae))
  have key (T : ℝ →L[ℝ] ℝ) (O : Set ℝ) (hO : IsOpen O) (h0 : (0 : ℝ) ∈ closure O)
      (hT : ∀ x ∈ O, signForm x = T) : ‖g 0 - T‖ₑ ≤ c := by
    have hfr : ∃ᶠ x in 𝓝 (0 : ℝ), x ∈ O ∩ {x | x ∈ interior s → ‖g x - signForm x‖ₑ ≤ c} := by
      rw [← mem_closure_iff_frequently]
      exact closure_minimal (hdense.open_subset_closure_inter hO) isClosed_closure h0
    refine le_of_tendsto_of_frequently (hg.tendsto.sub_const T).eNorm
      ((hfr.and_eventually (interior_mem_nhds.2 hs)).mono fun x hx ↦ ?_)
    rw [← hT x hx.1.1]
    exact hx.1.2 hx.2
  have h1 : ‖g 0 - toSpanSingleton ℝ (1 : ℝ)‖ₑ ≤ c :=
    key _ (Ioi 0) isOpen_Ioi (by simp) fun x hx ↦ by simp [signForm, sign_pos (mem_Ioi.1 hx)]
  have h2 : ‖g 0 - toSpanSingleton ℝ (-1 : ℝ)‖ₑ ≤ c :=
    key _ (Iio 0) isOpen_Iio (by simp) fun x hx ↦ by simp [signForm, sign_neg (mem_Iio.1 hx)]
  have h3 : (2 : ℝ≥0∞) = ‖toSpanSingleton ℝ (1 : ℝ) - toSpanSingleton ℝ (-1 : ℝ)‖ₑ := by
    rw [← ofReal_norm, ← toSpanSingleton_sub, norm_toSpanSingleton]
    norm_num
  have h4 : (2 : ℝ≥0∞) ≤ c + c := by
    rw [h3, ← sub_sub_sub_cancel_left _ _ (g 0)]
    exact eNorm_sub_le.trans (add_le_add h2 h1)
  have h5 : c + c < 2 := one_add_one_eq_two (R := ℝ≥0∞) ▸ ENNReal.add_lt_add hc1 hc1
  exact h4.not_gt h5

/-- The derivatives of the mollifications of `|x|` do not converge to `sign x` in `L^∞` of any
neighbourhood of `0`: their distance to it is at least `1`. -/
theorem one_le_eLpNorm_fderiv_normed_convolution_abs_sub {s : Set ℝ} (hs : s ∈ 𝓝 0) :
    1 ≤ eLpNorm (fderiv ℝ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] fun x : ℝ ↦ |x|) - signForm) ∞
      (volume.restrict s) :=
  one_le_eLpNorm_sub_signForm
    ((contDiff_normed_convolution_abs φ).continuous_fderiv (by simp)).continuousAt hs

end TauCeti.Examples

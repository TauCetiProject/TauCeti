/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Complex.Pompeiu.Holder.Lp
import TauCeti.Analysis.Complex.Pompeiu.Infinity
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Analysis.Normed.Operator.Holder
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Liouville

/-!
# Regularity of Lipschitz solutions of nearly complex-linear first-order equations

Let `f` be a Lipschitz function on an open subset of `ℂ`, with values in a finite-dimensional
complex inner product space `F`, which solves `\bar∂f = G(z, Df)` almost everywhere. By Rademacher's
theorem `Df` exists almost everywhere, but it is only a bounded measurable function. This file
proves that if `G` is Lipschitz in `z`, and Lipschitz in `Df` with a small constant `ε`, then `f` is
continuously differentiable, with Hölder derivative of any given exponent `α < 1`
(`TauCeti.exists_forall_holderOnWith_fderiv_of_ae_conjWirtingerDeriv_eq`). The smallness of `ε`
depends only on `F` and `α`, and not on the Lipschitz constant of `f`. The equation of the graph of
a function whose tangent planes are complex for an almost complex structure close to the standard
one has this form.

**The linear estimate.** A compactly supported Lipschitz function `v` is the Cauchy transform of
`\bar∂v`: the difference is entire, by Weyl's lemma, and vanishes at infinity
(`LipschitzWith.cauchyTransform_conjWirtingerDeriv`). So the Calderón–Zygmund inequality bounds
`‖Dv‖_p` by `B ‖\bar∂v‖_p` for `1 < p < ∞`
(`TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_lipschitzWith`). If
`‖\bar∂v‖ ≤ ε ‖Dv‖ + M` on a set containing the support of `v`, and `ε B ≤ 1 / 2`, the first term is
absorbed, and `‖\bar∂v‖_p` is bounded by a multiple of `M`. This is where the a priori finiteness of
`‖Dv‖_p`, hence the Lipschitz assumption, is used. For `p > 2` the Cauchy transform maps `Lᵖ` to
functions of Hölder exponent `1 - 2 / p`, which bounds the Hölder seminorm of `v`
(`TauCeti.exists_forall_norm_sub_le_of_ae_norm_conjWirtingerDeriv_le`).

**Difference quotients.** The function `v = χ (f (· + h) - f) / ‖h‖`, with `χ` a cutoff, is
Lipschitz with compact support and satisfies `‖\bar∂v‖ ≤ ε ‖Dv‖ + M` with `M` independent of `h`. So
the difference quotients of `f` are Hölder continuous uniformly in `h`, and so is their limit `Df`
on the set of full measure where it exists. Its continuous extension is a weak derivative of `f`, so
`f` is `C¹`.

## Main results

* `LipschitzWith.cauchyTransform_conjWirtingerDeriv`: a compactly supported Lipschitz function is
  the Cauchy transform of its `\bar∂`.
* `TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_lipschitzWith`: the
  Calderón–Zygmund estimate `‖Dv‖_p ≤ C ‖\bar∂v‖_p` for compactly supported Lipschitz functions.
* `TauCeti.exists_forall_norm_sub_le_of_ae_norm_conjWirtingerDeriv_le`: a Hölder bound for compactly
  supported Lipschitz functions with `‖\bar∂v‖ ≤ ε ‖Dv‖ + M`.
* `TauCeti.exists_forall_holderOnWith_fderiv_of_ae_conjWirtingerDeriv_eq`: Lipschitz solutions of
  `\bar∂f = G(z, Df)` are `C^{1,α}`, when `G` has a small Lipschitz constant in `Df`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix B.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Sections 7.11 and 9.4, for difference quotients and the Calderón–Zygmund
  inequality.
-/

public section

open MeasureTheory Metric Set Filter Topology Complex TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F]

section NormedSpace

variable [NormedSpace ℂ F] [FiniteDimensional ℂ F] {v : ℂ → F} {K : ℝ≥0}

omit [FiniteDimensional ℂ F] in
private theorem support_conjWirtingerDeriv_subset (v : ℂ → F) :
    Function.support (fun z ↦ conjWirtingerDeriv v z 1) ⊆ tsupport v := fun z hz ↦ by
  by_contra h
  exact hz (by simp only [conjWirtingerDeriv_of_notMem_tsupport h, zero_apply])

omit [FiniteDimensional ℂ F] in
private theorem norm_conjWirtingerDeriv_apply_one_le (hv : LipschitzWith K v) (z : ℂ) :
    ‖conjWirtingerDeriv v z 1‖ ≤ K :=
  (norm_conjWirtingerDeriv_apply_le v z 1).trans <| by
    simpa using norm_fderiv_le_of_lipschitz ℝ hv

/-- The conjugate Wirtinger derivative of a compactly supported Lipschitz function is in every
`Lᵖ`. -/
private theorem memLp_conjWirtingerDeriv (hv : LipschitzWith K v) (hc : HasCompactSupport v)
    (p : ℝ≥0∞) : MemLp (fun z ↦ conjWirtingerDeriv v z 1) p volume := by
  have := FiniteDimensional.completeSpace ℂ F
  have := FiniteDimensional.proper ℂ F
  borelize F
  have hD (w : ℂ) : AEStronglyMeasurable (fun z ↦ fderiv ℝ v z w) volume :=
    (measurable_fderiv_apply_const ℝ v w).aestronglyMeasurable
  refine (hc.mono' (support_conjWirtingerDeriv_subset v)).memLp_of_bound ?_ K
    (ae_of_all _ fun z ↦ ?_)
  · simp only [conjWirtingerDeriv_apply]
    exact ((hD _).add ((hD _).const_smul I)).const_smul _
  · exact norm_conjWirtingerDeriv_apply_one_le hv z

private theorem memLp_fderiv (hv : LipschitzWith K v) (hc : HasCompactSupport v) (p : ℝ≥0∞) :
    MemLp (fderiv ℝ v) p volume := by
  have := FiniteDimensional.completeSpace ℂ F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have := FiniteDimensional.proper ℝ (ℂ →L[ℝ] F)
  borelize (ℂ →L[ℝ] F)
  exact (hc.fderiv ℝ).memLp_of_bound (measurable_fderiv ℝ v).aestronglyMeasurable K
    (ae_of_all _ fun z ↦ norm_fderiv_le_of_lipschitz ℝ hv)

/-- **A compactly supported Lipschitz function is the Cauchy transform of its `\bar∂`.** -/
theorem _root_.LipschitzWith.cauchyTransform_conjWirtingerDeriv (hv : LipschitzWith K v)
    (hc : HasCompactSupport v) : cauchyTransform (fun z ↦ conjWirtingerDeriv v z 1) = v := by
  have := FiniteDimensional.completeSpace ℂ F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  set g : ℂ → F := fun z ↦ conjWirtingerDeriv v z 1
  have hgc : HasCompactSupport g := hc.mono' (support_conjWirtingerDeriv_subset v)
  have hgi : Integrable g := memLp_one_iff_integrable.1 (memLp_conjWirtingerDeriv hv hc 1)
  -- `v - T (\bar∂v)` is entire and tends to `0` at infinity.
  have hw : HasWeakConjWirtingerDerivOn volume ⊤ v g := by
    have h := (hv.locallyLipschitz.locallyLipschitzOn (s := ((⊤ : Opens ℂ) : Set ℂ)))
      |>.hasWeakFDerivOn_fderiv (μ := volume) |>.hasWeakConjWirtingerDerivOn
    simpa only [g, conjWirtingerDeriv_apply, smul_eq_mul, mul_one] using h
  have hd := hw.sub (hasWeakConjWirtingerDerivOn_cauchyTransform hgi ⊤)
  rw [sub_self] at hd
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hTc : Continuous (cauchyTransform g) :=
    continuous_cauchyTransform_of_norm_le hgi.aestronglyMeasurable
      ((support_conjWirtingerDeriv_subset v).trans hr) (M := K)
      (ae_of_all _ (norm_conjWirtingerDeriv_apply_one_le hv))
  have hdiff : Differentiable ℂ (v - cauchyTransform g) := differentiableOn_univ.1
    (hd.differentiableOn (hv.continuous.sub hTc).continuousOn)
  have h0 : Tendsto (v - cauchyTransform g) (cocompact ℂ) (𝓝 0) := by
    rw [← sub_zero (0 : F)]
    refine Tendsto.sub hc.is_zero_at_infty ?_
    rw [← Metric.cobounded_eq_cocompact]
    exact hgc.tendsto_cauchyTransform_cobounded hgi
  exact (sub_eq_zero.1 (funext fun z ↦ hdiff.apply_eq_of_tendsto_cocompact z h0)).symm

end NormedSpace

variable [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

variable (F) in
/-- **The Calderón–Zygmund estimate for compactly supported Lipschitz functions.** For
`1 < p < ∞` there is a constant `C` with `‖Dv‖_p ≤ C ‖\bar∂v‖_p` for every compactly supported
Lipschitz function `v : ℂ → F`, whatever its Lipschitz constant. For smooth functions this is
`TauCeti.exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_hasCompactSupport`. -/
theorem exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_lipschitzWith {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ ∞) :
    ∃ C : ℝ≥0, ∀ {v : ℂ → F} {K : ℝ≥0}, LipschitzWith K v → HasCompactSupport v →
      eLpNorm (fderiv ℝ v) p volume ≤
        C * eLpNorm (fun z ↦ conjWirtingerDeriv v z 1) p volume := by
  have := FiniteDimensional.completeSpace ℂ F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  refine ⟨‖beurlingLp (F := F) p hp hp_top‖₊ + 1, fun {v K} hv hc ↦ ?_⟩
  have hgL := memLp_conjWirtingerDeriv hv hc p
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hT := hasWeakFDerivOn_cauchyTransform_of_memLp hp hp_top hgL
    ((support_conjWirtingerDeriv_subset v).trans hr) ⊤
  rw [hv.cauchyTransform_conjWirtingerDeriv hc] at hT
  have hv' := (hv.locallyLipschitz.locallyLipschitzOn (s := ((⊤ : Opens ℂ) : Set ℂ)))
    |>.hasWeakFDerivOn_fderiv (μ := volume)
  have he := hv'.ae_eq hT
  rw [Opens.coe_top, Measure.restrict_univ] at he
  rw [eLpNorm_congr_ae he]
  exact_mod_cast eLpNorm_wirtingerPartsCLM_beurlingLp_le hp hp_top hgL

/-- If `‖\bar∂v‖ ≤ ε ‖Dv‖ + M` on a set `s` containing the support of `v`, and `ε` is small compared
with the constant `B` of the Calderón–Zygmund estimate, then `‖\bar∂v‖_p ≤ 2 M |s| ^ (1 / p)`. -/
private theorem lpNorm_conjWirtingerDeriv_le {p : ℝ} (hp : 1 ≤ p) {B : ℝ≥0} {v : ℂ → F}
    {K : ℝ≥0} (hv : LipschitzWith K v) (hc : HasCompactSupport v)
    (hB : eLpNorm (fderiv ℝ v) (.ofReal p) volume ≤
      B * eLpNorm (fun z ↦ conjWirtingerDeriv v z 1) (.ofReal p) volume)
    {s : Set ℂ} (hs : MeasurableSet s) (hsf : volume s ≠ ∞) (hvs : tsupport v ⊆ s) {ε M : ℝ}
    (hε : 0 ≤ ε) (hεB : ε * B ≤ 1 / 2) (hM : 0 ≤ M)
    (h : ∀ᵐ z, z ∈ s → ‖conjWirtingerDeriv v z 1‖ ≤ ε * ‖fderiv ℝ v z‖ + M) :
    lpNorm (fun z ↦ conjWirtingerDeriv v z 1) (.ofReal p) volume ≤
      2 * (M * volume.real s ^ (1 / p)) := by
  set P := ENNReal.ofReal p
  have h1P : 1 ≤ P := by simpa [P] using hp
  have hgL := memLp_conjWirtingerDeriv hv hc P
  set g : ℂ → F := fun z ↦ conjWirtingerDeriv v z 1
  have hDL := memLp_fderiv hv hc P
  have hiL : MemLp (s.indicator fun _ ↦ M) P volume :=
    memLp_indicator_const P hs.nullMeasurableSet M (.inr hsf)
  -- The norm of the inhomogeneous term.
  have hind : lpNorm (s.indicator fun _ ↦ M) P volume = M * volume.real s ^ (1 / p) := by
    rw [← toReal_eLpNorm, eLpNorm_indicator_const hs.nullMeasurableSet
      (zero_lt_one.trans_le h1P).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_mul, toReal_eNorm,
      Real.norm_of_nonneg hM, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by linarith),
      measureReal_def]
  have hD : lpNorm (fderiv ℝ v) P volume ≤ B * lpNorm g P volume := by
    simpa [lpNorm] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hgL.eLpNorm_ne_top) hB
  have hεD : MemLp (ε • fun z ↦ ‖fderiv ℝ v z‖) P volume := hDL.norm.const_smul ε
  have h1 : lpNorm g P volume ≤
      lpNorm (ε • (fun z ↦ ‖fderiv ℝ v z‖) + s.indicator fun _ ↦ M) P volume := by
    refine ENNReal.toReal_mono (hεD.add hiL).eLpNorm_ne_top
      (eLpNorm_mono_ae_real hgL.aestronglyMeasurable ?_)
    filter_upwards [h] with z hz
    by_cases hzs : z ∈ s
    · simpa [hzs] using hz hzs
    · have hz0 : g z = 0 := Function.notMem_support.1 fun hz' ↦
        hzs (hvs (support_conjWirtingerDeriv_subset v hz'))
      simp only [hz0, norm_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        indicator_of_notMem hzs, add_zero]
      positivity
  have h2 := h1.trans (lpNorm_add_le hεD h1P)
  rw [hind, lpNorm_const_smul, lpNorm_norm hDL.aestronglyMeasurable, coe_nnNorm,
    Real.norm_of_nonneg hε] at h2
  have h3 : ε * lpNorm (fderiv ℝ v) P volume ≤ 1 / 2 * lpNorm g P volume :=
    calc ε * lpNorm (fderiv ℝ v) P volume ≤ ε * (B * lpNorm g P volume) := by gcongr
      _ = ε * B * lpNorm g P volume := by ring
      _ ≤ 1 / 2 * lpNorm g P volume := mul_le_mul_of_nonneg_right hεB lpNorm_nonneg
  linarith

variable (F) in
/-- **A Hölder bound that absorbs a small multiple of the derivative.** Let `2 < p < ∞`. There are
`ε > 0` and `C` such that every compactly supported Lipschitz function `v` whose support lies in a
set `s` of finite measure and which satisfies `‖\bar∂v‖ ≤ ε ‖Dv‖ + M` almost everywhere on `s` is
Hölder continuous of exponent `1 - 2 / p` with constant `C M |s| ^ (1 / p)`. The constants do not
depend on the Lipschitz constant of `v`. -/
theorem exists_forall_norm_sub_le_of_ae_norm_conjWirtingerDeriv_le {p : ℝ} (hp : 2 < p) :
    ∃ ε > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : ℂ → F} {K : ℝ≥0}, LipschitzWith K v → HasCompactSupport v →
      ∀ {s : Set ℂ}, MeasurableSet s → volume s ≠ ∞ → tsupport v ⊆ s → ∀ {M : ℝ}, 0 ≤ M →
        (∀ᵐ z, z ∈ s → ‖conjWirtingerDeriv v z 1‖ ≤ ε * ‖fderiv ℝ v z‖ + M) →
          ∀ z w, ‖v z - v w‖ ≤
            C * (M * volume.real s ^ (1 / p)) * ‖z - w‖ ^ (1 - 2 / p) := by
  have h1p : 1 < ENNReal.ofReal p := by simpa using one_lt_two.trans hp
  obtain ⟨B, hB⟩ :=
    exists_eLpNorm_fderiv_le_eLpNorm_conjWirtingerDeriv_of_lipschitzWith F h1p ENNReal.ofReal_ne_top
  obtain ⟨C, hC, hH⟩ := exists_nonneg_norm_cauchyTransform_sub_le hp
  refine ⟨1 / (2 * (B + 1)), by positivity, C * 2, by positivity,
    fun {v K} hv hc {s} hs hsf hvs {M} hM h z w ↦ ?_⟩
  have hbound := lpNorm_conjWirtingerDeriv_le (one_lt_two.trans hp).le hv hc (hB hv hc) hs hsf hvs
    (by positivity) (by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith) hM h
  have hvw := hH (memLp_conjWirtingerDeriv hv hc _) z w
  rw [hv.cauchyTransform_conjWirtingerDeriv hc] at hvw
  refine hvw.trans ?_
  rw [mul_assoc C 2]
  gcongr

/-! ### Difference quotients -/

omit [FiniteDimensional ℂ F] in
/-- The bound on `\bar∂` of a cut-off difference quotient, at a point where `f` is differentiable
together with its translate. -/
private theorem norm_conjWirtingerDeriv_smul_diffQuot_le {f : ℂ → F} {χ : ℂ → ℝ} {z h : ℂ}
    {ε N Q R : ℝ} (hε : 0 ≤ ε) (hN : 0 ≤ N) (hh : h ≠ 0) (hχ : DifferentiableAt ℝ χ z)
    (hχ0 : 0 ≤ χ z) (hχ1 : χ z ≤ 1) (hχD : ‖fderiv ℝ χ z‖ ≤ Q)
    (hz : DifferentiableAt ℝ f z) (hzh : DifferentiableAt ℝ f (z + h))
    (hR : ‖‖h‖⁻¹ • (f (z + h) - f z)‖ ≤ R)
    (hf : ‖conjWirtingerDeriv f (z + h) 1 - conjWirtingerDeriv f z 1‖ ≤
      ε * ‖fderiv ℝ f (z + h) - fderiv ℝ f z‖ + N * ‖h‖) :
    ‖conjWirtingerDeriv (fun y ↦ χ y • ‖h‖⁻¹ • (f (y + h) - f y)) z 1‖ ≤
      ε * ‖fderiv ℝ (fun y ↦ χ y • ‖h‖⁻¹ • (f (y + h) - f y)) z‖ + (N + (1 + ε) * (Q * R)) := by
  have : 0 < ‖h‖ := norm_pos_iff.2 hh
  set g : ℂ → F := fun y ↦ ‖h‖⁻¹ • (f (y + h) - f y)
  have hg : HasFDerivAt g (‖h‖⁻¹ • (fderiv ℝ f (z + h) - fderiv ℝ f z)) z :=
    (((hasFDerivAt_comp_add_right h).2 hzh.hasFDerivAt).sub hz.hasFDerivAt).const_smul _
  have hQR : ‖fderiv ℝ χ z‖ * ‖g z‖ ≤ Q * R :=
    mul_le_mul hχD hR (norm_nonneg _) ((norm_nonneg _).trans hχD)
  -- The equation for the difference quotient.
  have hgz : ‖conjWirtingerDeriv g z 1‖ ≤ ε * ‖fderiv ℝ g z‖ + N := by
    have he : conjWirtingerDeriv g z 1 =
        ‖h‖⁻¹ • (conjWirtingerDeriv f (z + h) 1 - conjWirtingerDeriv f z 1) := by
      simp only [conjWirtingerDeriv_apply, hg.fderiv, FunLike.coe_smul, Pi.smul_apply, sub_apply]
      module
    rw [he, hg.fderiv, norm_smul, norm_smul, norm_inv, norm_norm]
    calc ‖h‖⁻¹ * ‖conjWirtingerDeriv f (z + h) 1 - conjWirtingerDeriv f z 1‖
        ≤ ‖h‖⁻¹ * (ε * ‖fderiv ℝ f (z + h) - fderiv ℝ f z‖ + N * ‖h‖) := by gcongr
      _ = _ := by field_simp
  -- The cutoff changes both sides by at most `‖Dχ‖ ‖g‖`.
  have h1 := norm_conjWirtingerDeriv_smul_sub_smul_le hχ hg.differentiableAt 1
  have h2 : χ z * ‖fderiv ℝ g z‖ ≤ ‖fderiv ℝ (fun y ↦ χ y • g y) z‖ + Q * R := by
    have he : χ z • fderiv ℝ g z =
        fderiv ℝ (fun y ↦ χ y • g y) z - (fderiv ℝ χ z).smulRight (g z) := by
      rw [fderiv_fun_smul hχ hg.differentiableAt, add_sub_cancel_right]
    calc χ z * ‖fderiv ℝ g z‖ = ‖χ z • fderiv ℝ g z‖ := by
          rw [norm_smul, Real.norm_of_nonneg hχ0]
      _ ≤ _ := by
          rw [he]
          refine (norm_sub_le _ _).trans ?_
          rw [ContinuousLinearMap.norm_smulRight_apply]
          gcongr
  have h3 := norm_le_norm_add_norm_sub' (conjWirtingerDeriv (fun y ↦ χ y • g y) z 1)
    (χ z • conjWirtingerDeriv g z 1)
  rw [norm_smul, Real.norm_of_nonneg hχ0] at h3
  rw [norm_one, mul_one] at h1
  have h4 : χ z * ‖conjWirtingerDeriv g z 1‖ ≤ ε * (χ z * ‖fderiv ℝ g z‖) + N :=
    calc χ z * ‖conjWirtingerDeriv g z 1‖ ≤ χ z * (ε * ‖fderiv ℝ g z‖ + N) := by gcongr
      _ = ε * (χ z * ‖fderiv ℝ g z‖) + χ z * N := by ring
      _ ≤ _ := by gcongr; exact mul_le_of_le_one_left hN hχ1
  have h5 := mul_le_mul_of_nonneg_left h2 hε
  linarith

private theorem add_mem_ball_of_mem_ball {c h y : ℂ} {r : ℝ} (hh : ‖h‖ < r)
    (hy : y ∈ ball c (3 * r)) : y + h ∈ ball c (4 * r) := by
  rw [mem_ball_iff_norm] at hy ⊢
  rw [add_sub_right_comm]
  linarith [norm_add_le (y - c) h]

omit [FiniteDimensional ℂ F] in
/-- The difference quotients of an `L`-Lipschitz function are bounded by `L`, and the product of
one with a cutoff is Lipschitz. -/
private theorem norm_diffQuot_le_and_lipschitzWith_smul {f : ℂ → F} {c h : ℂ} {r : ℝ} {L Q : ℝ≥0}
    (hf : LipschitzOnWith L f (ball c (4 * r))) (hh : ‖h‖ < r) (hh0 : h ≠ 0)
    {χ : ContDiffBump c} (hχ : χ.rOut ≤ 3 * r) (hQ : LipschitzWith Q χ) :
    (∀ y ∈ ball c (3 * r), ‖‖h‖⁻¹ • (f (y + h) - f y)‖ ≤ L) ∧
      ∃ K, LipschitzWith K fun y ↦ χ y • ‖h‖⁻¹ • (f (y + h) - f y) := by
  have : 0 < r := (norm_nonneg h).trans_lt hh
  have hh' : 0 < ‖h‖ := norm_pos_iff.2 hh0
  have hsub : ball c (3 * r) ⊆ ball c (4 * r) := ball_subset_ball (by linarith)
  set g : ℂ → F := fun y ↦ ‖h‖⁻¹ • (f (y + h) - f y) with hg
  have hgn (y : ℂ) (hy : y ∈ ball c (3 * r)) : ‖g y‖ ≤ L := by
    rw [hg, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hh']
    simpa [mul_comm] using hf.norm_sub_le (add_mem_ball_of_mem_ball hh hy) (hsub hy)
  have hgL : LipschitzOnWith (‖h‖₊⁻¹ * (L + L)) g (ball c (3 * r)) := by
    refine .of_dist_le_mul fun y hy w hw ↦ ?_
    have h1 := hf.dist_le_mul _ (add_mem_ball_of_mem_ball hh hy) _ (add_mem_ball_of_mem_ball hh hw)
    have h2 := hf.dist_le_mul _ (hsub hy) _ (hsub hw)
    rw [dist_add_right] at h1
    rw [hg, dist_smul₀, norm_inv, norm_norm]
    push_cast
    rw [mul_assoc, add_mul]
    gcongr
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add h1 h2)
  exact ⟨hgn, _, holderWith_one.1 <| (holderWith_one.2 hQ).smul_of_eq_zero hgL.holderOnWith
    (Mc := 1) (Mf := L) (fun x ↦ by simpa [abs_of_nonneg χ.nonneg] using χ.le_one) hgn
    fun x hx ↦ χ.zero_of_le_dist (hχ.trans (by simpa using hx))⟩

variable (F) in
/-- **Difference quotients are uniformly Hölder.** If the differences `f (· + h) - f` satisfy
`‖\bar∂(f (· + h) - f)‖ ≤ ε ‖D(f (· + h) - f)‖ + N ‖h‖`, with `ε` small, then they are Hölder with
constant proportional to `‖h‖`. -/
private theorem exists_forall_norm_diffQuot_sub_le {p : ℝ} (hp : 2 < p) :
    ∃ ε > 0, ∀ {f : ℂ → F} {c : ℂ} {r : ℝ} {L : ℝ≥0} {N : ℝ}, 0 < r → 0 ≤ N →
      LipschitzOnWith L f (ball c (4 * r)) →
      (∀ h, ‖h‖ < r → ∀ᵐ z, z ∈ ball c (3 * r) →
        ‖conjWirtingerDeriv f (z + h) 1 - conjWirtingerDeriv f z 1‖ ≤
          ε * ‖fderiv ℝ f (z + h) - fderiv ℝ f z‖ + N * ‖h‖) →
      ∃ H : ℝ, 0 ≤ H ∧ ∀ h, ‖h‖ < r → ∀ z ∈ ball c r, ∀ w ∈ ball c r,
        ‖(f (z + h) - f z) - (f (w + h) - f w)‖ ≤ H * ‖h‖ * ‖z - w‖ ^ (1 - 2 / p) := by
  obtain ⟨ε, hε, C, hC, hmain⟩ := exists_forall_norm_sub_le_of_ae_norm_conjWirtingerDeriv_le F hp
  refine ⟨ε, hε, fun {f c r L N} hr hN hf hfe ↦ ?_⟩
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  let χ : ContDiffBump c := ⟨r, 2 * r, hr, by linarith⟩
  obtain ⟨Q, hQ⟩ := (χ.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    one_ne_zero
  have hts : tsupport χ = closedBall c (2 * r) := χ.tsupport_eq
  set M := N + (1 + ε) * (Q * L)
  refine ⟨C * (M * volume.real (closedBall c (2 * r)) ^ (1 / p)), by positivity,
    fun h hh z hz w hw ↦ ?_⟩
  rcases eq_or_ne h 0 with rfl | hh0
  · simp
  have hh' : 0 < ‖h‖ := norm_pos_iff.2 hh0
  have hsub : ball c (3 * r) ⊆ ball c (4 * r) := ball_subset_ball (by linarith)
  -- The cut-off difference quotient is Lipschitz with compact support.
  obtain ⟨hgn, K, hv⟩ := norm_diffQuot_le_and_lipschitzWith_smul hf hh hh0 (χ := χ)
    (by change 2 * r ≤ 3 * r; linarith) hQ
  set g : ℂ → F := fun y ↦ ‖h‖⁻¹ • (f (y + h) - f y)
  have hvs : tsupport (fun x ↦ χ x • g x) ⊆ closedBall c (2 * r) :=
    hts ▸ tsupport_smul_subset_left χ g
  have hvc : HasCompactSupport fun x ↦ χ x • g x := χ.hasCompactSupport.smul_right
  have hd : ∀ᵐ y, y ∈ ball c (4 * r) → DifferentiableAt ℝ f y :=
    hf.ae_differentiableWithinAt_of_mem.mono fun y hy hyb ↦
      (hy hyb).differentiableAt (isOpen_ball.mem_nhds hyb)
  have hdh : ∀ᵐ y, y + h ∈ ball c (4 * r) → DifferentiableAt ℝ f (y + h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hd
  have hfin := hmain hv hvc measurableSet_closedBall measure_closedBall_lt_top.ne hvs
    (M := M) (by positivity) (by
      filter_upwards [hd, hdh, hfe h hh] with y hy hyh hye hys
      have hy3 : y ∈ ball c (3 * r) := closedBall_subset_ball (by linarith) hys
      exact norm_conjWirtingerDeriv_smul_diffQuot_le hε.le hN hh0
        (χ.contDiffAt.differentiableAt one_ne_zero) χ.nonneg χ.le_one
        (norm_fderiv_le_of_lipschitz ℝ hQ) (hy (hsub hy3))
        (hyh (add_mem_ball_of_mem_ball hh hy3)) (hgn y hy3)
        (hye hy3)) z w
  rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz),
    χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul, one_smul, ← smul_sub,
    norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hh'] at hfin
  exact hfin.trans_eq (by ring)

omit [FiniteDimensional ℂ F] in
/-- Uniform Hölder bounds for the difference quotients pass to the derivative, at the points where
it exists. -/
private theorem holderOnWith_fderiv_of_norm_diffQuot_sub_le {f : ℂ → F} {U : Set ℂ} {r H : ℝ}
    {α : ℝ≥0} (hr : 0 < r) (hH : 0 ≤ H)
    (h : ∀ h : ℂ, ‖h‖ < r → ∀ z ∈ U, ∀ w ∈ U,
      ‖(f (z + h) - f z) - (f (w + h) - f w)‖ ≤ H * ‖h‖ * ‖z - w‖ ^ (α : ℝ)) :
    HolderOnWith H.toNNReal α (fderiv ℝ f) {z | z ∈ U ∧ DifferentiableAt ℝ f z} := by
  refine .of_dist_clm_apply_le fun z hz w hw v ↦ ?_
  rw [Real.coe_toNNReal H hH, dist_eq_norm, dist_eq_norm]
  have hlim {y : ℂ} (hy : DifferentiableAt ℝ f y) :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (y + t • v) - f y)) (𝓝[>] 0) (𝓝 (fderiv ℝ f y v)) :=
    (hy.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  refine le_of_tendsto ((hlim hz.2).sub (hlim hw.2)).norm ?_
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • v‖ < r :=
    nhdsWithin_le_nhds <| ((continuous_id.smul continuous_const).norm.tendsto _).eventually_lt_const
      (by simpa)
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht ht0
  rw [mem_Ioi] at ht0
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0]
  refine (h _ ht z hz.1 w hw.1).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg ht0.le]
  ring

/-- A Lipschitz function on an open set whose derivative is Hölder on the set where it exists is
continuously differentiable: the Hölder extension of the derivative is a continuous weak
derivative. -/
private theorem contDiffOn_one_and_holderOnWith_fderiv {f : ℂ → F} {U : Set ℂ} {L H α : ℝ≥0}
    (hU : IsOpen U) (hf : LipschitzOnWith L f U) (hα : 0 < α)
    (hH : HolderOnWith H α (fderiv ℝ f) {z | z ∈ U ∧ DifferentiableAt ℝ f z}) :
    ContDiffOn ℝ 1 f U ∧ ∃ H : ℝ≥0, HolderOnWith H α (fderiv ℝ f) U := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  obtain ⟨A, hAS, hA⟩ := hH.exists_eqOn_holderOnWith_closure hα
  have hd : ∀ᵐ z, z ∈ U → z ∈ {z | z ∈ U ∧ DifferentiableAt ℝ f z} :=
    hf.ae_differentiableWithinAt_of_mem.mono fun z hz hzU ↦
      ⟨hzU, (hz hzU).differentiableAt (hU.mem_nhds hzU)⟩
  have hcl : U ⊆ closure {z | z ∈ U ∧ DifferentiableAt ℝ f z} := hU.subset_closure_of_ae_le hd
  have hAc : ContinuousOn A U := (hA.mono hcl).continuousOn hα
  have hw : HasWeakFDerivOn volume ⟨U, hU⟩ f A :=
    LocallyLipschitzOn.hasWeakFDerivOn (fun _ _ ↦ ⟨L, _, self_mem_nhdsWithin, hf⟩)
      (hd.mono fun z hz hzU ↦ (hAS (hz hzU)).symm ▸ (hz hzU).2.hasFDerivAt)
  have hfA : EqOn (fderiv ℝ f) A U := fun z hz ↦
    hw.fderiv_eq_of_continuousOn hf.continuousOn hAc hz
  refine ⟨by simpa using hw.contDiffOn_succ (n := 0) hf.continuousOn (contDiffOn_zero.2 hAc), H,
    fun z hz w hw ↦ ?_⟩
  rw [hfA hz, hfA hw]
  exact hA _ (hcl hz) _ (hcl hw)

variable (F) in
/-- **A Lipschitz solution of a nearly complex-linear first-order equation is `C^{1,α}`.** Let `F`
be a finite-dimensional complex inner product space and `0 < α < 1`. There is `ε > 0` with the
following property. Let `f : ℂ → F` be Lipschitz on a neighbourhood `U` of `c`, with constant `L`,
and suppose that `f` solves the equation `\bar∂f = G(z, Df)` almost everywhere on `U`, where on
derivatives of norm at most `L` the function `G` satisfies
`‖G(z, A) - G(w, B)‖ ≤ ε ‖A - B‖ + M ‖z - w‖`. Then `f` is continuously differentiable near `c`,
with `α`-Hölder derivative. The threshold `ε` depends neither on `L` nor on `M`. -/
theorem exists_forall_holderOnWith_fderiv_of_ae_conjWirtingerDeriv_eq {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) :
    ∃ ε > 0, ∀ {f : ℂ → F} {c : ℂ} {U : Set ℂ} {L M : ℝ≥0} {G : ℂ → (ℂ →L[ℝ] F) → F}, U ∈ 𝓝 c →
      LipschitzOnWith L f U →
      (∀ z ∈ U, ∀ w ∈ U, ∀ A B, ‖A‖ ≤ L → ‖B‖ ≤ L →
        ‖G z A - G w B‖ ≤ ε * ‖A - B‖ + M * ‖z - w‖) →
      (∀ᵐ z, z ∈ U → conjWirtingerDeriv f z 1 = G z (fderiv ℝ f z)) →
      ∃ r > 0, ball c r ⊆ U ∧ ContDiffOn ℝ 1 f (ball c r) ∧
        ∃ H : ℝ≥0, HolderOnWith H α (fderiv ℝ f) (ball c r) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
  have hp : 2 < 2 / (1 - (α : ℝ)) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hpα : 1 - 2 / (2 / (1 - (α : ℝ))) = α := by
    rw [div_div_cancel₀ two_ne_zero]
    ring
  obtain ⟨ε, hε, hquot⟩ := exists_forall_norm_diffQuot_sub_le F hp
  rw [hpα] at hquot
  refine ⟨ε, hε, fun {f c U L M G} hU hf hG hfG ↦ ?_⟩
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hU
  set r := R / 4 with hr
  have hr0 : 0 < r := by positivity
  have hRr : ball c (4 * r) ⊆ U := by rwa [hr, mul_div_cancel₀ _ four_ne_zero]
  have hrU : ball c r ⊆ U := (ball_subset_ball (by linarith)).trans hRr
  have hf4 := hf.mono hRr
  have hL {z : ℂ} (hz : z ∈ ball c (4 * r)) : ‖fderiv ℝ f z‖ ≤ L :=
    norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz) hf4
  obtain ⟨H, hH, hquot⟩ := hquot hr0 M.coe_nonneg hf4 fun h hh ↦ by
    filter_upwards [hfG, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hfG]
      with z hz hzh hz3
    have hz4 : z ∈ ball c (4 * r) := ball_subset_ball (by linarith) hz3
    have hzh4 := add_mem_ball_of_mem_ball hh hz3
    rw [hz (hRr hz4), hzh (hRr hzh4)]
    simpa using hG _ (hRr hzh4) _ (hRr hz4) _ _ (hL hzh4) (hL hz4)
  exact ⟨r, hr0, hrU, contDiffOn_one_and_holderOnWith_fderiv isOpen_ball (hf.mono hrU) hα0
    (holderOnWith_fderiv_of_norm_diffQuot_sub_le hr0 hH hquot)⟩

end TauCeti

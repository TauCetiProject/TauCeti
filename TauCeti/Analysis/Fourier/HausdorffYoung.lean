/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Integral.RieszThorin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.SimpleFunc.Lp

/-!
# The Hausdorff–Young inequality

On a finite-dimensional real inner product space `E` with the normalization
`𝓕 f ξ = ∫ 𝐞(-⟪x, ξ⟫) f x` of the Fourier transform, the Fourier integral of an integrable complex
function `f` satisfies, for `1 ≤ p ≤ 2` and the conjugate exponent `p'` (`1 / p + 1 / p' = 1`),

`‖𝓕 f‖_{p'} ≤ ‖f‖_p`

(`MeasureTheory.Integrable.eLpNorm_fourier_le`). In particular `𝓕 f ∈ L^{p'}` whenever
`f ∈ L¹ ∩ Lᵖ` (`MeasureTheory.Integrable.memLp_fourier`). The constant is `1`, with no dependence
on the dimension, because the `2π` in the exponent makes both endpoint bounds exact.

The inequality interpolates its two endpoints, `‖𝓕 f‖_∞ ≤ ‖f‖₁`
(`TauCeti.eLpNorm_fourier_top_le`) and Plancherel's theorem `‖𝓕 f‖₂ = ‖f‖₂` on `L¹ ∩ L²`
(`TauCeti.Analysis.Fourier.LpSpace`), by the Riesz–Thorin theorem between `(1, ∞)` and `(2, 2)`
(`TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le`), with `1 / p = (1 - θ) + θ / 2` and
`1 / p' = θ / 2`. Riesz–Thorin needs an operator that is linear on all simple functions, and the
Fourier integral is only additive on integrable functions; so it is applied to `g ↦ 𝓕 (1_s g)` for
a set `s` of finite measure, which is linear on simple functions. Taking for `s` the support of an
integrable simple function gives the inequality on integrable simple functions. A general
integrable `f` is the limit in `L¹` of integrable simple functions `gₙ` with `‖gₙ‖_p → ‖f‖_p`
(`MeasureTheory.MemLp.exists_simpleFunc_tendsto_eLpNorm_sub_and_eLpNorm`); the `L¹` convergence
makes `𝓕 gₙ → 𝓕 f` uniformly
(`MeasureTheory.Integrable.tendstoUniformly_fourier`), and
Fatou's lemma for `L^{p'}` norms passes the inequality to the limit
(`MeasureTheory.MemLp.eLpNorm_le_of_forall_simpleFunc`).

The restriction `p ≤ 2` cannot be dropped: in every positive dimension and for every `p > 2`
there is no constant `C` with `‖𝓕 f‖_{p'} ≤ C ‖f‖_p`, not even for Schwartz functions
(`TauCeti.exists_mul_eLpNorm_lt_eLpNorm_fourier`). The counterexamples are the Gaussians of
complex variance `f_t(x) = exp (-(π + i t) ‖x‖²)`, `t ∈ ℝ`. The modulus of `f_t` is
`exp (-π ‖x‖²)`, so `‖f_t‖_p` does not depend on `t`. Its Fourier transform is a Gaussian of
height `π^(n/2) ‖π + i t‖^(-n/2)` and of real parameter `π³ / ‖π + i t‖²`, so it is lower and
wider as `|t|` grows (`SchwartzMap.eLpNorm_fourier_gaussian`), and
`‖𝓕 f_t‖_{p'} = c ‖π + i t‖^(n/p' - n/2)`, which tends to infinity exactly because `p' < 2`.
Together with the inequality this characterizes the exponents for which a Hausdorff–Young bound
`‖𝓕 f‖_{p'} ≤ C ‖f‖_p` holds: for `1 ≤ p`, exactly those with `p ≤ 2`
(`TauCeti.exists_forall_eLpNorm_fourier_le_mul_iff`).

A bound `‖𝓕 f‖_q ≤ C ‖f‖_p` at other exponents `(p, q)` is excluded by dilation: in positive
dimension it forces `1 / p + 1 / q = 1`
(`TauCeti.inv_add_inv_eq_one_of_forall_eLpNorm_fourier_le`).

## Main declarations

* `MeasureTheory.Integrable.eLpNorm_fourier_le`: **the Hausdorff–Young inequality**
  `‖𝓕 f‖_{p'} ≤ ‖f‖_p` for integrable `f` and `1 ≤ p ≤ 2`.
* `MeasureTheory.Integrable.memLp_fourier`: the Fourier integral of `f ∈ L¹ ∩ Lᵖ`,
  `1 ≤ p ≤ 2`, lies in `L^{p'}`.
* `TauCeti.exists_mul_eLpNorm_lt_eLpNorm_fourier`: the inequality fails for `p > 2`, by any
  finite constant, already for Gaussians.
* `TauCeti.exists_forall_eLpNorm_fourier_le_mul_iff`: for `1 ≤ p`, a bound
  `‖𝓕 f‖_{p'} ≤ C ‖f‖_p` with a finite constant holds if and only if `p ≤ 2`.
* `TauCeti.inv_add_inv_eq_one_of_forall_eLpNorm_fourier_le`: a bound `‖𝓕 f‖_q ≤ C ‖f‖_p` with a
  finite constant holds only at conjugate exponents.

## References

* F. Hausdorff, *Eine Ausdehnung des Parsevalschen Satzes über Fourierreihen*, Math. Z. 16
  (1923).
* W. H. Young, *On the determination of the summability of a function by means of its Fourier
  constants*, Proc. London Math. Soc. 12 (1913).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Proposition 2.2.16.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter V,
  Theorem 2.1.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti.HausdorffYoung

/-- The Fourier integral of simple functions cut off to a set `s` of finite measure, as a linear
map into almost-everywhere classes. It is the operator to which Riesz–Thorin is applied. -/
private noncomputable def fourierIndicator {s : Set E} (hs : MeasurableSet s)
    (hsfin : volume s ≠ ∞) : (SimpleFunc E ℂ) →ₗ[ℂ] (E →ₘ[volume] ℂ) where
  toFun g := AEEqFun.mk (𝓕 (s.indicator g))
    (g.integrable_indicator hs.nullMeasurableSet hsfin).continuous_fourier.aestronglyMeasurable
  map_add' g h := by
    rw [AEEqFun.mk_add_mk]
    congr 1
    rw [FunLike.coe_add, indicator_add',
      (g.integrable_indicator hs.nullMeasurableSet hsfin).fourier_add
        (h.integrable_indicator hs.nullMeasurableSet hsfin)]
  map_smul' c g := by
    rw [AEEqFun.smul_mk]
    congr 1
    rw [FunLike.coe_smul, ← Real.fourier_const_smul]
    congr 1
    ext x
    by_cases hx : x ∈ s <;> simp [hx]

/-- The norms of `fourierIndicator` are those of the Fourier integral of the cut-off function. -/
private theorem eLpNorm_fourierIndicator {s : Set E} (hs : MeasurableSet s)
    (hsfin : volume s ≠ ∞) (g : SimpleFunc E ℂ) (q : ℝ≥0∞) :
    eLpNorm (fourierIndicator hs hsfin g) q volume = eLpNorm (𝓕 (s.indicator g)) q volume :=
  eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)

/-- The Hausdorff–Young inequality for a simple function cut off to a set of finite measure. -/
private theorem eLpNorm_fourier_indicator_le {s : Set E} (hs : MeasurableSet s)
    (hsfin : volume s ≠ ∞) (g : SimpleFunc E ℂ) {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 (s.indicator g)) p.conjExponent volume ≤ eLpNorm (s.indicator g) p volume := by
  -- Interpolate between `(1, ∞)` and `(2, 2)`.
  have : p.HolderConjugate p.conjExponent := .conjExponent hp₁
  have key := eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_two_le (μ := volume.restrict s)
    (ν := volume) (T := fourierIndicator hs hsfin) (M₀ := 1) (M₁ := 1) (p := p)
    (q := p.conjExponent) (fun g' => ?_) (fun g' => ?_) (ENNReal.two_le_conjExponent hp₂) g
  · rwa [eLpNorm_fourierIndicator, NNReal.one_rpow, NNReal.one_rpow, mul_one, ENNReal.coe_one,
      one_mul, ← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet] at key
  · rw [eLpNorm_fourierIndicator, ENNReal.coe_one, one_mul,
      ← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
    exact eLpNorm_fourier_top_le _
  · rw [eLpNorm_fourierIndicator, ENNReal.coe_one, one_mul,
      ← eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
      (g'.integrable_indicator hs.nullMeasurableSet hsfin).eLpNorm_fourier_two_eq
        (g'.memLp_indicator hs.nullMeasurableSet hsfin)]

/-- The Hausdorff–Young inequality for an integrable simple function. -/
private theorem eLpNorm_fourier_simpleFunc_le (g : SimpleFunc E ℂ) (hg : Integrable g) {p : ℝ≥0∞}
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 ⇑g) p.conjExponent volume ≤ eLpNorm g p volume := by
  simpa only [indicator_support] using eLpNorm_fourier_indicator_le g.measurableSet_support
    (g.measure_support_lt_top_of_integrable hg).ne g hp₁ hp₂

end TauCeti.HausdorffYoung

namespace MeasureTheory.Integrable

open TauCeti.HausdorffYoung in
/-- **The Hausdorff–Young inequality.** For `1 ≤ p ≤ 2` the Fourier integral of an integrable
complex function satisfies `‖𝓕 f‖_{p'} ≤ ‖f‖_p`, where `p' = p.conjExponent` is the conjugate
exponent. -/
theorem eLpNorm_fourier_le {f : E → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp₁ : 1 ≤ p)
    (hp₂ : p ≤ 2) : eLpNorm (𝓕 f) p.conjExponent volume ≤ eLpNorm f p volume := by
  -- Approximate `f` by integrable simple functions; the `L¹` convergence makes the Fourier
  -- integrals converge uniformly.
  simpa using (memLp_one_iff_integrable.2 hf).eLpNorm_le_of_forall_simpleFunc
    ENNReal.one_ne_top (C := 1)
    (fun g hg => by
      simpa using eLpNorm_fourier_simpleFunc_le g (memLp_one_iff_integrable.1 hg) hp₁ hp₂)
    fun g hg hg₁ => ae_of_all _ fun ξ => (hf.tendstoUniformly_fourier
      (fun n => memLp_one_iff_integrable.1 (hg n)) hg₁).tendsto_at ξ

/-- For `1 ≤ p ≤ 2` the Fourier integral of a function in `L¹ ∩ Lᵖ` lies in `L^{p'}`, where
`p' = p.conjExponent` is the conjugate exponent. -/
theorem memLp_fourier {f : E → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hfp : MemLp f p)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) : MemLp (𝓕 f) p.conjExponent := by
  have : Fact (1 ≤ p) := ⟨hp₁⟩
  exact (memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero p.conjExponent p)).2
    ((hf.eLpNorm_fourier_le hp₁ hp₂).trans_lt hfp.eLpNorm_lt_top)

end MeasureTheory.Integrable

namespace TauCeti

open SchwartzMap Complex

/-- **The Hausdorff–Young inequality fails for `p > 2`.** On a nontrivial finite-dimensional real
inner product space, for `2 < p` and every finite constant `C`, some Schwartz function `f`, a
Gaussian of complex variance, has `C ‖f‖_p < ‖𝓕 f‖_{p'}`, where `p' = p.conjExponent`. -/
theorem exists_mul_eLpNorm_lt_eLpNorm_fourier [Nontrivial E] {p : ℝ≥0∞} (hp : 2 < p)
    {C : ℝ≥0∞} (hC : C ≠ ∞) :
    ∃ f : 𝓢(E, ℂ), C * eLpNorm f p volume < eLpNorm (𝓕 ⇑f) p.conjExponent volume := by
  -- The conjugate exponent `q = p'` satisfies `0 < q < 2`.
  have : Fact (1 ≤ p) := ⟨one_le_two.trans hp.le⟩
  set q := p.conjExponent
  have hq0 : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hqlt : q < 2 := ENNReal.HolderConjugate.lt_two hp
  have hqtop : q ≠ ∞ := ne_top_of_lt hqlt
  have hq2 : q.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hqtop ENNReal.ofNat_ne_top).2 hqlt
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn : 0 < n := by simpa [n] using Module.finrank_pos (R := ℝ) (M := E)
  have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  -- The Gaussians `f_t = exp (-(π + i t) ‖x‖²)`.
  have hb (t : ℝ) : 0 < ((Real.pi : ℂ) + t * I).re := by simpa using Real.pi_pos
  have hπ : 0 < (Real.pi : ℂ).re := by simpa using Real.pi_pos
  -- The `Lᵖ` norm of `f_t` does not depend on `t`, since its modulus does not.
  have hK (t : ℝ) : eLpNorm (gaussian (hb t) : 𝓢(E, ℂ)) p volume =
      eLpNorm (gaussian hπ : 𝓢(E, ℂ)) p volume :=
    eLpNorm_congr_norm_ae (gaussian (hb t)).continuous.aestronglyMeasurable
      (gaussian hπ).continuous.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        rw [norm_gaussian_apply, norm_gaussian_apply]
        simp)
  set K := eLpNorm (gaussian hπ : 𝓢(E, ℂ)) p volume
  have hKtop : K ≠ ∞ :=
    ((gaussian hπ : 𝓢(E, ℂ)).memLp p (zero_lt_two.trans hp).ne' volume).eLpNorm_lt_top.ne
  -- The `L^{p'}` norm of `𝓕 f_t` is `c ‖π + i t‖ ^ e` with `e = n / p' - n / 2 > 0`.
  set e := n / q.toReal - n / 2
  have he : 0 < e := by
    have : n / 2 < n / q.toReal := div_lt_div_of_pos_left hn hq hq2
    simp only [e]
    linarith
  set c := Real.pi ^ (n / 2) / (Real.pi * Real.pi * q.toReal) ^ (n / (2 * q.toReal))
  have hc : 0 < c := by positivity
  have hF (t : ℝ) : eLpNorm (𝓕 ⇑(gaussian (hb t) : 𝓢(E, ℂ))) q volume =
      ENNReal.ofReal (c * ‖(Real.pi : ℂ) + t * I‖ ^ e) := by
    rw [eLpNorm_fourier_gaussian (hb t) hq0 hqtop]
    simp [c, e, n]
  -- Since `‖π + i t‖ ≥ |t|`, these norms are unbounded.
  have hN : Tendsto (fun t : ℝ ↦ ‖(Real.pi : ℂ) + t * I‖) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ (le_abs_self t).trans
      (by simpa using abs_im_le_norm ((Real.pi : ℂ) + t * I))) tendsto_id
  obtain ⟨t, ht⟩ := (((tendsto_rpow_atTop he).comp hN).const_mul_atTop hc
    |>.eventually_gt_atTop (C * K).toReal).exists
  refine ⟨gaussian (hb t), ?_⟩
  rw [hK, hF]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.mul_ne_top hC hKtop)).2 ht

/-- **The exponents of the Hausdorff–Young inequality.** On a nontrivial finite-dimensional real
inner product space and for `1 ≤ p`, the Fourier integral satisfies a bound
`‖𝓕 f‖_{p'} ≤ C ‖f‖_p` with a finite constant `C` for every integrable `f` if and only if
`p ≤ 2`. For `p ≤ 2` this is the Hausdorff–Young inequality, with `C = 1`. -/
theorem exists_forall_eLpNorm_fourier_le_mul_iff [Nontrivial E] {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E → ℂ, Integrable f →
      eLpNorm (𝓕 f) p.conjExponent volume ≤ C * eLpNorm f p volume) ↔ p ≤ 2 := by
  refine ⟨fun ⟨C, hC, h⟩ ↦ ?_, fun hp2 ↦ ⟨1, ENNReal.one_ne_top, fun f hf ↦ by
    simpa using hf.eLpNorm_fourier_le hp hp2⟩⟩
  by_contra! hp2
  obtain ⟨f, hf⟩ := exists_mul_eLpNorm_lt_eLpNorm_fourier (E := E) hp2 hC
  exact (h f f.integrable).not_gt hf

/-- **Fourier estimates only hold at conjugate exponents.** On a nontrivial finite-dimensional real
inner product space, an estimate `‖𝓕 f‖_q ≤ C ‖f‖_p` with a finite constant `C` for all
`f ∈ L¹ ∩ Lᵖ` forces `p⁻¹ + q⁻¹ = 1`: dilating a function by `R` multiplies its `Lᵖ` norm by
`R ^ (n / p)` and the `L^q` norm of its Fourier transform by `R ^ (n - n / q)`, where `n` is the
dimension of the space. -/
theorem inv_add_inv_eq_one_of_forall_eLpNorm_fourier_le [Nontrivial E] {p q : ℝ≥0∞} (hp₀ : p ≠ 0)
    (hq₀ : q ≠ 0) {C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ f : E → ℂ, Integrable f → MemLp f p →
      eLpNorm (𝓕 f) q volume ≤ C * eLpNorm f p volume) : p⁻¹ + q⁻¹ = 1 := by
  lift C to ℝ≥0 using hC
  -- Test the estimate on the dilations `x ↦ g (R⁻¹ • x)` of the Gaussian `g`, its own transform.
  let g : 𝓢(E, ℂ) := .gaussian (b := Real.pi) (by simpa using Real.pi_pos)
  have hgF : 𝓕 (g : E → ℂ) = g := by
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_gaussian_pi]
  have hg₀ : eLpNorm g q volume ≠ 0 := by
    rw [SchwartzMap.eLpNorm_gaussian_pi hq₀]
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos
      (ENNReal.toReal_rpow_inv_toReal_pos hq₀) _)).ne'
  have hexp : (Module.finrank ℝ E : ℝ) - Module.finrank ℝ E / q.toReal -
      Module.finrank ℝ E / p.toReal = 0 := by
    refine Real.eq_zero_of_forall_rpow_le
      (K := C * (eLpNorm g p volume).toReal / (eLpNorm g q volume).toReal) fun R hR ↦ ?_
    have hR₀ : R⁻¹ ≠ 0 := inv_ne_zero hR.ne'
    have hgp : MemLp (fun x ↦ g (R⁻¹ • x)) p volume := by
      simpa only [ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_mk0] using
        (g.memLp p hp₀ volume).comp_continuousLinearEquiv (.smulLeft (Units.mk0 R⁻¹ hR₀))
    have hle := h _ (g.integrable.comp_smul hR₀) hgp
    rw [eLpNorm_fourier_comp_inv_smul _ hR, Measure.eLpNorm_comp_inv_smul volume _ hR.ne', hgF,
      abs_of_pos hR] at hle
    exact Real.rpow_sub_le_div_of_ofReal_rpow_mul_le hR hg₀
      (g.memLp p hp₀ volume).eLpNorm_ne_top hle
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hreal : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
    have h₀ : (Module.finrank ℝ E : ℝ) * (1 - p.toReal⁻¹ - q.toReal⁻¹) = 0 := by
      linear_combination hexp
    linarith [(mul_eq_zero.1 h₀).resolve_left hn]
  simpa using ENNReal.inv_add_inv_eq_inv_of_toReal_inv_add_inv_eq_inv (p := 1) hp₀ hq₀ one_ne_zero
    (by simpa using hreal)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.RieszProjection
public import TauCeti.Analysis.PDE.Wave.HalfWave
public import TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The half-wave propagators on the line

On the real line, `D = √(-Δ)` has the symbol `2π |ξ|`, and the half-wave propagator
`W₊(t) = exp(itD)` (`TauCeti.halfWavePropagator`) is the `L²` Fourier multiplier with symbol
`exp(2πi t |ξ|)`. This symbol is `exp(2πi t ξ)` at the positive frequencies, the symbol of the
translation `f ↦ f (· + t)`, and `exp(-2πi t ξ)` at the negative ones, the symbol of
`f ↦ f (· - t)`. So `W₊(t)` is not a translation, but it translates the positive and the negative
frequencies of `f` in opposite directions. With the Riesz projection `P₊`
(`TauCeti.rieszProjection`), which keeps the positive frequencies, and `P₋ = 1 - P₊`, this is
d'Alembert's formula for the half-wave equation `∂ₜu = iDu`
(`TauCeti.halfWavePropagator_real_apply`):

`W₊(t) f = (P₊ f)(· + t) + (P₋ f)(· - t)`.

Since `W₋(t) = W₊(-t)` (`TauCeti.halfWavePropagator_neg`), the backward propagator moves the two
halves the other way. On data with only positive, or only negative, frequencies the propagator is
a translation (`TauCeti.halfWavePropagator_real_apply_of_rieszProjection_eq`,
`TauCeti.halfWavePropagator_real_apply_of_rieszProjection_eq_zero`), so it preserves every `Lᵖ`
norm, including `p = ∞`: such data do not disperse at all
(`TauCeti.eLpNorm_halfWavePropagator_real_of_rieszProjection_eq`,
`TauCeti.eLpNorm_halfWavePropagator_real_of_rieszProjection_eq_zero`).

Consequently the dispersive estimate of the wave equation in dimension `n`,
`‖W₊(t) T f‖_∞ ≤ C (1 + |t|)^(-(n - 1)/2) ‖f‖₁` for a frequency localization `T`
(`TauCeti.exists_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le`), has the optimal exponent
`(n - 1)/2 = 0` on the line: for every nonzero `L²` Fourier multiplier `T`, in particular for the
Littlewood–Paley pieces, some integrable `f` has `T f ≠ 0` and `‖W₊(t) T f‖_p = ‖T f‖_p` for every
time `t` and every `p`
(`TauCeti.exists_integrable_fourierMultiplierCLM_ne_zero_and_eLpNorm_halfWavePropagator_eq`),
and no decay `C (1 + |t|)^(-ε) ‖f‖₁` with `ε > 0` holds
(`TauCeti.not_exists_eLpNorm_halfWavePropagator_fourierMultiplierCLM_real_le`). The
one-dimensional wave equation is governed by d'Alembert's formula instead, as for the propagators
`cos(tD)` and `D⁻¹ sin(tD)` in `TauCeti.Analysis.PDE.Wave.DAlembert.Propagator`.

## Main declarations

* `TauCeti.halfWavePropagator_real_apply`: d'Alembert's formula for `W₊(t)` on the line.
* `TauCeti.halfWavePropagator_real_apply_of_rieszProjection_eq` and
  `TauCeti.halfWavePropagator_real_apply_of_rieszProjection_eq_zero`: on data with one-sided
  frequencies, `W₊(t)` is a translation.
* `TauCeti.eLpNorm_halfWavePropagator_real_of_rieszProjection_eq` and
  `TauCeti.eLpNorm_halfWavePropagator_real_of_rieszProjection_eq_zero`: such data keep every `Lᵖ`
  norm.
* `TauCeti.exists_integrable_fourierMultiplierCLM_ne_zero_and_eLpNorm_halfWavePropagator_eq` and
  `TauCeti.not_exists_eLpNorm_halfWavePropagator_fourierMultiplierCLM_real_le`: no frequency
  localization makes `W₊(t)` decay on the line.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.2 (the half-wave propagators and their
  dispersive decay).
* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 5.1 (the Hilbert transform and the
  projection onto the positive frequencies).
-/

public section

open scoped ENNReal FourierTransform ContDiff SchwartzMap
open MeasureTheory Filter Set Complex Real

namespace TauCeti

section Formula

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **d'Alembert's formula for the half-wave propagator.** On the line, `W₊(t) = exp(itD)` moves the
positive frequencies of `f` by `t` to the left and its negative frequencies by `t` to the right:

`W₊(t) f = (P₊ f)(· + t) + (P₋ f)(· - t)`,

where `P₊` is the Riesz projection onto the positive frequencies and `P₋ f = f - P₊ f`. -/
theorem halfWavePropagator_real_apply (t : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    halfWavePropagator F t f = volume.translateLp 2 t (rieszProjection F f) +
      volume.translateLp 2 (-t) (f - rieszProjection F f) := by
  refine (FourierTransform.fourierEquiv ℂ (Lp F 2 (volume : Measure ℝ))).injective ?_
  simp only [FourierTransform.fourierEquiv_apply, FourierTransform.fourier_add]
  apply Lp.ext
  filter_upwards [coeFn_fourier_halfWavePropagator t f,
    Lp.coeFn_add (𝓕 (volume.translateLp 2 t (rieszProjection F f)))
      (𝓕 (volume.translateLp 2 (-t) (f - rieszProjection F f))),
    Lp.coeFn_fourier_translateLp t (rieszProjection F f),
    Lp.coeFn_fourier_translateLp (-t) (f - rieszProjection F f),
    FourierTransform.fourier_sub f (rieszProjection F f) ▸
      Lp.coeFn_sub (𝓕 f) (𝓕 (rieszProjection F f)),
    coeFn_fourier_rieszProjection f] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.sub_apply, h₆,
    RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, Real.fourierChar_apply,
    Real.fourierChar_apply]
  rcases lt_or_ge 0 ξ with hξ | hξ
  · rw [indicator_of_mem (mem_Ioi.2 hξ), one_smul, sub_self, smul_zero, add_zero,
      Real.norm_of_nonneg hξ.le]
    congr 4
    ring
  · rw [indicator_of_notMem (notMem_Ioi.2 hξ), zero_smul, smul_zero, zero_add, sub_zero,
      Real.norm_of_nonpos hξ]
    congr 4
    ring

variable {t : ℝ} {f : Lp F 2 (volume : Measure ℝ)}

/-- On data with only positive frequencies, `P₊ f = f`, the half-wave propagator `W₊(t)` is the
translation `f ↦ f (· + t)`. -/
theorem halfWavePropagator_real_apply_of_rieszProjection_eq (hf : rieszProjection F f = f) :
    halfWavePropagator F t f = volume.translateLp 2 t f := by
  rw [halfWavePropagator_real_apply, hf, sub_self, map_zero, add_zero]

/-- On data with only negative frequencies, `P₊ f = 0`, the half-wave propagator `W₊(t)` is the
translation `f ↦ f (· - t)`. -/
theorem halfWavePropagator_real_apply_of_rieszProjection_eq_zero (hf : rieszProjection F f = 0) :
    halfWavePropagator F t f = volume.translateLp 2 (-t) f := by
  rw [halfWavePropagator_real_apply, hf, sub_zero, map_zero, zero_add]

/-- **No dispersion on the line.** If `f` has only positive frequencies, `P₊ f = f`, then
`‖W₊(t) f‖_p = ‖f‖_p` for every time `t` and every `p`, including `p = ∞`. -/
theorem eLpNorm_halfWavePropagator_real_of_rieszProjection_eq (hf : rieszProjection F f = f)
    (t : ℝ) (p : ℝ≥0∞) :
    eLpNorm (halfWavePropagator F t f) p volume = eLpNorm f p volume := by
  rw [halfWavePropagator_real_apply_of_rieszProjection_eq hf, Measure.eLpNorm_translateLp]

/-- **No dispersion on the line.** If `f` has only negative frequencies, `P₊ f = 0`, then
`‖W₊(t) f‖_p = ‖f‖_p` for every time `t` and every `p`, including `p = ∞`. -/
theorem eLpNorm_halfWavePropagator_real_of_rieszProjection_eq_zero (hf : rieszProjection F f = 0)
    (t : ℝ) (p : ℝ≥0∞) :
    eLpNorm (halfWavePropagator F t f) p volume = eLpNorm f p volume := by
  rw [halfWavePropagator_real_apply_of_rieszProjection_eq_zero hf, Measure.eLpNorm_translateLp]

end Formula

/-! ### No dispersive decay on the line -/

section Decay

/-- If `m` is not almost everywhere zero, it is nonzero on a set of positive measure inside a
bounded interval on one side of the origin. -/
private theorem exists_volume_setOf_ne_zero_inter_pos {m : ℝ → ℂ} (hm : ¬ m =ᵐ[volume] 0) :
    ∃ a b : ℝ, a < b ∧ (b ≤ 0 ∨ 0 ≤ a) ∧ 0 < volume ({ξ | m ξ ≠ 0} ∩ Ioo a b) := by
  by_contra! h
  refine hm (ae_iff.2 (measure_mono_null (t := ((⋃ n : ℕ, {ξ | m ξ ≠ 0} ∩ Ioo (-(n + 1 : ℝ)) 0) ∪
    ⋃ n : ℕ, {ξ | m ξ ≠ 0} ∩ Ioo 0 (n + 1)) ∪ {0}) (fun ξ hξ ↦ ?_) ?_))
  · rcases lt_trichotomy ξ 0 with hξ0 | rfl | hξ0
    · obtain ⟨n, hn⟩ := exists_nat_gt (-ξ)
      exact Or.inl (Or.inl (mem_iUnion.2 ⟨n, hξ, by simp only [mem_Ioo]; constructor <;> linarith⟩))
    · exact Or.inr rfl
    · obtain ⟨n, hn⟩ := exists_nat_gt ξ
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨n, hξ, by simp only [mem_Ioo]; constructor <;> linarith⟩))
  · refine measure_union_null (measure_union_null (measure_iUnion_null fun n ↦ ?_)
      (measure_iUnion_null fun n ↦ ?_)) (measure_singleton 0)
    · exact nonpos_iff_eq_zero.1 (h _ _ (by linarith) (Or.inl le_rfl))
    · exact nonpos_iff_eq_zero.1 (h _ _ (by linarith) (Or.inr le_rfl))

/-- **No frequency localization makes `W₊(t)` disperse on the line.** For every nonzero `L²`
Fourier multiplier `T` on the line, there is an integrable `f ∈ L²(ℝ)` with `T f ≠ 0` such that

`‖W₊(t) T f‖_p = ‖T f‖_p` for every time `t` and every `p`, including `p = ∞`.

Indeed `T f` can be chosen with frequencies on one side of the origin, where `W₊(t)` is a
translation. -/
theorem exists_integrable_fourierMultiplierCLM_ne_zero_and_eLpNorm_halfWavePropagator_eq
    {m : Lp ℂ ∞ (volume : Measure ℝ)} (hm : m ≠ 0) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), Integrable f ∧ Lp.fourierMultiplierCLM ℂ m f ≠ 0 ∧
      ∀ (t : ℝ) (p : ℝ≥0∞),
        eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) p volume =
          eLpNorm (Lp.fourierMultiplierCLM ℂ m f) p volume := by
  obtain ⟨a, b, hab, hside, hpos⟩ :=
    exists_volume_setOf_ne_zero_inter_pos (m := ⇑m) (Lp.eq_zero_iff_ae_eq_zero.not.1 hm)
  -- A Schwartz function `φ` that is nonzero exactly on `(a, b)`.
  obtain ⟨β, hβs, hβ, -⟩ := (isOpen_Ioo (a := a) (b := b)).exists_contDiff_support_eq (n := ⊤)
  have hβc : HasCompactSupport β := by
    rw [HasCompactSupport, tsupport, hβs, closure_Ioo hab.ne]
    exact isCompact_Icc
  have hβℂ : ContDiff ℝ ∞ fun ξ ↦ (β ξ : ℂ) := ofRealCLM.contDiff.comp hβ
  obtain ⟨φ, hφ⟩ : ∃ φ : 𝓢(ℝ, ℂ), ∀ ξ, φ ξ ≠ 0 ↔ ξ ∈ Ioo a b :=
    ⟨HasCompactSupport.toSchwartzMap (f := fun ξ ↦ (β ξ : ℂ)) (hβc.comp_left ofReal_zero) hβℂ,
      fun ξ ↦ by
      rw [HasCompactSupport.toSchwartzMap_toFun, ne_eq, ofReal_eq_zero, ← ne_eq,
        ← Function.mem_support, hβs]⟩
  -- The datum `f = 𝓕⁻ φ`, whose Fourier transform `φ` lives on `(a, b)`.
  set f : Lp ℂ 2 (volume : Measure ℝ) := (𝓕⁻ φ).toLp 2
  set u := Lp.fourierMultiplierCLM ℂ m f
  have hf : 𝓕 f = φ.toLp 2 := by
    rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
  have hu : ⇑(𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ ↦ m ξ * φ ξ := by
    rw [Lp.fourier_fourierMultiplierCLM, hf]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) m (φ.toLp 2), φ.coeFn_toLp 2] with ξ h₁ h₂
    rw [h₁, Pi.smul_apply', h₂, smul_eq_mul]
  -- `T f ≠ 0`, since its Fourier transform `m φ` is nonzero on a set of positive measure.
  have hu0 : u ≠ 0 := by
    intro h
    have h0 : (fun ξ ↦ m ξ * φ ξ) =ᵐ[volume] 0 := by
      refine hu.symm.trans ?_
      rw [h, FourierTransform.fourier_zero]
      exact Lp.coeFn_zero _ _ _
    refine hpos.ne' (measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.1 h0))
    exact mul_ne_zero hξ.1 ((hφ ξ).2 hξ.2)
  refine ⟨f, ((𝓕⁻ φ).integrable).congr ((𝓕⁻ φ).coeFn_toLp 2).symm, hu0, ?_⟩
  -- `T f` has frequencies on one side of the origin only: `𝓕 (T f) = m φ` vanishes off `(a, b)`.
  have hvan : ∀ᵐ ξ ∂volume, ξ ∉ Ioo a b → (𝓕 u : Lp ℂ 2 (volume : Measure ℝ)) ξ = 0 := by
    filter_upwards [hu] with ξ h hξ
    rw [h, not_ne_iff.1 (mt (hφ ξ).1 hξ), mul_zero]
  rcases hside with hb | ha
  · refine fun t p ↦ eLpNorm_halfWavePropagator_real_of_rieszProjection_eq_zero
      (rieszProjection_eq_zero_iff.2 ?_) t p
    filter_upwards [hvan] with ξ h hξ
    exact h fun hξ' ↦ (hξ'.2.trans_le hb).not_gt hξ
  · refine fun t p ↦ eLpNorm_halfWavePropagator_real_of_rieszProjection_eq
      (rieszProjection_eq_self_iff.2 ?_) t p
    filter_upwards [hvan] with ξ h hξ
    exact h fun hξ' ↦ (ha.trans_lt hξ'.1).not_ge hξ

/-- **The dispersive estimate on the line has no decay.** In dimension `n` the frequency-localized
half-wave propagator satisfies `‖W₊(t) T f‖_∞ ≤ C (1 + |t|)^(-(n - 1)/2) ‖f‖₁`
(`TauCeti.exists_eLpNorm_halfWavePropagator_fourierMultiplierCLM_le`). On the line, `n = 1`, the
exponent `(n - 1)/2 = 0` cannot be improved: for every nonzero `L²` Fourier multiplier `T` and every
`ε > 0` there is no constant `C` with

`‖W₊(t) T f‖_∞ ≤ C (1 + |t|)^(-ε) ‖f‖₁`

for all times `t` and all integrable `f ∈ L²(ℝ)`. -/
theorem not_exists_eLpNorm_halfWavePropagator_fourierMultiplierCLM_real_le
    {m : Lp ℂ ∞ (volume : Measure ℝ)} (hm : m ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ C : ℝ, ∀ (t : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)), Integrable f →
      eLpNorm (halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m f)) ∞ volume ≤
        ENNReal.ofReal (C * (1 + |t|) ^ (-ε)) * eLpNorm f 1 volume := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf, hu0, hu⟩ :=
    exists_integrable_fourierMultiplierCLM_ne_zero_and_eLpNorm_halfWavePropagator_eq hm
  set u := Lp.fourierMultiplierCLM ℂ m f
  -- The left side is the constant `‖T f‖_∞ > 0`, the right side tends to `0`.
  have hL : 0 < eLpNorm u ∞ volume := by
    refine pos_iff_ne_zero.2 fun h ↦ hu0 (Lp.eq_zero_iff_ae_eq_zero.2 ?_)
    exact (eLpNorm_eq_zero_iff ENNReal.top_ne_zero).1 h
  have hlim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (C * (1 + |t|) ^ (-ε)) * eLpNorm f 1 volume)
      atTop (nhds 0) := by
    have h₁ : Tendsto (fun t : ℝ ↦ (1 + |t|) ^ (-ε)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hε).comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_abs_atTop_atTop.comp tendsto_id))
    have h₂ := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal (by simpa using h₁.const_mul C))
      (Or.inr (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top.ne)
    simpa using h₂
  obtain ⟨t, ht⟩ := ((tendsto_order.1 hlim).2 _ hL).exists
  exact (hC t f hf).not_gt (by rwa [hu t ∞])

end Decay

end TauCeti

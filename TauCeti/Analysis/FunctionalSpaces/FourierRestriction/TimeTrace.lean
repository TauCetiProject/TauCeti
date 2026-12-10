/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.Analysis.FunctionalSpaces.FourierRestriction.Basic
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Continuity in time of Fourier restriction spaces

Let `(Ξ, m)` be an s-finite measure space of frequencies, `h` a dispersion relation and `w` a
weight, and let `H = L²(Ξ, w² m)`. An element `F` of the Fourier restriction norm space
`X^{w,b}_h` (`TauCeti.FourierRestrictionSpace`) is the space-time Fourier transform of a function
of time with values in `H`: its value at time `t` is

`u(t)(ξ) = ∫ e^{2πitτ} F(τ, ξ) dτ`,

the inverse Fourier transform `𝓕⁻` in `τ` of the slice `F(·, ξ)`, evaluated at `t`. For
`Ξ = ℝ` or the frequencies of a circle and `w = ⟨ξ⟩^s`, `H` is the Sobolev space `H^s` on the
Fourier side, and `u(t)` is the transform in space of the solution at time `t`.

For `b > 1/2` this makes sense, and `u` is a continuous function of time with values in `H` that
tends to `0` at infinity, with `sup_t ‖u(t)‖_H ≤ C_b ‖F‖_{X^{w,b}_h}`, where
`C_b² = ∫ ⟨σ⟩^{-2b} dσ` and `⟨σ⟩ = (1 + σ²)^{1/2}`. This is what makes the elements of
`X^{w,b}_h` functions of time with values in `H`, so that they can solve an evolution equation
with an initial value at `t = 0`.

The bound comes from the Cauchy–Schwarz inequality in `τ`, for each frequency:

`(∫ ‖F(τ, ξ)‖ dτ)² ≤ (∫ ⟨τ - h(ξ)⟩^{-2b} dτ) (∫ ⟨τ - h(ξ)⟩^{2b} ‖F(τ, ξ)‖² dτ)`,

and the first factor is `C_b²` for every `ξ`, by translation invariance. Integrating against
`w² m` bounds the mixed norm `‖w F‖_{L²_ξ L¹_τ}` by `C_b ‖F‖_{X^{w,b}_h}`, for every real `b`
(the constant is infinite for `b ≤ 1/2`). So for `b > 1/2` almost every slice is integrable,
`|u(t)(ξ)| ≤ ∫ ‖F(τ, ξ)‖ dτ`, and continuity and the limit at infinity follow from dominated
convergence, using the continuity of the Fourier transform of an integrable function and the
Riemann–Lebesgue lemma for each slice. Moving the weight into the frequency measure
(`TauCeti.fourierRestrictionMeasure_eq_withDensity_one`) lets all of this be done for `w = 1`.

## Main definitions

* `TauCeti.FourierRestrictionSpace.timeTrace`: for `b > 1/2` and a time `t`, the bounded operator
  `F ↦ u(t)` from `X^{w,b}_h` to `L²(w² m)`.
* `TauCeti.FourierRestrictionSpace.timeTraceZeroAtInfty`: for `b > 1/2`, the bounded operator
  `F ↦ u` from `X^{w,b}_h` to the continuous functions `ℝ → L²(w² m)` vanishing at infinity.

## Main statements

* `TauCeti.lintegral_lintegral_enorm_sq_le_eLpNorm_fourierRestrictionMeasure`: the bound
  `‖w F‖²_{L²_ξ L¹_τ} ≤ C_b² ‖F‖²_{X^{w,b}_h}`, for every real `b`.
* `TauCeti.ae_integrable_of_memLp_fourierRestrictionMeasure`: for `b > 1/2` and
  `F ∈ X^{w,b}_h`, the slice `F(·, ξ)` is integrable for almost every `ξ` with respect to `w² m`.
* `TauCeti.FourierRestrictionSpace.coeFn_timeTrace`: `u(t)(ξ) = 𝓕⁻ (F(·, ξ)) t` for almost
  every `ξ`.
* `TauCeti.FourierRestrictionSpace.norm_timeTrace_apply_le`: `‖u(t)‖_H ≤ C_b ‖F‖_{X^{w,b}_h}`.
* `TauCeti.FourierRestrictionSpace.continuous_timeTrace`: `t ↦ u(t)` is continuous.
* `TauCeti.FourierRestrictionSpace.tendsto_timeTrace_cocompact`: `u(t) → 0` as `|t| → ∞`.
* `TauCeti.FourierRestrictionSpace.norm_timeTraceZeroAtInfty_le`:
  `sup_t ‖u(t)‖_H ≤ C_b ‖F‖_{X^{w,b}_h}`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Lemma 2.9 and Corollary 2.10.
* J. Ginibre, *Le problème de Cauchy pour des EDP semi-linéaires périodiques en variables
  d'espace (d'après Bourgain)*, Séminaire Bourbaki 796, Astérisque 237 (1996), Lemma 3.3.
* M. B. Erdogan, N. Tzirakis, *Dispersive Partial Differential Equations: Wellposedness and
  Applications*, London Mathematical Society Student Texts 86, Cambridge University Press, 2016,
  Lemma 3.9.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal FourierTransform ZeroAtInfty

namespace TauCeti

variable {Ξ : Type*} [MeasurableSpace Ξ] {E : Type*} [NormedAddCommGroup E] {m : Measure Ξ}
  [SFinite m] {h w : Ξ → ℝ} {b : ℝ}

/-! ### The mixed norm `L²_ξ L¹_τ` -/

omit [SFinite m] in
/-- The Cauchy–Schwarz inequality for one slice:
`(∫ ‖g‖)² ≤ (∫ ⟨σ⟩^{-2b} dσ) (∫ ⟨τ - c⟩^{2b} ‖g(τ)‖² dτ)`. -/
private theorem lintegral_enorm_sq_le {g : ℝ → E} (hg : AEStronglyMeasurable g) (c b : ℝ) :
  (∫⁻ τ, ‖g τ‖ₑ) ^ 2 ≤ (∫⁻ σ, ENNReal.ofReal ((1 + σ ^ 2) ^ (-b))) *
      ∫⁻ τ, ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ b) * ‖g τ‖ₑ ^ 2 := by
  -- Hölder's inequality with exponents `1/2, 1/2` for `⟨τ - c⟩^{-2b}` and `⟨τ - c⟩^{2b} ‖g‖²`,
  -- whose geometric mean is `‖g‖`.
  have key := ENNReal.lintegral_mul_norm_pow_le (μ := volume)
    (f := fun τ => ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ (-b)))
    (g := fun τ => ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ b) * ‖g τ‖ₑ ^ 2) (by fun_prop)
    ((by fun_prop : AEMeasurable (fun τ : ℝ => ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ b))).mul
      (hg.eNorm.pow_const 2)) (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hpt (τ : ℝ) : ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ (-b)) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ b) * ‖g τ‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ‖g τ‖ₑ := by
    have h1 : ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ (-b)) *
        ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ b) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, h1, one_mul,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp_rw [hpt] at key
  rw [lintegral_sub_right_eq_self (fun σ => ENNReal.ofReal ((1 + σ ^ 2) ^ (-b))) c] at key
  calc (∫⁻ τ, ‖g τ‖ₑ) ^ 2
      ≤ ((∫⁻ σ, ENNReal.ofReal ((1 + σ ^ 2) ^ (-b))) ^ (1 / 2 : ℝ) *
          (∫⁻ τ, ENNReal.ofReal ((1 + (τ - c) ^ 2) ^ b) * ‖g τ‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num

/-- **The mixed norm `L²_ξ L¹_τ`.** For every real `b`,
`∫ (∫ ‖F(τ, ξ)‖ dτ)² w(ξ)² dm(ξ) ≤ (∫ ⟨σ⟩^{-2b} dσ) ‖F‖²_{X^{w,b}_h}`. The constant is finite
exactly when `b > 1/2`. -/
theorem lintegral_lintegral_enorm_sq_le_eLpNorm_fourierRestrictionMeasure (hh : Measurable h)
    (hw : Measurable w) (b : ℝ) {F : ℝ × Ξ → E}
    (hF : AEStronglyMeasurable F (fourierRestrictionMeasure m h w b)) :
    ∫⁻ ξ, (∫⁻ τ, ‖F (τ, ξ)‖ₑ) ^ 2 ∂(m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)) ≤
      (∫⁻ σ, ENNReal.ofReal ((1 + σ ^ 2) ^ (-b))) *
        eLpNorm F 2 (fourierRestrictionMeasure m h w b) ^ 2 := by
  have hF' := hF.mono_ac
    (volume_prod_withDensity_absolutelyContinuous_fourierRestrictionMeasure hh hw b)
  rw [fourierRestrictionMeasure_eq_withDensity_one hh hw] at hF ⊢
  set ν := m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)
  have hmeas : AEMeasurable (fun p => ENNReal.ofReal (fourierRestrictionWeight h 1 b p) *
      ‖F p‖ₑ ^ 2) (volume.prod ν) :=
    (measurable_fourierRestrictionWeight hh measurable_one b).ennreal_ofReal.aemeasurable.mul
      (hF'.eNorm.pow_const 2)
  rw [eLpNorm_fourierRestrictionMeasure_sq hh measurable_one b hF, lintegral_prod_symm _ hmeas,
    ← lintegral_const_mul'' _ hmeas.lintegral_prod_left']
  refine lintegral_mono_ae ?_
  filter_upwards [hF'.prod_swap.prodMk_left] with ξ hξ
  simpa using lintegral_enorm_sq_le hξ (h ξ) b

/-- For `b > 1/2` the constant `∫ ⟨σ⟩^{-2b} dσ` is a finite real number. -/
private theorem lintegral_one_add_sq_rpow_neg_eq (hb : 1 / 2 < b) :
    ∫⁻ σ, ENNReal.ofReal ((1 + σ ^ 2) ^ (-b)) = ENNReal.ofReal (∫ σ, (1 + σ ^ 2) ^ (-b)) :=
  (ofReal_integral_eq_lintegral_ofReal (integrable_one_add_sq_rpow hb)
    (.of_forall fun _ => by positivity)).symm

/-- For `b > 1/2` and `F ∈ X^{w,b}_h`, the slice `τ ↦ F(τ, ξ)` is integrable for almost every
frequency `ξ` with respect to `w² m`. -/
theorem ae_integrable_of_memLp_fourierRestrictionMeasure (hh : Measurable h) (hw : Measurable w)
    (hb : 1 / 2 < b) {F : ℝ × Ξ → E} (hF : MemLp F 2 (fourierRestrictionMeasure m h w b)) :
    ∀ᵐ ξ ∂(m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)), Integrable fun τ => F (τ, ξ) := by
  have hF' := hF.aestronglyMeasurable.mono_ac
    (volume_prod_withDensity_absolutelyContinuous_fourierRestrictionMeasure hh hw b)
  have hfin := (lintegral_lintegral_enorm_sq_le_eLpNorm_fourierRestrictionMeasure hh hw b
    hF.aestronglyMeasurable).trans_lt (ENNReal.mul_lt_top
      (by simp [lintegral_one_add_sq_rpow_neg_eq hb]) (ENNReal.pow_lt_top hF.eLpNorm_lt_top))
  filter_upwards [ae_lt_top' (hF'.eNorm.lintegral_prod_left'.pow_const 2) hfin.ne,
    hF'.prod_swap.prodMk_left] with ξ hξ hm
  exact ⟨hm, hasFiniteIntegral_iff_eNorm.2 (by simpa [ENNReal.pow_lt_top_iff] using hξ)⟩

omit [NormedAddCommGroup E] in
/-- Functions that agree almost everywhere for the Fourier restriction measure have slices that
agree almost everywhere, for almost every frequency with respect to `w² m`. -/
private theorem ae_ae_eq_of_ae_eq (hh : Measurable h) (hw : Measurable w) (b : ℝ)
    {F G : ℝ × Ξ → E} (hFG : F =ᵐ[fourierRestrictionMeasure m h w b] G) :
    ∀ᵐ ξ ∂(m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)),
      (fun τ => F (τ, ξ)) =ᵐ[volume] fun τ => G (τ, ξ) :=
  Measure.ae_ae_of_ae_prod <| Measure.measurePreserving_swap.quasiMeasurePreserving.ae <|
    (volume_prod_withDensity_absolutelyContinuous_fourierRestrictionMeasure hh hw b).ae_le hFG

/-! ### The function of time -/

section Fourier

variable [NormedSpace ℂ E]

omit [SFinite m] in
/-- `‖𝓕⁻ g t‖ ≤ ∫ ‖g‖`, as a lower integral, which needs no measurability of `g`. -/
private theorem enorm_fourierInv_le (g : ℝ → E) (t : ℝ) : ‖𝓕⁻ g t‖ₑ ≤ ∫⁻ τ, ‖g τ‖ₑ := by
  rw [Real.fourierInv_eq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun τ => ?_)
  simp only [Circle.eNorm_smul]

/-- For every real `b`, the inverse transforms in `τ` of the slices of `F`, at a time `t`, have
`L²(w² m)` norm at most `(∫ ⟨σ⟩^{-2b} dσ)^{1/2} ‖F‖_{X^{w,b}_h}`. -/
theorem eLpNorm_fourierInv_le_eLpNorm_fourierRestrictionMeasure (hh : Measurable h)
    (hw : Measurable w) (b : ℝ) {F : ℝ × Ξ → E}
    (hF : AEStronglyMeasurable F (fourierRestrictionMeasure m h w b)) (t : ℝ) :
    eLpNorm (fun ξ => 𝓕⁻ (fun τ => F (τ, ξ)) t) 2
        (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)) ≤
      (∫⁻ σ, ENNReal.ofReal ((1 + σ ^ 2) ^ (-b))) ^ (1 / 2 : ℝ) *
        eLpNorm F 2 (fourierRestrictionMeasure m h w b) := by
  have hF' := hF.mono_ac
    (volume_prod_withDensity_absolutelyContinuous_fourierRestrictionMeasure hh hw b)
  have hu := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero
    (hF'.fourierInv_prod_left_apply t)
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at hu
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, hu, mul_pow, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num
  refine (lintegral_mono fun ξ => ?_).trans
    (lintegral_lintegral_enorm_sq_le_eLpNorm_fourierRestrictionMeasure hh hw b hF)
  gcongr
  exact enorm_fourierInv_le _ t

/-- For `b > 1/2` and `F ∈ X^{w,b}_h`, the inverse transforms in `τ` of the slices of `F`, at a
time `t`, form a function in `L²(w² m)`. -/
theorem memLp_fourierInv_of_memLp_fourierRestrictionMeasure (hh : Measurable h)
    (hw : Measurable w) (hb : 1 / 2 < b) {F : ℝ × Ξ → E}
    (hF : MemLp F 2 (fourierRestrictionMeasure m h w b)) (t : ℝ) :
    MemLp (fun ξ => 𝓕⁻ (fun τ => F (τ, ξ)) t) 2
      (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)) :=
  memLp_iff.2 <| (eLpNorm_fourierInv_le_eLpNorm_fourierRestrictionMeasure hh hw b
    hF.aestronglyMeasurable t).trans_lt (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
      (by norm_num) (by simp [lintegral_one_add_sq_rpow_neg_eq hb])) hF.eLpNorm_lt_top)

end Fourier

namespace FourierRestrictionSpace

variable [NormedSpace ℂ E]

/-- The inverse transforms of the slices of `F + G` are the sums of those of `F` and `G`, almost
everywhere: almost every slice of `F` and of `G` is integrable. -/
private theorem fourierInv_add_ae_eq (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b)
    (F G : FourierRestrictionSpace E m h w b) (t : ℝ) :
    (fun ξ => 𝓕⁻ (fun τ => (F + G) (τ, ξ)) t) =ᵐ[m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)]
      (fun ξ => 𝓕⁻ (fun τ => F (τ, ξ)) t) + fun ξ => 𝓕⁻ (fun τ => G (τ, ξ)) t := by
  filter_upwards [ae_ae_eq_of_ae_eq hh hw b (Lp.coeFn_add F G),
    ae_integrable_of_memLp_fourierRestrictionMeasure hh hw hb (Lp.memLp F),
    ae_integrable_of_memLp_fourierRestrictionMeasure hh hw hb (Lp.memLp G)] with ξ hξ hF hG
  rw [Real.fourierInv_congr_ae hξ t, Pi.add_apply, ← Pi.add_apply (𝓕⁻ _),
    ← hF.fourierInv_add hG]
  rfl

/-- The inverse transforms of the slices of `c • F` are `c` times those of `F`, almost
everywhere. -/
private theorem fourierInv_smul_ae_eq (hh : Measurable h) (hw : Measurable w) (c : ℂ)
    (F : FourierRestrictionSpace E m h w b) (t : ℝ) :
    (fun ξ => 𝓕⁻ (fun τ => (c • F) (τ, ξ)) t) =ᵐ[m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)]
      c • fun ξ => 𝓕⁻ (fun τ => F (τ, ξ)) t := by
  filter_upwards [ae_ae_eq_of_ae_eq hh hw b (Lp.coeFn_smul c F)] with ξ hξ
  rw [Real.fourierInv_congr_ae hξ t, Pi.smul_apply, ← Pi.smul_apply c (𝓕⁻ _),
    ← Real.fourierInv_const_smul]
  rfl

/-- The bound `‖u(t)‖_{L²(w² m)} ≤ C_b ‖F‖_{X^{w,b}_h}` with `C_b = (∫ ⟨σ⟩^{-2b} dσ)^{1/2}`. -/
private theorem norm_toLp_fourierInv_le (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b)
    (F : FourierRestrictionSpace E m h w b) (t : ℝ) :
    ‖(memLp_fourierInv_of_memLp_fourierRestrictionMeasure hh hw hb (Lp.memLp F) t).toLp _‖ ≤
      √(∫ σ, (1 + σ ^ 2) ^ (-b)) * ‖F‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top F))
    ((eLpNorm_fourierInv_le_eLpNorm_fourierRestrictionMeasure hh hw b (Lp.aestronglyMeasurable F)
      t).trans_eq ?_)
  rw [lintegral_one_add_sq_rpow_neg_eq hb, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ => by positivity) (by norm_num), Real.sqrt_eq_rpow]

/-- **The value at time `t`** of an element of `X^{w,b}_h`, for `b > 1/2`: the bounded operator
`F ↦ u(t)` to `L²(w² m)`, where `u(t)(ξ) = ∫ e^{2πitτ} F(τ, ξ) dτ` is the inverse Fourier transform
in `τ` of the slice `F(·, ξ)` at `t` (`coeFn_timeTrace`). Its norm is at most
`(∫ ⟨σ⟩^{-2b} dσ)^{1/2}`. -/
def timeTrace (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b) (t : ℝ) :
    FourierRestrictionSpace E m h w b →L[ℂ]
      Lp E 2 (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)) :=
  LinearMap.mkContinuous
    { toFun F := (memLp_fourierInv_of_memLp_fourierRestrictionMeasure hh hw hb (Lp.memLp F)
        t).toLp _
      map_add' F G := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact fourierInv_add_ae_eq hh hw hb F G t
      map_smul' c F := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact fourierInv_smul_ae_eq hh hw c F t }
    √(∫ σ, (1 + σ ^ 2) ^ (-b)) (norm_toLp_fourierInv_le hh hw hb · t)

/-- The value at time `t` of `F ∈ X^{w,b}_h` is `ξ ↦ 𝓕⁻ (F(·, ξ)) t = ∫ e^{2πitτ} F(τ, ξ) dτ`,
almost everywhere for `w² m`. -/
theorem coeFn_timeTrace (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b) (t : ℝ)
    (F : FourierRestrictionSpace E m h w b) :
    timeTrace hh hw hb t F =ᵐ[m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)]
      fun ξ => 𝓕⁻ (fun τ => F (τ, ξ)) t :=
  (memLp_fourierInv_of_memLp_fourierRestrictionMeasure hh hw hb (Lp.memLp F) t).coeFn_toLp

/-- The operator norm of `F ↦ u(t)` is at most `(∫ ⟨σ⟩^{-2b} dσ)^{1/2}`, for every `t`. -/
theorem norm_timeTrace_le (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b) (t : ℝ) :
    ‖(timeTrace hh hw hb t : FourierRestrictionSpace E m h w b →L[ℂ] _)‖ ≤
      √(∫ σ, (1 + σ ^ 2) ^ (-b)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- `‖u(t)‖_{L²(w² m)} ≤ (∫ ⟨σ⟩^{-2b} dσ)^{1/2} ‖F‖_{X^{w,b}_h}` for every `t`. -/
theorem norm_timeTrace_apply_le (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b) (t : ℝ)
    (F : FourierRestrictionSpace E m h w b) :
    ‖timeTrace hh hw hb t F‖ ≤ √(∫ σ, (1 + σ ^ 2) ^ (-b)) * ‖F‖ :=
  norm_toLp_fourierInv_le hh hw hb F t

/-- Dominated convergence for the slices of `F`: if the inverse transforms in `τ` of the slices of
`F` converge along `l` to `g(ξ)` for almost every `ξ`, and `‖g(ξ)‖ ≤ ∫ ‖F(τ, ξ)‖ dτ`, then they
converge to `g` in `L²(w² m)`. -/
private theorem tendsto_eLpNorm_fourierInv_sub (hh : Measurable h) (hw : Measurable w)
    (hb : 1 / 2 < b) (F : FourierRestrictionSpace E m h w b) {l : Filter ℝ}
    [l.IsCountablyGenerated] {g : Ξ → E}
    (hg : AEStronglyMeasurable g (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)))
    (hgle : ∀ᵐ ξ ∂(m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)),
      ‖g ξ‖ₑ ≤ ∫⁻ τ, ‖F (τ, ξ)‖ₑ)
    (hlim : ∀ᵐ ξ ∂(m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)),
      Tendsto (fun s => 𝓕⁻ (fun τ => F (τ, ξ)) s) l (𝓝 (g ξ))) :
    Tendsto (fun s => eLpNorm (fun ξ => 𝓕⁻ (fun τ => F (τ, ξ)) s - g ξ) 2
      (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2))) l (𝓝 0) := by
  set ν := m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2)
  have hu (s : ℝ) := ((Lp.aestronglyMeasurable F).mono_ac
    (volume_prod_withDensity_absolutelyContinuous_fourierRestrictionMeasure hh hw
      b)).fourierInv_prod_left_apply s
  -- The bound `(2 ∫ ‖F(τ, ξ)‖ dτ)²` of the squared distances has finite integral.
  have hfin : ∫⁻ ξ, (2 * ∫⁻ τ, ‖F (τ, ξ)‖ₑ) ^ 2 ∂ν ≠ ∞ := by
    simp_rw [mul_pow]
    rw [lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.mul_ne_top (by simp)
      ((lintegral_lintegral_enorm_sq_le_eLpNorm_fourierRestrictionMeasure hh hw b
        (Lp.aestronglyMeasurable F)).trans_lt (ENNReal.mul_lt_top
          (by simp [lintegral_one_add_sq_rpow_neg_eq hb])
          (ENNReal.pow_lt_top (Lp.eLpNorm_lt_top F)))).ne
  -- So the squared `L²` distances tend to `0` by dominated convergence.
  have hsq : Tendsto (fun s => ∫⁻ ξ, ‖𝓕⁻ (fun τ => F (τ, ξ)) s - g ξ‖ₑ ^ 2 ∂ν) l (𝓝 0) := by
    have := tendsto_lintegral_filter_of_dominated_convergence' (μ := ν) (l := l)
      (f := fun _ => 0) (fun ξ => (2 * ∫⁻ τ, ‖F (τ, ξ)‖ₑ) ^ 2)
      (.of_forall fun s => ((hu s).sub hg).eNorm.pow_const 2) ?_ hfin ?_
    · simpa using this
    · refine .of_forall fun s => ?_
      filter_upwards [hgle] with ξ hξ
      gcongr
      exact eNorm_sub_le.trans ((add_le_add (enorm_fourierInv_le _ s) hξ).trans_eq
        (two_mul _).symm)
    · filter_upwards [hlim] with ξ hξ
      have h0 := (continuous_eNorm.tendsto 0).comp (sub_self (g ξ) ▸ hξ.sub_const (g ξ))
      simpa using ENNReal.Tendsto.pow (n := 2) h0
  -- Take square roots.
  have hroot := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp hsq
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hroot
  refine hroot.congr fun s => ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  · simp
  · exact (hu s).sub hg

/-- **Continuity in time.** For `b > 1/2` and `F ∈ X^{w,b}_h`, the function of time
`t ↦ u(t)` with values in `L²(w² m)` is continuous. -/
theorem continuous_timeTrace (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b)
    (F : FourierRestrictionSpace E m h w b) :
    Continuous fun t => timeTrace hh hw hb t F := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_fourierInv_sub hh hw hb F (l := 𝓝 t)
    (Lp.aestronglyMeasurable (timeTrace hh hw hb t F)) ?_ ?_).congr fun s => eLpNorm_congr_ae ?_
  · filter_upwards [coeFn_timeTrace hh hw hb t F] with ξ hξ
    rw [hξ]
    exact enorm_fourierInv_le _ t
  · filter_upwards [ae_integrable_of_memLp_fourierRestrictionMeasure hh hw hb (Lp.memLp F),
      coeFn_timeTrace hh hw hb t F] with ξ hξ ht
    rw [ht]
    exact hξ.continuous_fourierInv.tendsto t
  · filter_upwards [coeFn_timeTrace hh hw hb s F] with ξ hξ
    rw [Pi.sub_apply, hξ]

/-- **Decay at infinity.** For `b > 1/2` and `F ∈ X^{w,b}_h`, `u(t)` tends to `0` in
`L²(w² m)` as `|t| → ∞`. For each frequency this is the Riemann–Lebesgue lemma. -/
theorem tendsto_timeTrace_cocompact (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b)
    (F : FourierRestrictionSpace E m h w b) :
    Tendsto (fun t => timeTrace hh hw hb t F) (cocompact ℝ) (𝓝 0) := by
  have : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine (tendsto_eLpNorm_fourierInv_sub hh hw hb F (l := cocompact ℝ) (g := 0)
    aestronglyMeasurable_zero (.of_forall fun ξ => by simp) (.of_forall fun ξ => by
      simpa [Real.fourierInv_eq_fourier_comp_neg] using Real.zero_at_infty_fourier _)).congr
    fun s => eLpNorm_congr_ae ?_
  filter_upwards [coeFn_timeTrace hh hw hb s F,
    Lp.coeFn_zero E 2 (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2))] with ξ h1 h2
  rw [Pi.sub_apply, h1, h2]

/-- **Elements of `X^{w,b}_h` as functions of time**, for `b > 1/2`: the bounded operator
`F ↦ u` to the continuous functions `ℝ → L²(w² m)` that vanish at infinity, with the sup norm.
Its norm is at most `(∫ ⟨σ⟩^{-2b} dσ)^{1/2}`. -/
def timeTraceZeroAtInfty (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b) :
    FourierRestrictionSpace E m h w b →L[ℂ]
      C₀(ℝ, Lp E 2 (m.withDensity fun ξ => ENNReal.ofReal (w ξ ^ 2))) :=
  LinearMap.mkContinuous
    { toFun F := ⟨⟨fun t => timeTrace hh hw hb t F, continuous_timeTrace hh hw hb F⟩,
        tendsto_timeTrace_cocompact hh hw hb F⟩
      map_add' F G := by
        ext1 t
        simp
      map_smul' c F := by
        ext1 t
        simp }
    √(∫ σ, (1 + σ ^ 2) ^ (-b)) fun F => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (by positivity)]
      exact fun t => norm_timeTrace_apply_le hh hw hb t F

@[simp]
theorem timeTraceZeroAtInfty_apply (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b)
    (F : FourierRestrictionSpace E m h w b) (t : ℝ) :
    timeTraceZeroAtInfty hh hw hb F t = timeTrace hh hw hb t F :=
  (rfl)

/-- `sup_t ‖u(t)‖_{L²(w² m)} ≤ (∫ ⟨σ⟩^{-2b} dσ)^{1/2} ‖F‖_{X^{w,b}_h}`: the operator norm of
`F ↦ u` is at most `(∫ ⟨σ⟩^{-2b} dσ)^{1/2}`. -/
theorem norm_timeTraceZeroAtInfty_le (hh : Measurable h) (hw : Measurable w) (hb : 1 / 2 < b) :
    ‖(timeTraceZeroAtInfty hh hw hb : FourierRestrictionSpace E m h w b →L[ℂ] _)‖ ≤
      √(∫ σ, (1 + σ ^ 2) ^ (-b)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end FourierRestrictionSpace

end TauCeti

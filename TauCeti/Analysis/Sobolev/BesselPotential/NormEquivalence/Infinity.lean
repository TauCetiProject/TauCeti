/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.MeasureTheory.Function.Sign

/-!
# The Bessel-potential and weak-derivative scales differ at `p = ∞`

For `1 < p < ∞` and every natural order `k`, Calderón's theorem
(`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`) identifies the real functions in
Mathlib's Bessel-potential space `H^{k,p}(ℝⁿ)` with the values of the weak-derivative Sobolev space
`W^{k,p}(ℝⁿ)`. This file shows that the identification fails at `p = ∞`, already on the line and at
order one: there is a real bounded function on `ℝ` lying in `H^{1,∞}(ℝ)` that agrees almost
everywhere with no element of `W^{1,∞}(ℝ)`
(`TauCeti.exists_memSobolev_one_top_and_not_exists_wkp_value_eq`). So `H^{1,∞}(ℝ)` is not
contained in `W^{1,∞}(ℝ)`, and Bessel-potential spaces cannot replace weak-derivative ones as the
domain theory at this endpoint.

The witness is `u = J^{-1} 1_{[0, 1]}`, the Bessel potential of order `-1` of the indicator of
`[0, 1]`, that is the convolution of the indicator with the Bessel kernel `G₁`. By construction
`J u = 1_{[0, 1]}` is bounded, so `u ∈ H^{1,∞}`. Its distributional derivative is the Fourier
multiplier with symbol `2πi ξ (1 + ξ²)^{-1/2}` applied to the indicator. This symbol differs from
`2πi sign ξ`, which is `-2π` times the symbol `-i sign ξ` of the Hilbert transform `H`, by the
square-integrable function `2πi (ξ (1 + ξ²)^{-1/2} - sign ξ)`, so
`u' = -2π H 1_{[0, 1]} + v` with `v` bounded
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two`). But
`H 1_{[0, 1]} (x) = π⁻¹ log |x / (x - 1)|` off `[0, 1]`
(`TauCeti.ae_rieszTransform_indicatorConstLp_eq_log_smul`), which is unbounded as `x → 1⁺`. So `u'`
is not essentially bounded and `u ∉ W^{1,∞}`.

## References

* A.-P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49 (the identification for `1 < p < ∞`).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3
  (the identification for `1 < p < ∞`), and Chapter II, §1 (the Hilbert transform).
-/

public section

noncomputable section

open MeasureTheory Set TemperedDistribution Complex
open scoped ENNReal Real LineDeriv SchwartzMap

namespace TauCeti

/-! ### The Hilbert transform of `1_{[0, 1]}` is unbounded -/

/-- The indicator of `[0, 1]` as an element of `L²(ℝ, ℂ)`. -/
private abbrev indicatorIcc₂ : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Icc (0 : ℝ) 1) measurableSet_Icc measure_Icc_lt_top.ne 1

/-- The indicator of `[0, 1]` as an element of `L^∞(ℝ, ℂ)`. -/
private abbrev indicatorIccTop : Lp ℂ ∞ (volume : Measure ℝ) :=
  indicatorConstLp ∞ (s := Icc (0 : ℝ) 1) measurableSet_Icc measure_Icc_lt_top.ne 1

/-- The two indicators of `[0, 1]` define the same tempered distribution. -/
private theorem toTemperedDistribution_indicatorIccTop :
    (indicatorIccTop : 𝓢'(ℝ, ℂ)) = (indicatorIcc₂ : 𝓢'(ℝ, ℂ)) := by
  ext φ
  simp only [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (s := Icc (0 : ℝ) 1) (c := (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (s := Icc (0 : ℝ) 1) (c := (1 : ℂ))] with x h₁ h₂
  rw [h₁, h₂]

/-- The Hilbert transform `H 1_{[0, 1]} (x) = π⁻¹ log |x / (x - 1)|` is not essentially bounded:
it tends to infinity as `x → 1⁺`. -/
private theorem not_ae_norm_rieszTransform_indicatorIcc₂_le (C : ℝ) :
    ¬ ∀ᵐ x ∂volume, ‖rieszTransform ℂ (1 : ℝ) indicatorIcc₂ x‖ ≤ C := by
  intro h
  set δ := Real.exp (-(π * (C + 1)))
  have hδ : 0 < δ := Real.exp_pos _
  have : (ae (volume.restrict (Ioo (1 : ℝ) (1 + δ)))).NeBot :=
    ae_restrict_neBot.2 (by simp [hδ])
  obtain ⟨x, hxS, hxC, hxH⟩ :=
    ((ae_restrict_mem (measurableSet_Ioo (a := (1 : ℝ)) (b := 1 + δ))).and (ae_restrict_of_ae
      (h.and (ae_rieszTransform_indicatorConstLp_eq_log_smul (1 : ℝ) zero_le_one (1 : ℂ))))).exists
  have hx₁ : 0 < x - 1 := sub_pos.2 hxS.1
  rw [hxH fun hx ↦ hxS.1.not_ge hx.2, sub_zero] at hxC
  -- `exp (π (C + 1)) = δ⁻¹ < (x - 1)⁻¹ ≤ x / (x - 1)`, so the logarithm exceeds `π (C + 1)`.
  have hlog : π * (C + 1) < Real.log (x / (x - 1)) := by
    rw [Real.lt_log_iff_exp_lt (div_pos (by linarith [hxS.1]) hx₁)]
    calc Real.exp (π * (C + 1)) = δ⁻¹ := by simp [δ, Real.exp_neg]
      _ < (x - 1)⁻¹ := inv_strictAnti₀ hx₁ (by linarith [hxS.2])
      _ ≤ x / (x - 1) := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [hxS.1]) hx₁.le
  have hC : C + 1 < ‖(1 / π * Real.log (x / (x - 1))) • (1 : ℂ)‖ := by
    rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ Real.pi_pos, mul_comm]
    exact hlog
  linarith

/-! ### The symbols -/

/-- The symbol `ξ (1 + ξ²)^{-1/2}` of `(2πi)⁻¹ ∂ J^{-1}`, in the form in which
`TemperedDistribution.besselPotential_neg_one_lineDerivOp_eq` writes it. -/
private abbrev besselDerivSymbol (ξ : ℝ) : ℂ :=
  ((inner ℝ ξ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

private theorem besselDerivSymbol_eq (ξ : ℝ) :
    besselDerivSymbol ξ = ((ξ / √(1 + ξ ^ 2) : ℝ) : ℂ) := by
  simp only [besselDerivSymbol, RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs,
    sq_abs]
  congr 1
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv ξ, ← Real.rpow_neg (by positivity)]
  norm_num

private theorem memLp_besselDerivSymbol : MemLp besselDerivSymbol ∞ volume := by
  refine memLp_top_of_bound (by fun_prop : Measurable besselDerivSymbol).aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ ?_)
  rw [besselDerivSymbol_eq, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.2 (by positivity)), div_le_one (Real.sqrt_pos.2 (by positivity))]
  exact Real.abs_le_sqrt (by linarith [sq_nonneg ξ])

/-- The difference `ξ (1 + ξ²)^{-1/2} - sign ξ` between the symbol of `(2πi)⁻¹ ∂ J^{-1}` and that
of `i H`, which is at most `(1 + ξ²)^{-1/2}` in absolute value. -/
private abbrev symbolDifference (ξ : ℝ) : ℂ := ((ξ / √(1 + ξ ^ 2) - Real.sign ξ : ℝ) : ℂ)

private theorem norm_symbolDifference_le (ξ : ℝ) : ‖symbolDifference ξ‖ ≤ (√(1 + ξ ^ 2))⁻¹ := by
  have hr : 0 < √(1 + ξ ^ 2) := Real.sqrt_pos.2 (by positivity)
  -- `|ξ| ≤ √(1 + ξ²) ≤ 1 + |ξ|`
  have h₁ : |ξ| ≤ √(1 + ξ ^ 2) := Real.abs_le_sqrt (by linarith [sq_nonneg ξ])
  have h₂ : √(1 + ξ ^ 2) ≤ 1 + |ξ| := Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [sq_abs ξ, abs_nonneg ξ]⟩
  rw [Complex.norm_real, Real.norm_eq_abs, ← one_div, le_div_iff₀ hr]
  have habs : |ξ / √(1 + ξ ^ 2) - Real.sign ξ| * √(1 + ξ ^ 2) =
      |ξ - Real.sign ξ * √(1 + ξ ^ 2)| := by
    rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, sub_mul, div_mul_cancel₀ _ hr.ne']
  rw [habs, abs_le]
  rcases lt_trichotomy ξ 0 with hξ | rfl | hξ
  · rw [abs_of_neg hξ] at h₁ h₂
    rw [Real.sign_of_neg hξ]
    constructor <;> linarith
  · simp
  · rw [abs_of_pos hξ] at h₁ h₂
    rw [Real.sign_of_pos hξ]
    constructor <;> linarith

private theorem memLp_two_symbolDifference : MemLp symbolDifference 2 volume := by
  have hm : AEStronglyMeasurable symbolDifference volume := by
    refine (Complex.measurable_ofReal.comp ?_).aestronglyMeasurable
    exact (by fun_prop : Measurable fun ξ : ℝ ↦ ξ / √(1 + ξ ^ 2)).sub measurable_real_sign
  refine (memLp_two_iff_integrable_sq_norm hm).2 (integrable_inv_one_add_sq.mono'
    (by fun_prop) (ae_of_all _ fun ξ ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖symbolDifference ξ‖ ^ 2 ≤ ((√(1 + ξ ^ 2))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_symbolDifference_le ξ) 2
    _ = (1 + ξ ^ 2)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]

private theorem memLp_top_symbolDifference : MemLp symbolDifference ∞ volume :=
  memLp_top_of_bound memLp_two_symbolDifference.aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ (norm_symbolDifference_le ξ).trans
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [sq_nonneg ξ]))))

/-- The multiplier `(2πi)⁻¹ ∂ J^{-1}` is `i H` plus the multiplier with the square-integrable
symbol `symbolDifference`. -/
private theorem memLp_besselDerivSymbol_toLp_eq :
    memLp_besselDerivSymbol.toLp _ =
      Complex.I • rieszSymbolLp (1 : ℝ) + memLp_top_symbolDifference.toLp _ := by
  refine Lp.ext ?_
  filter_upwards [memLp_besselDerivSymbol.coeFn_toLp, Lp.coeFn_add (Complex.I • rieszSymbolLp 1)
    (memLp_top_symbolDifference.toLp _), Lp.coeFn_smul Complex.I (rieszSymbolLp (1 : ℝ)),
    coeFn_rieszSymbolLp (1 : ℝ), memLp_top_symbolDifference.coeFn_toLp] with ξ h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅, besselDerivSymbol_eq, rieszSymbol_real,
    smul_eq_mul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, one_mul]
  push_cast
  ring

/-- The multiplier with symbol `ξ (1 + ξ²)^{-1/2}` does not map `1_{[0, 1]}` to an essentially
bounded function: it is `i H 1_{[0, 1]}` plus an essentially bounded function. -/
private theorem not_ae_norm_fourierMultiplierCLM_besselDerivSymbol_le (C : ℝ) :
    ¬ ∀ᵐ x ∂volume, ‖Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _) indicatorIcc₂ x‖ ≤
      C := by
  intro hT
  set S := Lp.fourierMultiplierCLM ℂ (memLp_top_symbolDifference.toLp _) indicatorIcc₂
  have hS : MemLp S ∞ volume :=
    (Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two
      memLp_top_symbolDifference.coeFn_toLp memLp_two_symbolDifference _).trans_lt
        (ENNReal.mul_lt_top memLp_two_symbolDifference (Lp.eLpNorm_lt_top _))
  have hTS : Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _) indicatorIcc₂ =
      Complex.I • rieszTransform ℂ (1 : ℝ) indicatorIcc₂ + S := by
    rw [memLp_besselDerivSymbol_toLp_eq, Lp.fourierMultiplierCLM_add,
      Lp.fourierMultiplierCLM_smul, rieszTransform_def, add_apply,
      smul_apply]
  -- Hence `H 1_{[0, 1]} = -i (T 1_{[0, 1]} - S)` is essentially bounded, which it is not.
  refine not_ae_norm_rieszTransform_indicatorIcc₂_le (C + ‖hS.toLp S‖) ?_
  filter_upwards [hT, Lp.ae_norm_le_norm_top (hS.toLp S), hS.coeFn_toLp,
    Lp.coeFn_add (Complex.I • rieszTransform ℂ (1 : ℝ) indicatorIcc₂) S,
    Lp.coeFn_smul Complex.I (rieszTransform ℂ (1 : ℝ) indicatorIcc₂)] with x h₁ h₂ h₃ h₄ h₅
  rw [← hTS, Pi.add_apply, h₅, Pi.smul_apply] at h₄
  rw [h₃] at h₂
  have hH : rieszTransform ℂ (1 : ℝ) indicatorIcc₂ x = -Complex.I •
      (Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _) indicatorIcc₂ x - S x) := by
    rw [h₄, add_sub_cancel_right, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [hH, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

/-! ### The witness `J^{-1} 1_{[0, 1]}` -/

/-- The Bessel potential `J^{-1} 1_{[0, 1]}` is a real bounded function: it is the convolution of
the indicator with the real Bessel kernel `G₁`. -/
private theorem exists_ofRealCLM_compLp_eq_besselPotential_indicatorIccTop :
    ∃ u : Lp ℝ ∞ (volume : Measure ℝ),
      (Complex.ofRealCLM.compLp u : 𝓢'(ℝ, ℂ)) = besselPotential ℝ ℂ (-1) indicatorIccTop := by
  obtain ⟨g, hg, hgK, -⟩ := exists_besselPotential_neg_eq_and_norm_le_norm one_pos indicatorIccTop
  have hgK' := hgK.trans (Filter.EventuallyEq.of_eq (convolution_congr
    (ContinuousLinearMap.lsmul ℂ ℂ) (Filter.EventuallyEq.refl _ _)
      (indicatorConstLp_coeFn (p := ∞) (s := Icc (0 : ℝ) 1) (hs := measurableSet_Icc)
        (hμs := measure_Icc_lt_top.ne) (c := (1 : ℂ)))))
  have hreal : ∀ᵐ x ∂volume, ((g x).re : ℂ) = g x := by
    filter_upwards [hgK'] with x hx
    rw [hx, convolution_def]
    have hint : (fun t ↦ ContinuousLinearMap.lsmul ℂ ℂ (besselKernel 1 t : ℂ)
        ((Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) (x - t))) =
        fun t ↦ ((besselKernel 1 t * (Icc (0 : ℝ) 1).indicator 1 (x - t) : ℝ) : ℂ) := by
      ext t
      by_cases ht : x - t ∈ Icc (0 : ℝ) 1 <;> simp [ht]
    rw [hint, integral_complex_ofReal, Complex.ofReal_re]
  refine ⟨Complex.reCLM.compLp g, hg ▸ congrArg _ (Lp.ext ?_)⟩
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp g),
    Complex.reCLM.coeFn_compLp g, hreal] with x h₁ h₂ h₃
  rw [h₁, Complex.ofRealCLM_apply, h₂, Complex.reCLM_apply, h₃]

/-- The derivative of `J^{-1} 1_{[0, 1]}` is the `L²` function `2πi T 1_{[0, 1]}`, where `T` is the
multiplier with symbol `ξ (1 + ξ²)^{-1/2}`. -/
private theorem lineDerivOp_besselPotential_indicatorIccTop :
    ∂_{(1 : ℝ)} (besselPotential ℝ ℂ (-1) indicatorIccTop) =
      ((2 * π * Complex.I) • Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _)
        indicatorIcc₂ : Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [lineDerivOp_besselPotential, besselPotential_neg_one_lineDerivOp_eq,
    toTemperedDistribution_indicatorIccTop, Lp.toTemperedDistribution_smul]
  exact congrArg ((2 * π * Complex.I) • ·) (Lp.fourierMultiplierCLM_toTemperedDistribution_eq
    (F := ℂ) (g := besselDerivSymbol) (hg := by fun_prop) (hg' := memLp_besselDerivSymbol)
    (f := indicatorIcc₂))

/-- **`H^{1,∞}(ℝ)` is not contained in `W^{1,∞}(ℝ)`.** There is a real bounded function `u` on
`ℝ` whose complexification lies in Mathlib's Bessel-potential space `H^{1,∞}(ℝ)` but which agrees
almost everywhere with no element of the weak-derivative Sobolev space `W^{1,∞}(ℝ)`. So Calderón's
identification `MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq` of the two scales
for `1 < p < ∞` fails at `p = ∞`. -/
theorem exists_memSobolev_one_top_and_not_exists_wkp_value_eq :
    ∃ u : Lp ℝ ∞ (volume : Measure ℝ),
      MemSobolev 1 ∞ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) ∧
        ¬ ∃ w : Wkp volume ⊤ ∞ 1, (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] u := by
  obtain ⟨u, hu⟩ := exists_ofRealCLM_compLp_eq_besselPotential_indicatorIccTop
  refine ⟨u, ⟨indicatorIccTop, by rw [hu]; simp⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  -- A weak derivative `d ∈ L^∞` of `u` is its distributional derivative.
  obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value 0 w (1 : ℝ)
  have hvol : (volume : Measure ℝ).restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) = volume := by
    simp
  set d' : Lp ℝ ∞ (volume : Measure ℝ) := castLpₗᵢ (𝕜 := ℝ) hvol (Wkp.value 0 d)
  have hd' : HasWeakLineDerivOn volume ⊤ u d' 1 :=
    (hd.congr_ae (ae_restrict_of_ae hw)).congr_ae_deriv
      (.of_forall fun x ↦ (coeFn_castLpₗᵢ hvol _ x).symm)
  have hD := (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq u d' 1).1 hd'
  rw [hu, lineDerivOp_besselPotential_indicatorIccTop] at hD
  -- So `2πi T 1_{[0, 1]} = D` is essentially bounded, and so is `T 1_{[0, 1]}`.
  set D := Complex.ofRealCLM.compLp d'
  set T := Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _) indicatorIcc₂
  have hDT : ⇑D =ᵐ[volume] ⇑((2 * π * Complex.I) • T) :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq D
      ((Lp.memLp _).locallyIntegrable (by norm_num)) fun φ ↦ by
        rw [← hD, Lp.toTemperedDistribution_apply]
  refine not_ae_norm_fourierMultiplierCLM_besselDerivSymbol_le ((2 * π)⁻¹ * ‖D‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top D, hDT, Lp.coeFn_smul (2 * π * Complex.I) T]
    with x h₁ h₂ h₃
  have h2π : ‖2 * π * Complex.I‖ = 2 * π := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [h₂, h₃, Pi.smul_apply, norm_smul, h2π] at h₁
  rwa [le_inv_mul_iff₀ (by positivity)]

end TauCeti

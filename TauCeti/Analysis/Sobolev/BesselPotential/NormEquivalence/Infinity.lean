/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Basic
public import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Tendsto
import TauCeti.MeasureTheory.Function.Sign

/-!
# The Bessel-potential and weak-derivative scales differ at `p = ∞`

For `1 < p < ∞` and every natural order `k`, Calderón's theorem
(`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`) identifies the real functions in
Mathlib's Bessel-potential space `H^{k,p}(ℝⁿ)` with the values of the weak-derivative Sobolev space
`W^{k,p}(ℝⁿ)`. This file shows that the identification fails at `p = ∞` in both directions, already
on the line and at order one.

* There is a real bounded function on `ℝ` lying in `H^{1,∞}(ℝ)` that agrees almost everywhere with
  no element of `W^{1,∞}(ℝ)` (`TauCeti.exists_memSobolev_one_top_and_not_exists_wkp_value_eq`). So
  `H^{1,∞}(ℝ)` is not contained in `W^{1,∞}(ℝ)`.
* There is a real bounded function on `ℝ` that agrees almost everywhere with an element of
  `W^{1,∞}(ℝ)` but does not lie in `H^{1,∞}(ℝ)`
  (`TauCeti.exists_wkp_value_ae_eq_and_not_memSobolev_one_top`). So `W^{1,∞}(ℝ)` is not contained
  in `H^{1,∞}(ℝ)`. The witness is a Lipschitz function with compact support.

Bessel-potential spaces therefore cannot replace weak-derivative ones as the domain theory at this
endpoint.

For the first non-inclusion, the witness is `u = J^{-1} 1_{[0, 1]}`, the Bessel potential of order
`-1` of the indicator of `[0, 1]`, that is the convolution of the indicator with the Bessel kernel
`G₁`. By construction `J u = 1_{[0, 1]}` is bounded, so `u ∈ H^{1,∞}`. Its distributional
derivative is the Fourier multiplier with symbol `2πi ξ (1 + ξ²)^{-1/2}` applied to the indicator.
This symbol differs from `2πi sign ξ`, which is `-2π` times the symbol `-i sign ξ` of the Hilbert
transform `H`, by the square-integrable function `2πi (ξ (1 + ξ²)^{-1/2} - sign ξ)`, so
`u' = -2π H 1_{[0, 1]} + v` with `v` bounded
(`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two`). But
`H 1_{[0, 1]} (x) = π⁻¹ log |x / (x - 1)|` off `[0, 1]`
(`TauCeti.ae_rieszTransform_indicatorConstLp_eq_log_smul`), which is unbounded as `x → 1⁺`. So `u'`
is not essentially bounded and `u ∉ W^{1,∞}`.

For the converse, let `u ∈ L^∞(ℝ)` have a weak derivative `g ∈ L²(ℝ)`. On the line `Δ = ∂²`, so
`J u = J^{-1} (u - (2π)⁻² ∂ g)`, and `J^{-1} ∂` is `2πi` times the multiplier with symbol
`ξ (1 + ξ²)^{-1/2}`, that is `-2π H` up to the bounded error above. Hence
`J u = J^{-1} u + (2π)⁻¹ H g + v` with `J^{-1} u` and `v` bounded, and `u ∈ H^{1,∞}` exactly when
`H g` is essentially bounded (`TauCeti.memSobolev_one_top_iff_memLp_rieszTransform`). The witness
is the trapezoid that rises with slope `1` on `[0, 1]`, equals `1` on `[1, 2]` and falls with slope
`-1` on `[2, 3]`. It is Lipschitz, hence in `W^{1,∞}`, with derivative
`g = 1_{[0, 1]} - 1_{[2, 3]}`. For `1 < x < 2`,
`H g (x) = π⁻¹ (log (x / (x - 1)) - log ((x - 2) / (x - 3)))`, which is unbounded as `x → 1⁺`.

## References

* A.-P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49 (the identification for `1 < p < ∞`).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3
  (the identification for `1 < p < ∞`), and Chapter II, §1 (the Hilbert transform).
-/

public section

noncomputable section

open MeasureTheory Set TemperedDistribution Complex
open scoped ENNReal Real LineDeriv Laplacian SchwartzMap

namespace TauCeti

/-! ### The Hilbert transform of `1_{[0, 1]}` is unbounded -/

/-- The indicator of `[0, 1]` as an element of `L²(ℝ, ℂ)`. -/
private abbrev indicatorIcc₂ : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Icc (0 : ℝ) 1) measurableSet_Icc measure_Icc_lt_top.ne 1

/-- The indicator of `[0, 1]` as an element of `L^∞(ℝ, ℂ)`. -/
private abbrev indicatorIccTop : Lp ℂ ∞ (volume : Measure ℝ) :=
  indicatorConstLp ∞ (s := Icc (0 : ℝ) 1) measurableSet_Icc measure_Icc_lt_top.ne 1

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
  rw [h₁, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅]
  simp only [besselDerivSymbol_eq, rieszSymbol_real, smul_eq_mul]
  push_cast
  linear_combination (Real.sign ξ : ℂ) * Complex.I_sq

/-- The multiplier with the square-integrable symbol `symbolDifference` maps `L²` into `L^∞`. -/
private theorem memLp_top_fourierMultiplierCLM_symbolDifference (f : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (Lp.fourierMultiplierCLM ℂ (memLp_top_symbolDifference.toLp _) f) ∞ volume :=
  (Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_two
    memLp_top_symbolDifference.coeFn_toLp memLp_two_symbolDifference _).trans_lt
      (ENNReal.mul_lt_top memLp_two_symbolDifference (Lp.eLpNorm_lt_top _))

/-- On `L²`, the multiplier with symbol `ξ (1 + ξ²)^{-1/2}` is `i H` plus the multiplier with the
square-integrable symbol `symbolDifference`. -/
private theorem fourierMultiplierCLM_besselDerivSymbol_eq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _) f =
      Complex.I • rieszTransform ℂ (1 : ℝ) f +
        Lp.fourierMultiplierCLM ℂ (memLp_top_symbolDifference.toLp _) f := by
  rw [memLp_besselDerivSymbol_toLp_eq, Lp.fourierMultiplierCLM_add,
    Lp.fourierMultiplierCLM_smul, rieszTransform_def, add_apply, smul_apply]

/-- The multiplier with symbol `ξ (1 + ξ²)^{-1/2}` does not map `1_{[0, 1]}` to an essentially
bounded function: it is `i H 1_{[0, 1]}` plus an essentially bounded function. -/
private theorem not_ae_norm_fourierMultiplierCLM_besselDerivSymbol_le (C : ℝ) :
    ¬ ∀ᵐ x ∂volume, ‖Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _) indicatorIcc₂ x‖ ≤
      C := by
  intro hT
  set S := Lp.fourierMultiplierCLM ℂ (memLp_top_symbolDifference.toLp _) indicatorIcc₂
  have hS : MemLp S ∞ volume := memLp_top_fourierMultiplierCLM_symbolDifference _
  have hTS := fourierMultiplierCLM_besselDerivSymbol_eq indicatorIcc₂
  -- Hence `H 1_{[0, 1]} = -i (T 1_{[0, 1]} - S)` is essentially bounded, which it is not.
  have hH : ∀ᵐ x ∂volume, ‖rieszTransform ℂ (1 : ℝ) indicatorIcc₂ x‖ ≤ C + ‖hS.toLp S‖ := by
    filter_upwards [hT, Lp.ae_norm_le_norm_top (hS.toLp S), hS.coeFn_toLp,
      Lp.coeFn_add (Complex.I • rieszTransform ℂ (1 : ℝ) indicatorIcc₂) S,
      Lp.coeFn_smul Complex.I (rieszTransform ℂ (1 : ℝ) indicatorIcc₂)] with x h₁ h₂ h₃ h₄ h₅
    rw [← hTS, Pi.add_apply, h₅, Pi.smul_apply] at h₄
    rw [h₃] at h₂
    have hH : rieszTransform ℂ (1 : ℝ) indicatorIcc₂ x = -Complex.I •
        (Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _) indicatorIcc₂ x - S x) := by
      rw [h₄]
      simp [← mul_assoc]
    rw [hH, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  exact ((memLp_top_of_bound (Lp.aestronglyMeasurable _) _ hH).eLpNorm_lt_top).ne
    (eLpNorm_top_rieszTransform_indicatorConstLp_eq_top one_ne_zero zero_lt_one one_ne_zero)

/-! ### The witness `J^{-1} 1_{[0, 1]}` -/

/-- The Bessel potential `J^{-1} 1_{[0, 1]}` is a real bounded function: `J^{-1}` commutes with
complex conjugation, which fixes the indicator. -/
private theorem exists_ofRealCLM_compLp_eq_besselPotential_indicatorIccTop :
    ∃ u : Lp ℝ ∞ (volume : Measure ℝ),
      (Complex.ofRealCLM.compLp u : 𝓢'(ℝ, ℂ)) = besselPotential ℝ ℂ (-1) indicatorIccTop := by
  obtain ⟨g, hg, -, -⟩ := exists_besselPotential_neg_eq_and_norm_le_norm one_pos indicatorIccTop
  set L : ℂ →L⋆[ℂ] ℂ := (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  have hind : conjPostcompCLM L (indicatorIccTop : 𝓢'(ℝ, ℂ)) = indicatorIccTop := by
    refine (conjPostcompCLM_toTemperedDistribution_eq_self_iff L _).2 ?_
    filter_upwards [indicatorConstLp_coeFn (p := ∞) (s := Icc (0 : ℝ) 1) (hs := measurableSet_Icc)
      (hμs := measure_Icc_lt_top.ne) (c := (1 : ℂ))] with x hx
    by_cases h : x ∈ Icc (0 : ℝ) 1 <;> simp [L, hx, h]
  have hreal : ∀ᵐ x ∂volume, L (g x) = g x :=
    (conjPostcompCLM_toTemperedDistribution_eq_self_iff L g).1 <| by
      rw [← hg, ← besselPotential_conjPostcompCLM, hind]
  refine ⟨Complex.reCLM.compLp g, hg ▸ congrArg _ (Lp.ext ?_)⟩
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp g),
    Complex.reCLM.coeFn_compLp g, hreal] with x h₁ h₂ h₃
  rw [h₁, Complex.ofRealCLM_apply, h₂, Complex.reCLM_apply]
  exact Complex.conj_eq_iff_re.1 h₃

/-- The derivative of `J^{-1} 1_{[0, 1]}` is the `L²` function `2πi T 1_{[0, 1]}`, where `T` is the
multiplier with symbol `ξ (1 + ξ²)^{-1/2}`. -/
private theorem lineDerivOp_besselPotential_indicatorIccTop :
    ∂_{(1 : ℝ)} (besselPotential ℝ ℂ (-1) indicatorIccTop) =
      ((2 * π * Complex.I) • Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _)
        indicatorIcc₂ : Lp ℂ 2 (volume : Measure ℝ)) := by
  have h : (indicatorIccTop : 𝓢'(ℝ, ℂ)) = indicatorIcc₂ :=
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2
      (indicatorConstLp_coeFn.trans indicatorConstLp_coeFn.symm)
  rw [lineDerivOp_besselPotential, besselPotential_neg_one_lineDerivOp_eq, h,
    Lp.toTemperedDistribution_smul]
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
    (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 hD).symm
  refine not_ae_norm_fourierMultiplierCLM_besselDerivSymbol_le ((2 * π)⁻¹ * ‖D‖) ?_
  filter_upwards [Lp.ae_norm_le_norm_top D, hDT, Lp.coeFn_smul (2 * π * Complex.I) T]
    with x h₁ h₂ h₃
  have h2π : ‖2 * π * Complex.I‖ = 2 * π := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [h₂, h₃, Pi.smul_apply, norm_smul, h2π] at h₁
  rwa [le_inv_mul_iff₀ (by positivity)]

/-! ### Functions with a square-integrable weak derivative -/

/-- **`J u` up to a bounded error.** For `u ∈ L^∞(ℝ)` with weak derivative `g ∈ L²(ℝ)`, the
Bessel potential `J u` of order one is `(2π)⁻¹ H g` plus an essentially bounded function. -/
private theorem exists_besselPotential_one_eq_add_rieszTransform
    {u : Lp ℝ ∞ (volume : Measure ℝ)} {g : Lp ℝ 2 (volume : Measure ℝ)}
    (h : HasWeakLineDerivOn volume ⊤ u g 1) :
    ∃ b : Lp ℂ ∞ (volume : Measure ℝ),
      besselPotential ℝ ℂ 1 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) =
        (b : 𝓢'(ℝ, ℂ)) + ((2 * π : ℂ)⁻¹ •
          rieszTransform ℂ (1 : ℝ) (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure ℝ)) := by
  set G := Complex.ofRealCLM.compLp g
  set U : 𝓢'(ℝ, ℂ) := Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)
  have hD : ∂_{(1 : ℝ)} U = (G : 𝓢'(ℝ, ℂ)) :=
    (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq u g 1).1 h
  obtain ⟨b₀, hb₀, -, -⟩ := exists_besselPotential_neg_eq_and_norm_le_norm one_pos
    (Complex.ofRealCLM.compLp u)
  set S := Lp.fourierMultiplierCLM ℂ (memLp_top_symbolDifference.toLp _) G
  have hS : MemLp S ∞ volume := memLp_top_fourierMultiplierCLM_symbolDifference G
  have hSt : (S : 𝓢'(ℝ, ℂ)) = (hS.toLp S : 𝓢'(ℝ, ℂ)) :=
    Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hS.coeFn_toLp.symm
  have hTS := fourierMultiplierCLM_besselDerivSymbol_eq G
  -- On the line `Δ = ∂²`, so `J U = J^{-1} (U - (2π)⁻² ∂ G)`.
  have hΔ : Δ U = ∂_{(1 : ℝ)} (G : 𝓢'(ℝ, ℂ)) := by
    simp [laplacian_eq_sum (OrthonormalBasis.singleton (Fin 1) ℝ), hD]
  have hJ : besselPotential ℝ ℂ 1 U = besselPotential ℝ ℂ (-1) (besselPotential ℝ ℂ 2 U) := by
    rw [besselPotential_besselPotential_apply]
    norm_num
  -- `J^{-1} ∂ G = 2πi T G` with `T G = i H G + S`.
  have hT : besselPotential ℝ ℂ (-1) (∂_{(1 : ℝ)} (G : 𝓢'(ℝ, ℂ))) =
      (2 * π * Complex.I) • (((Complex.I • rieszTransform ℂ (1 : ℝ) G :
        Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) + (hS.toLp S : 𝓢'(ℝ, ℂ))) := by
    rw [besselPotential_neg_one_lineDerivOp_eq,
      Lp.fourierMultiplierCLM_toTemperedDistribution_eq (F := ℂ) (g := besselDerivSymbol)
        (hg := by fun_prop) (hg' := memLp_besselDerivSymbol) (f := G), hTS,
      Lp.toTemperedDistribution_add, hSt]
  have hc : -((2 * π : ℂ) ^ 2)⁻¹ * (2 * π * Complex.I) * Complex.I = (2 * π : ℂ)⁻¹ := by
    field_simp
    linear_combination -Complex.I_sq
  refine ⟨b₀ + (-((2 * π : ℂ) ^ 2)⁻¹ * (2 * π * Complex.I)) • hS.toLp S, ?_⟩
  -- Expand `J U = J^{-1} U - (2π)⁻² (2πi) (i H G + S)` and collect the coefficient of `H G`.
  rw [hJ, besselPotential_two_eq_sub_laplacian, map_sub, hb₀, hΔ,
    ContinuousLinearMap.map_smul_of_tower, hT, ← hc]
  simp only [Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul, ← Complex.coe_smul]
  push_cast
  module

/-- **Bessel regularity of order one at `p = ∞` through the Hilbert transform.** Let `u` be a real
bounded function on `ℝ` whose weak derivative `g` is square integrable. Then the complexification
of `u` lies in Mathlib's Bessel-potential space `H^{1,∞}(ℝ)` if and only if the Hilbert transform
`H g` of its derivative is essentially bounded. Here `H` is the Riesz transform on the line,
`TauCeti.rieszTransform` in the direction `1`, with symbol `-i sign ξ`. -/
theorem memSobolev_one_top_iff_memLp_rieszTransform {u : Lp ℝ ∞ (volume : Measure ℝ)}
    {g : Lp ℝ 2 (volume : Measure ℝ)} (h : HasWeakLineDerivOn volume ⊤ u g 1) :
    MemSobolev 1 ∞ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) ↔
      MemLp (rieszTransform ℂ (1 : ℝ) (Complex.ofRealCLM.compLp g)) ∞ volume := by
  obtain ⟨b, hb⟩ := exists_besselPotential_one_eq_add_rieszTransform h
  set H := rieszTransform ℂ (1 : ℝ) (Complex.ofRealCLM.compLp g)
  have h2π : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  constructor
  · rintro ⟨f, hf⟩
    rw [hb] at hf
    -- `(2π)⁻¹ H = f - b` is essentially bounded, and so is `H`.
    have hfb : ⇑((2 * π : ℂ)⁻¹ • H : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
        ⇑(f - b : Lp ℂ ∞ (volume : Measure ℝ)) :=
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 <| by
        rw [Lp.toTemperedDistribution_sub, ← hf]
        abel
    refine (((Lp.memLp (f - b)).ae_eq hfb.symm).const_smul (2 * π : ℂ)).ae_eq ?_
    filter_upwards [Lp.coeFn_smul (2 * π : ℂ)⁻¹ H] with x hx
    rw [Pi.smul_apply, hx, Pi.smul_apply, smul_smul, mul_inv_cancel₀ h2π, one_smul]
  · intro hH
    refine ⟨b + (2 * π : ℂ)⁻¹ • hH.toLp H, ?_⟩
    rw [hb, Lp.toTemperedDistribution_add, Lp.toTemperedDistribution_smul,
      Lp.toTemperedDistribution_smul,
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hH.coeFn_toLp.symm]

/-! ### The witness: a trapezoid -/

/-- The trapezoid with corners `0, 1, 2, 3`: it rises with slope `1` on `[0, 1]`, equals `1` on
`[1, 2]`, falls with slope `-1` on `[2, 3]` and vanishes outside `[0, 3]`. -/
private def trapezoid (x : ℝ) : ℝ := max 0 (min x 1) - max 0 (min (x - 2) 1)

/-- The derivative `1_{[0, 1]} - 1_{[2, 3]}` of the trapezoid. -/
private def trapezoidDeriv (x : ℝ) : ℝ :=
  (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1) x - (Icc (2 : ℝ) 3).indicator (fun _ ↦ 1) x

private theorem locallyLipschitz_trapezoid : LocallyLipschitz trapezoid :=
  (LocallyLipschitz.id.min_const 1 |>.const_max 0).sub
    ((LocallyLipschitz.id.sub (LocallyLipschitz.const 2)).min_const 1 |>.const_max 0)

private theorem abs_trapezoid_le (x : ℝ) : |trapezoid x| ≤ 1 := by
  unfold trapezoid
  rw [abs_le]
  constructor <;>
  linarith [le_max_left 0 (min x 1), le_max_left 0 (min (x - 2) 1),
    max_le (zero_le_one' ℝ) (min_le_right x 1), max_le (zero_le_one' ℝ) (min_le_right (x - 2) 1)]

private theorem measurable_trapezoidDeriv : Measurable trapezoidDeriv :=
  (measurable_const.indicator measurableSet_Icc).sub (measurable_const.indicator measurableSet_Icc)

private theorem abs_trapezoidDeriv_le (x : ℝ) : |trapezoidDeriv x| ≤ 1 := by
  unfold trapezoidDeriv
  by_cases h₁ : x ∈ Icc (0 : ℝ) 1 <;> by_cases h₂ : x ∈ Icc (2 : ℝ) 3
  · exact absurd (h₁.2.trans_lt (by norm_num : (1 : ℝ) < 2)) (not_lt.2 h₂.1)
  all_goals simp [h₁, h₂]

/-- Away from its corners the trapezoid is differentiable, with derivative
`1_{[0, 1]} - 1_{[2, 3]}`: it is affine near every other point. -/
private theorem hasDerivAt_trapezoid {x : ℝ} (hx : x ∉ ({0, 1, 2, 3} : Set ℝ)) :
    HasDerivAt trapezoid (trapezoidDeriv x) x := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨h0, h1, h2, h3⟩ := hx
  -- On each of the five open intervals cut out by the corners, the trapezoid is affine.
  have key : ∀ {a b c d : ℝ}, a < x → x < b → (∀ y ∈ Ioo a b, trapezoid y = c * y + d) →
      trapezoidDeriv x = c → HasDerivAt trapezoid (trapezoidDeriv x) x :=
    fun {a b c d} hax hxb hy hc ↦ by
      have h := ((hasDerivAt_id x).const_mul c).add_const d
      rw [mul_one] at h
      rw [hc]
      exact h.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hax hxb) fun y hy' ↦ by simp only [hy y hy', id])
  -- Each affine formula and each value of the derivative follows by splitting the `min`, `max`
  -- and indicators into cases.
  rcases lt_or_gt_of_ne h0 with hx0 | hx0
  · refine key (a := x - 1) (b := 0) (c := 0) (d := 0) (by linarith) hx0 ?_ ?_ <;>
      grind [trapezoid, trapezoidDeriv, indicator_apply]
  rcases lt_or_gt_of_ne h1 with hx1 | hx1
  · refine key (a := 0) (b := 1) (c := 1) (d := 0) hx0 hx1 ?_ ?_ <;>
      grind [trapezoid, trapezoidDeriv, indicator_apply]
  rcases lt_or_gt_of_ne h2 with hx2 | hx2
  · refine key (a := 1) (b := 2) (c := 0) (d := 1) hx1 hx2 ?_ ?_ <;>
      grind [trapezoid, trapezoidDeriv, indicator_apply]
  rcases lt_or_gt_of_ne h3 with hx3 | hx3
  · refine key (a := 2) (b := 3) (c := -1) (d := 3) hx2 hx3 ?_ ?_ <;>
      grind [trapezoid, trapezoidDeriv, indicator_apply]
  · refine key (a := 3) (b := x + 1) (c := 0) (d := 0) hx3 (by linarith) ?_ ?_ <;>
      grind [trapezoid, trapezoidDeriv, indicator_apply]

private theorem ae_hasDerivAt_trapezoid :
    ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt trapezoid (trapezoidDeriv x) x :=
  (measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero volume)).mono
    fun _ hx ↦ hasDerivAt_trapezoid hx

/-- The derivative `1_{[0, 1]} - 1_{[2, 3]}` of the trapezoid as an element of `L²(ℝ)`. -/
private abbrev trapezoidDeriv₂ : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Icc (0 : ℝ) 1) measurableSet_Icc measure_Icc_lt_top.ne 1 -
    indicatorConstLp 2 (s := Icc (2 : ℝ) 3) measurableSet_Icc measure_Icc_lt_top.ne 1

private theorem trapezoidDeriv₂_ae_eq : ⇑trapezoidDeriv₂ =ᵐ[volume] trapezoidDeriv :=
  (Lp.coeFn_sub _ _).trans (indicatorConstLp_coeFn.sub indicatorConstLp_coeFn)

/-- The indicator of `[2, 3]` as an element of `L²(ℝ, ℂ)`. -/
private abbrev indicatorIcc₂₃ : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Icc (2 : ℝ) 3) measurableSet_Icc measure_Icc_lt_top.ne 1

/-- The complexification of `trapezoidDeriv₂` is the difference of the complex indicators. -/
private theorem ofRealCLM_compLp_trapezoidDeriv₂ :
    Complex.ofRealCLM.compLp trapezoidDeriv₂ = indicatorIcc₂ - indicatorIcc₂₃ := by
  rw [← ContinuousLinearMap.compLpₗ_apply, map_sub]
  simp

open Filter Topology in
/-- The Hilbert transform of `1_{[0, 1]} - 1_{[2, 3]}` is not essentially bounded: for
`1 < x < 2` it is `π⁻¹ (log (x / (x - 1)) - log ((x - 2) / (x - 3)))`, where the first logarithm
tends to infinity and the second to `log (1 / 2)` as `x → 1⁺`. -/
private theorem not_memLp_top_rieszTransform_trapezoidDeriv₂ :
    ¬ MemLp (rieszTransform ℂ (1 : ℝ) (Complex.ofRealCLM.compLp trapezoidDeriv₂)) ∞ volume := by
  rw [ofRealCLM_compLp_trapezoidDeriv₂, map_sub]
  have hratio : Tendsto (fun x : ℝ ↦ (x - 0) / (x - 1)) (𝓝[Ioo 1 2] 1) atTop := by
    simp_rw [div_eq_mul_inv]
    refine Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 - 0)
      (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_sub_right 0).tendsto 1))
      (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · simpa using tendsto_nhdsWithin_of_tendsto_nhds ((continuous_sub_right (1 : ℝ)).tendsto 1)
    · exact eventually_nhdsWithin_of_forall fun x hx ↦ sub_pos.2 hx.1
  have hlog₂ : Tendsto (fun x : ℝ ↦ Real.log ((x - 2) / (x - 3))) (𝓝[Ioo 1 2] 1)
      (𝓝 (Real.log ((1 - 2) / (1 - 3)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((continuous_sub_right 2).continuousAt.div
      (continuous_sub_right 3).continuousAt (by norm_num)).log (by norm_num)).tendsto
  have hnorm : Tendsto (fun x : ℝ ↦ ‖(1 / π * Real.log ((x - 0) / (x - 1))) • (1 : ℂ) -
      (1 / π * Real.log ((x - 2) / (x - 3))) • (1 : ℂ)‖) (𝓝[Ioo 1 2] 1) atTop := by
    simp only [← sub_smul, norm_smul, norm_one, mul_one, Real.norm_eq_abs, ← mul_sub,
      sub_eq_add_neg (Real.log _)]
    exact tendsto_abs_atTop_atTop.comp (((Real.tendsto_log_atTop.comp hratio).atTop_add
      hlog₂.neg).const_mul_atTop (by positivity))
  intro h
  refine not_memLp_top_of_tendsto_norm_nhdsWithin_atTop isOpen_Ioo
    (by rw [closure_Ioo (by norm_num)]; norm_num) hnorm <|
      (h.mono_measure Measure.restrict_le_self).ae_eq ?_
  filter_upwards [ae_restrict_of_ae
      ((ae_rieszTransform_indicatorConstLp_eq_log_smul (1 : ℝ) zero_le_one (1 : ℂ)).and
        ((ae_rieszTransform_indicatorConstLp_eq_log_smul (1 : ℝ) (by norm_num : (2 : ℝ) ≤ 3)
          (1 : ℂ)).and (Lp.coeFn_sub (rieszTransform ℂ (1 : ℝ) indicatorIcc₂)
            (rieszTransform ℂ (1 : ℝ) indicatorIcc₂₃)))),
    ae_restrict_mem measurableSet_Ioo] with x ⟨hx₁, hx₂, hxsub⟩ hx
  rw [hxsub, Pi.sub_apply, hx₁ fun h ↦ hx.1.not_ge h.2, hx₂ fun h ↦ hx.2.not_ge h.1]

/-- **`W^{1,∞}(ℝ)` is not contained in `H^{1,∞}(ℝ)`.** There is a real bounded function `u` on
`ℝ` that agrees almost everywhere with an element of the weak-derivative Sobolev space
`W^{1,∞}(ℝ)` but whose complexification does not lie in Mathlib's Bessel-potential space
`H^{1,∞}(ℝ)`. So Calderón's identification
`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq` of the two scales for `1 < p < ∞`
fails at `p = ∞` in this direction as well. -/
theorem exists_wkp_value_ae_eq_and_not_memSobolev_one_top :
    ∃ u : Lp ℝ ∞ (volume : Measure ℝ),
      (∃ w : Wkp volume ⊤ ∞ 1, (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] u) ∧
        ¬ MemSobolev 1 ∞ (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) := by
  have hvol : (volume : Measure ℝ).restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) = volume := by
    simp
  have hLip : LocallyLipschitzOn ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) trapezoid :=
    locallyLipschitz_trapezoid.locallyLipschitzOn
  have hu : MemLp trapezoid ∞ volume :=
    memLp_top_of_bound locallyLipschitz_trapezoid.continuous.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_trapezoid_le x)
  have hd : MemLp trapezoidDeriv ∞ volume :=
    memLp_top_of_bound measurable_trapezoidDeriv.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_trapezoidDeriv_le x)
  refine ⟨hu.toLp trapezoid, ?_, fun hJ ↦ ?_⟩
  · -- The trapezoid is Lipschitz, so its almost-everywhere derivative is its weak derivative.
    have hF : HasWeakFDerivOn volume ⊤ trapezoid fun x ↦ innerSL ℝ (trapezoidDeriv x) :=
      hLip.hasWeakFDerivOn (ae_hasDerivAt_trapezoid.mono fun x hx _ ↦ by
        convert hx.hasFDerivAt using 1
        ext
        simp)
    have hu' : MemLp trapezoid ∞ (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) := by
      rwa [hvol]
    have hd' : MemLp trapezoidDeriv ∞
        (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) := by
      rwa [hvol]
    let w : Wkp volume ⊤ ∞ 1 := W1p.mk (hu'.toLp trapezoid) (hd'.toLp trapezoidDeriv)
      ((hF.congr_ae hu'.coeFn_toLp.symm).congr_ae_deriv
        (hd'.coeFn_toLp.mono fun _ hx ↦ congrArg _ hx.symm))
    refine ⟨w, ?_⟩
    rw [Wkp.value_one, W1p.value_mk]
    have h₁ : (hu'.toLp trapezoid : ℝ → ℝ) =ᵐ[volume] trapezoid :=
      (ae_restrict_iff' (TopologicalSpace.Opens.isOpen ⊤).measurableSet).1 hu'.coeFn_toLp |>.mono
        fun _ hx ↦ hx trivial
    exact h₁.trans hu.coeFn_toLp.symm
  · -- Its weak derivative `1_{[0, 1]} - 1_{[2, 3]}` has an unbounded Hilbert transform.
    have hweak : HasWeakLineDerivOn volume ⊤ (hu.toLp trapezoid) trapezoidDeriv₂ 1 := by
      refine ((hLip.hasWeakLineDerivOn (u' := trapezoidDeriv)
        (ae_hasDerivAt_trapezoid.mono fun x hx _ ↦ ?_)).congr_ae ?_).congr_ae_deriv ?_
      · simpa using hx.hasFDerivAt.hasLineDerivAt 1
      · rw [hvol]
        exact hu.coeFn_toLp.symm
      · rw [hvol]
        exact trapezoidDeriv₂_ae_eq.symm
    exact not_memLp_top_rieszTransform_trapezoidDeriv₂
      ((memSobolev_one_top_iff_memLp_rieszTransform hweak).1 hJ)

end TauCeti

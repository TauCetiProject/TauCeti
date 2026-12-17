/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import Mathlib.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.L2Multiplier.IntegrableSymbol
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Inner
import TauCeti.Analysis.SpecialFunctions.Log.DivSub
import TauCeti.Analysis.Sobolev.BesselPotential.Distribution
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.RCLike

/-!
# The Bessel-potential and weak-derivative scales differ at `p = 1`

For `1 < p < ∞` and every natural order `k`, Calderón's theorem
(`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`) identifies the real functions in
Mathlib's Bessel-potential space `H^{k,p}(ℝⁿ)` with the values of the weak-derivative Sobolev space
`W^{k,p}(ℝⁿ)`. This file shows that the identification fails at `p = 1` in both directions, already
on the line and at order one.

* There is a real integrable function on `ℝ` lying in `H^{1,1}(ℝ)` that agrees almost everywhere
  with no element of `W^{1,1}(ℝ)` (`TauCeti.exists_memSobolev_one_one_and_not_exists_wkp_value_eq`).
  So `H^{1,1}(ℝ)` is not contained in `W^{1,1}(ℝ)`.
* There is a real integrable function on `ℝ` that agrees almost everywhere with an element of
  `W^{1,1}(ℝ)` but does not lie in `H^{1,1}(ℝ)`
  (`TauCeti.exists_wkp_value_ae_eq_and_not_memSobolev_one_one`). So `W^{1,1}(ℝ)` is not contained
  in `H^{1,1}(ℝ)`.

Bessel-potential spaces therefore cannot replace weak-derivative ones as the domain theory at this
endpoint.

Neither witness is explicit; both arguments are by contradiction. Let `J = (1 - (2π)⁻² Δ)^{1/2}` be
the Bessel potential of order one, so that `J^{-1}` maps `L¹` onto `H^{1,1}`, and the distributional
derivative of `J^{-1} g` is `2πi T g`, where `T` is the Fourier multiplier with the bounded smooth
symbol `ξ (1 + ξ²)^{-1/2}`.

* If every real function of `H^{1,1}(ℝ)` were the value of an element of `W^{1,1}(ℝ)`, then for
  every real `g ∈ L¹`, and so by linearity for every complex `g ∈ L¹`, the distribution `T g` would
  be an `L¹` function. The closed graph theorem, in the form of `BesselPotentialSpace.mapCLM` on
  `H^{0,1} = L¹`, would then give `‖T g‖₁ ≤ C ‖g‖₁`. Real functions
  suffice because `J^{-1}` commutes with complex conjugation
  (`TemperedDistribution.besselPotential_conjPostcompCLM`).
* On `L¹ ∩ L²` this distribution is the `L²` multiplier with the same symbol
  (`MeasureTheory.Lp.fourierMultiplierCLM_toTemperedDistribution_eq`), and the dilated symbols
  `c ξ (1 + c² ξ²)^{-1/2}` tend to `sign ξ` as `c → ∞`
  (`TauCeti.tendsto_inner_smul_mul_one_add_norm_sq_rpow_neg_half_sign`). So the bound would pass
  to the multiplier with symbol `sign ξ`, which is `i` times the Hilbert transform; but the Hilbert
  transform is not bounded on `L¹`
  (`TauCeti.not_exists_eLpNorm_one_fourierMultiplierCLM_le_of_tendsto_sign`).

Since the symbol of `T` is smooth, only its behaviour at high frequencies, where it agrees with
that of `i H` asymptotically, enters the argument, and no explicit function is exhibited.

For the converse, let `u ∈ W^{1,1}(ℝ)` have weak derivative `g ∈ L¹ ∩ L²`. On the line
`J u = J^{-1} (u - (2π)⁻² ∂ g) = J^{-1} u - (i / 2π) T g`, and `J^{-1} u ∈ L¹`, so `u ∈ H^{1,1}`
forces `T g ∈ L¹`.

* If every real function of `W^{1,1}(ℝ)` were in `H^{1,1}(ℝ)`, the inclusion would be bounded by
  the closed graph theorem (`BesselPotentialSpace.continuous_of_continuous_toDistr`), and so
  `‖T g‖₁ ≤ C ‖u‖_{W^{1,1}}`.
* The symbol of `T` differs from `sign ξ` by an integrable function
  (`TauCeti.integrable_inner_mul_one_add_norm_sq_rpow_neg_half_sub_mul_sign`), so
  `T g = i H g + S g` with `‖S g‖_∞ ≤ C' ‖g‖₁`
  (`MeasureTheory.Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_one`).
* Test this on the trapezoids `u_ε` that rise with slope `ε⁻¹` on `[-ε, 0]`, equal `1` on `[0, 1]`
  and fall with slope `-1` on `[1, 2]`. Their `W^{1,1}` norms and the `L¹` norms of their
  derivatives `g_ε = ε⁻¹ 1_{[-ε, 0]} - 1_{[1, 2]}` stay bounded, but on `(0, 1)` the Hilbert
  transform `H g_ε (x) = π⁻¹ (ε⁻¹ log ((x + ε) / x) - log ((x - 1) / (x - 2)))`
  (`TauCeti.ae_rieszTransform_indicatorConstLp_eq_log_smul`) is at least `π⁻¹ (x + ε)⁻¹`, whose
  integral `π⁻¹ log ((1 + ε) / ε)` is unbounded as `ε → 0`.

## References

* A.-P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49 (the identification for `1 < p < ∞`).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3
  (the identification for `1 < p < ∞`), and Chapter II, §1 (the Hilbert transform).
-/

public section

noncomputable section

open MeasureTheory Set TemperedDistribution Complex Filter Topology
open scoped ENNReal NNReal Real LineDeriv Laplacian SchwartzMap BesselPotentialSpace

namespace TauCeti

/-! ### `W^{1,1}` regularity of `H^{1,1}` would make `T` bounded on `L¹` -/

/-- The symbol `ξ (1 + ξ²)^{-1/2}` of `T`, read as a complex function on the line. -/
private abbrev besselDerivSymbol : ℝ → ℂ :=
  fun ξ ↦ ((inner ℝ ξ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)

/-- The hypothesis that every real function of `H^{1,1}(ℝ)` is the value of an element of
`W^{1,1}(ℝ)`, under which this file derives a contradiction. -/
private abbrev HOneOneSubsetWOneOne : Prop :=
  ∀ u : Lp ℝ 1 (volume : Measure ℝ),
    MemSobolev 1 1 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) →
      ∃ w : Wkp volume ⊤ 1 1, (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] u

/-- If every real `H^{1,1}` function is `W^{1,1}`, then `T` maps the complexification of every real
`L¹` function to an `L¹` function: `J^{-1} g` is real, so it has a weak derivative in `L¹`, which is
its distributional derivative `2πi T g`. -/
private theorem exists_fourierMultiplierCLM_ofReal_eq (h : HOneOneSubsetWOneOne)
    (g : Lp ℝ 1 (volume : Measure ℝ)) :
    ∃ v : Lp ℂ 1 (volume : Measure ℝ),
      fourierMultiplierCLM ℂ besselDerivSymbol (Complex.ofRealCLM.compLp g : 𝓢'(ℝ, ℂ)) = v := by
  set G := Complex.ofRealCLM.compLp g
  -- `J^{-1} G` is an `L¹` function, real because `J^{-1}` commutes with conjugation.
  obtain ⟨v, hv, -, -⟩ := exists_besselPotential_neg_eq_and_norm_le_norm one_pos G
  set L : ℂ →L⋆[ℂ] ℂ := (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  have hG : conjPostcompCLM L (G : 𝓢'(ℝ, ℂ)) = G := by
    refine (conjPostcompCLM_toTemperedDistribution_eq_self_iff L G).2 ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp g] with x hx
    simp [L, G, hx]
  have hreal : ∀ᵐ x ∂volume, L (v x) = v x :=
    (conjPostcompCLM_toTemperedDistribution_eq_self_iff L v).1 <| by
      rw [← hv, ← besselPotential_conjPostcompCLM, hG]
  set u := Complex.reCLM.compLp v
  have hu : (Complex.ofRealCLM.compLp u : 𝓢'(ℝ, ℂ)) = besselPotential ℝ ℂ (-1) G := by
    refine hv ▸ congrArg _ (Lp.ext ?_)
    filter_upwards [Complex.ofRealCLM.coeFn_compLp u, Complex.reCLM.coeFn_compLp v, hreal]
      with x h₁ h₂ h₃
    rw [h₁, Complex.ofRealCLM_apply, h₂, Complex.reCLM_apply]
    exact Complex.conj_eq_iff_re.1 h₃
  -- A weak derivative `d ∈ L¹` of `u` is its distributional derivative.
  obtain ⟨w, hw⟩ := h u ⟨G, by rw [hu]; simp⟩
  obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value 0 w (1 : ℝ)
  have hvol : (volume : Measure ℝ).restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) = volume := by
    simp
  set d' : Lp ℝ 1 (volume : Measure ℝ) := castLpₗᵢ (𝕜 := ℝ) hvol (Wkp.value 0 d)
  have hd' : HasWeakLineDerivOn volume ⊤ u d' 1 :=
    (hd.congr_ae (ae_restrict_of_ae hw)).congr_ae_deriv
      (.of_forall fun x ↦ (coeFn_castLpₗᵢ hvol _ x).symm)
  have hD := (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq u d' 1).1 hd'
  rw [hu, lineDerivOp_besselPotential, besselPotential_neg_one_lineDerivOp_eq] at hD
  -- So `T G = (2πi)⁻¹ d'`.
  refine ⟨(2 * π * Complex.I)⁻¹ • Complex.ofRealCLM.compLp d', ?_⟩
  rw [Lp.toTemperedDistribution_smul, ← hD, smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]

/-- If every real `H^{1,1}` function is `W^{1,1}`, then `T` maps every complex `L¹` function to an
`L¹` function, by linearity from its real and imaginary parts. -/
private theorem exists_fourierMultiplierCLM_eq (h : HOneOneSubsetWOneOne)
    (g : Lp ℂ 1 (volume : Measure ℝ)) :
    ∃ v : Lp ℂ 1 (volume : Measure ℝ),
      fourierMultiplierCLM ℂ besselDerivSymbol (g : 𝓢'(ℝ, ℂ)) = v := by
  obtain ⟨v₁, hv₁⟩ := exists_fourierMultiplierCLM_ofReal_eq h (Complex.reCLM.compLp g)
  obtain ⟨v₂, hv₂⟩ := exists_fourierMultiplierCLM_ofReal_eq h (Complex.imCLM.compLp g)
  have hg : (g : 𝓢'(ℝ, ℂ)) =
      (Complex.ofRealCLM.compLp (Complex.reCLM.compLp g) : 𝓢'(ℝ, ℂ)) +
        Complex.I • (Complex.ofRealCLM.compLp (Complex.imCLM.compLp g) : 𝓢'(ℝ, ℂ)) := by
    rw [← Lp.toTemperedDistribution_smul, ← Lp.toTemperedDistribution_add]
    exact congrArg _ (Lp.ofRealCLM_compLp_reCLM_add_I_smul_ofRealCLM_compLp_imCLM g).symm
  exact ⟨v₁ + Complex.I • v₂, by
    rw [hg, map_add, map_smul, hv₁, hv₂, Lp.toTemperedDistribution_add,
      Lp.toTemperedDistribution_smul]⟩

/-- If every real `H^{1,1}` function is `W^{1,1}`, the `L²` multiplier with symbol
`ξ (1 + ξ²)^{-1/2}` is bounded in the `L¹` norm: by the closed graph theorem, `T` is bounded on
`H^{0,1} = L¹`, and on `L¹ ∩ L²` it agrees with the `L²` multiplier. -/
private theorem exists_eLpNorm_one_fourierMultiplierCLM_le (h : HOneOneSubsetWOneOne)
    (hσ : MemLp besselDerivSymbol ∞ volume) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (Lp.fourierMultiplierCLM ℂ (hσ.toLp _) f) 1 volume ≤ C * eLpNorm f 1 volume := by
  have hA : ∀ u : H^{0, 1}(ℝ, ℂ),
      MemSobolev 0 1 (fourierMultiplierCLM ℂ besselDerivSymbol u.toDistr) := by
    intro u
    rw [← BesselPotentialSpace.toTemperedDistribution_toLp_zero u]
    exact memSobolev_zero_iff.2 (exists_fourierMultiplierCLM_eq h u.toLp)
  set A := BesselPotentialSpace.mapCLM (fourierMultiplierCLM ℂ besselDerivSymbol) hA
  refine ⟨‖A‖₊ + 1, fun f ↦ ?_⟩
  by_cases hf : MemLp f 1 volume
  swap
  · have hf' : eLpNorm f 1 volume = ∞ :=
      not_lt_top_iff.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).not.1 hf)
    rw [hf', ENNReal.mul_top (by positivity)]
    exact le_top
  set g := hf.toLp f
  set ug : H^{0, 1}(ℝ, ℂ) := BesselPotentialSpace.ofLp 0 g
  -- The `L²` multiplier of `f` is the `L¹` function `(A ug).toLp`.
  have hTf : ⇑(Lp.fourierMultiplierCLM ℂ (hσ.toLp _) f) =ᵐ[volume] (A ug).toLp := by
    refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ?_
    rw [← Lp.fourierMultiplierCLM_toTemperedDistribution_eq (F := ℂ) (hg := by fun_prop)
        (hg' := hσ) (f := f),
      BesselPotentialSpace.toTemperedDistribution_toLp_zero]
    simp [A, ug, g, Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hf.coeFn_toLp]
  -- The `L¹` norms of `A ug` and `ug` are those of `T f` and `f`.
  have hTnorm : eLpNorm (Lp.fourierMultiplierCLM ℂ (hσ.toLp _) f) 1 volume = ‖A ug‖ₑ := by
    rw [eLpNorm_congr_ae hTf, ← Lp.eNorm_def, BesselPotentialSpace.enorm_toLp_eq]
  have hnorm : ‖ug‖ₑ = eLpNorm f 1 volume := by
    rw [← BesselPotentialSpace.enorm_toLp_eq, BesselPotentialSpace.toLp_ofLp, Lp.eNorm_def,
      eLpNorm_congr_ae hf.coeFn_toLp]
  rw [hTnorm, ← hnorm]
  calc ‖A ug‖ₑ ≤ ‖A‖ₑ * ‖ug‖ₑ := A.le_opENorm ug
    _ ≤ (‖A‖₊ + 1 : ℝ≥0) * ‖ug‖ₑ := by
        gcongr
        exact_mod_cast le_self_add

/-! ### `H^{1,1}(ℝ)` is not contained in `W^{1,1}(ℝ)` -/

/-- **`H^{1,1}(ℝ)` is not contained in `W^{1,1}(ℝ)`.** There is a real integrable function `u` on
`ℝ` whose complexification lies in Mathlib's Bessel-potential space `H^{1,1}(ℝ)` but which agrees
almost everywhere with no element of the weak-derivative Sobolev space `W^{1,1}(ℝ)`. So Calderón's
identification `MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq` of the two scales
for `1 < p < ∞` fails at `p = 1`. -/
theorem exists_memSobolev_one_one_and_not_exists_wkp_value_eq :
    ∃ u : Lp ℝ 1 (volume : Measure ℝ),
      MemSobolev 1 1 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) ∧
        ¬ ∃ w : Wkp volume ⊤ 1 1, (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] u := by
  by_contra! h
  have hσ : MemLp besselDerivSymbol ∞ volume :=
    (memLp_top_inner_mul_one_add_norm_sq_rpow_neg_half (1 : ℝ) volume).ofReal
  refine not_exists_eLpNorm_one_fourierMultiplierCLM_le_of_tendsto_sign (F := ℂ)
    hσ.coeFn_toLp (c := fun n ↦ (n : ℝ) + 1) (fun n ↦ by positivity) (ae_of_all _ fun ξ ↦ ?_)
    (exists_eLpNorm_one_fourierMultiplierCLM_le h hσ)
  -- The dilated symbols `c ξ (1 + c² ξ²)^{-1/2}` tend to `sign ξ` as `c → ∞`.
  simpa only [besselDerivSymbol, one_mul, Function.comp_def] using
    (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_inner_smul_mul_one_add_norm_sq_rpow_neg_half_sign
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop) 1 ξ)

/-! ### `W^{1,1}(ℝ)` is not contained in `H^{1,1}(ℝ)` -/

private theorem volume_restrict_top :
    (volume : Measure ℝ).restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) = volume := by
  simp

/-- The symbol `ξ (1 + ξ²)^{-1/2}` of `T` is essentially bounded. -/
private theorem memLp_top_besselDerivSymbol : MemLp besselDerivSymbol ∞ volume :=
  (memLp_top_inner_mul_one_add_norm_sq_rpow_neg_half (1 : ℝ) volume).ofReal

/-- The difference `ξ (1 + ξ²)^{-1/2} - sign ξ` between the symbol of `T` and the symbol `sign ξ`
of `i H`. -/
private abbrev besselDerivSymbolSubSign : ℝ → ℂ :=
  fun ξ ↦ ((inner ℝ ξ (1 : ℝ) * (1 + ‖ξ‖ ^ 2) ^ (-1 / 2 : ℝ) - 1 * Real.sign ξ : ℝ) : ℂ)

private theorem memLp_one_besselDerivSymbolSubSign : MemLp besselDerivSymbolSubSign 1 volume :=
  memLp_one_iff_integrable.2
    (integrable_inner_mul_one_add_norm_sq_rpow_neg_half_sub_mul_sign 1).ofReal

private theorem memLp_top_besselDerivSymbolSubSign : MemLp besselDerivSymbolSubSign ∞ volume :=
  memLp_top_of_bound memLp_one_besselDerivSymbolSubSign.aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (abs_inner_mul_one_add_norm_sq_rpow_neg_half_sub_mul_sign_le 1 ξ).trans ?_
      rw [abs_one, one_mul]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ξ]))

/-- On `L²`, `T` is `i H` plus the multiplier with the integrable symbol
`besselDerivSymbolSubSign`. -/
private theorem fourierMultiplierCLM_besselDerivSymbol_eq (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _) f =
      Complex.I • rieszTransform ℂ (1 : ℝ) f +
        Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbolSubSign.toLp _) f := by
  have hσ : memLp_top_besselDerivSymbol.toLp _ =
      Complex.I • rieszSymbolLp (1 : ℝ) + memLp_top_besselDerivSymbolSubSign.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [memLp_top_besselDerivSymbol.coeFn_toLp,
      Lp.coeFn_add (Complex.I • rieszSymbolLp 1) (memLp_top_besselDerivSymbolSubSign.toLp _),
      Lp.coeFn_smul Complex.I (rieszSymbolLp (1 : ℝ)), coeFn_rieszSymbolLp (1 : ℝ),
      memLp_top_besselDerivSymbolSubSign.coeFn_toLp] with ξ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅]
    simp only [besselDerivSymbol, besselDerivSymbolSubSign, rieszSymbol_real, smul_eq_mul]
    push_cast
    linear_combination (Real.sign ξ : ℂ) * Complex.I_sq
  rw [hσ, Lp.fourierMultiplierCLM_add, Lp.fourierMultiplierCLM_smul, rieszTransform_def,
    add_apply, smul_apply]

/-- The hypothesis that every real function of `W^{1,1}(ℝ)` lies in `H^{1,1}(ℝ)`, under which this
section derives a contradiction. -/
private abbrev WOneOneSubsetHOneOne : Prop :=
  ∀ u : Lp ℝ 1 (volume : Measure ℝ),
    (∃ w : Wkp volume ⊤ 1 1, (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] u) →
      MemSobolev 1 1 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u))

/-- The value of `w ∈ W^{1,1}(ℝ)` as an element of `L¹(ℝ)`. -/
private abbrev valueLp (w : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1) :
    Lp ℝ 1 (volume : Measure ℝ) :=
  castLpₗᵢ (𝕜 := ℝ) volume_restrict_top (W1p.value w)

/-- The complexified value of `w ∈ W^{1,1}(ℝ)` as a tempered distribution, a continuous real-linear
function of `w`. -/
private def valueDistrCLM : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1 →L[ℝ] 𝓢'(ℝ, ℂ) :=
  ((Lp.toTemperedDistributionCLM ℂ volume 1).restrictScalars ℝ).comp
    ((Complex.ofRealCLM.compLpL 1 volume).comp
      ((castLpₗᵢ (𝕜 := ℝ) volume_restrict_top).toContinuousLinearEquiv.toContinuousLinearMap.comp
        W1p.value))

private theorem valueDistrCLM_apply (w : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1) :
    valueDistrCLM w = Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (valueLp w)) :=
  (rfl)

/-- If every real `W^{1,1}` function is `H^{1,1}`, then `J u ∈ L¹` for `u ∈ W^{1,1}(ℝ)`, with
`‖J u‖₁ ≤ C ‖u‖_{W^{1,1}}`: the inclusion `W^{1,1}(ℝ) → H^{1,1}(ℝ)` is bounded by the closed graph
theorem. -/
private theorem exists_besselPotential_valueDistrCLM_eq_and_norm_le (h : WOneOneSubsetHOneOne) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1,
      ∃ f : Lp ℂ 1 (volume : Measure ℝ),
        besselPotential ℝ ℂ 1 (valueDistrCLM w) = f ∧ ‖f‖ ≤ C * ‖w‖ := by
  have hS (w : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1) :
      MemSobolev 1 1 (valueDistrCLM w) :=
    valueDistrCLM_apply w ▸ h (valueLp w) ⟨w, by
      rw [Wkp.value_one (p := 1) (Omega := ⊤) w]
      exact .of_forall fun x ↦ (coeFn_castLpₗᵢ _ _ x).symm⟩
  let L : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1 →ₗ[ℝ] H^{1, 1}(ℝ, ℂ) :=
    { toFun w := (hS w).toBesselPotentialSpace
      map_add' w w' := BesselPotentialSpace.ext (by simp)
      map_smul' c w := BesselPotentialSpace.ext (by simp) }
  have hL : Continuous L := BesselPotentialSpace.continuous_of_continuous_toDistr L
    (valueDistrCLM.continuous.congr fun w ↦ by simp [L])
  let Lc : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1 →L[ℝ] H^{1, 1}(ℝ, ℂ) := ⟨L, hL⟩
  refine ⟨‖Lc‖, Lc.opNorm_nonneg, fun w ↦ ⟨(L w).toLp, ?_, ?_⟩⟩
  · -- `valueDistrCLM w = (L w).toDistr = J^{-1} (L w).toLp`.
    have hLw : (L w).toDistr = valueDistrCLM w := MemSobolev.toBesselPotentialSpace_toDistr (hS w)
    rw [← hLw, ← BesselPotentialSpace.besselPotential_neg_toLp_eq,
      besselPotential_besselPotential_apply]
    norm_num [besselPotential_zero]
  · rw [BesselPotentialSpace.norm_toLp_eq]
    exact Lc.le_opNorm w

/-- **`T g` through Bessel potentials.** Let `g ∈ L²` be the weak derivative of
`w ∈ W^{1,1}(ℝ)`, and let `J u = f` and `J^{-1} u = b` for the value `u` of `w` and some
`f, b ∈ L¹`. Then `T g = -2πi (b - f)`: on the line `J u = J^{-1} (u - (2π)⁻² ∂ g)`, and
`J^{-1} ∂ g = 2πi T g`. -/
private theorem toTemperedDistribution_fourierMultiplierCLM_eq
    {w : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1} {g : Lp ℝ 2 (volume : Measure ℝ)}
    (hg : HasWeakLineDerivOn volume ⊤ (valueLp w) g 1) {f b : Lp ℂ 1 (volume : Measure ℝ)}
    (hf : besselPotential ℝ ℂ 1 (valueDistrCLM w) = f)
    (hb : besselPotential ℝ ℂ (-1) (valueDistrCLM w) = b) :
    (Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _)
        (Complex.ofRealCLM.compLp g) : 𝓢'(ℝ, ℂ)) =
      ((-(2 * π * Complex.I)) • (b - f) : Lp ℂ 1 volume) := by
  set G := Complex.ofRealCLM.compLp g
  set U := valueDistrCLM w
  set T := Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _) G
  have hD : ∂_{(1 : ℝ)} U = (G : 𝓢'(ℝ, ℂ)) :=
    (hasWeakLineDerivOn_iff_lineDerivOp_toTemperedDistribution_ofReal_eq (valueLp w) g 1).1 hg
  -- On the line `Δ = ∂²`, so `J U = J^{-1} (U - (2π)⁻² ∂ G) = b - (2π)⁻² (2πi) T`.
  have hΔ : Δ U = ∂_{(1 : ℝ)} (G : 𝓢'(ℝ, ℂ)) := by
    simp [laplacian_eq_sum (OrthonormalBasis.singleton (Fin 1) ℝ), hD]
  have hJ : besselPotential ℝ ℂ 1 U = besselPotential ℝ ℂ (-1) (besselPotential ℝ ℂ 2 U) := by
    rw [besselPotential_besselPotential_apply]
    norm_num
  have hT : besselPotential ℝ ℂ (-1) (∂_{(1 : ℝ)} (G : 𝓢'(ℝ, ℂ))) =
      (2 * π * Complex.I) • (T : 𝓢'(ℝ, ℂ)) := by
    rw [besselPotential_neg_one_lineDerivOp_eq,
      Lp.fourierMultiplierCLM_toTemperedDistribution_eq (F := ℂ) (g := besselDerivSymbol)
        (hg := by fun_prop) (hg' := memLp_top_besselDerivSymbol) (f := G)]
  have hf' : (f : 𝓢'(ℝ, ℂ)) = (b : 𝓢'(ℝ, ℂ)) -
      ((2 * π) ^ 2)⁻¹ • (2 * π * Complex.I) • (T : 𝓢'(ℝ, ℂ)) := by
    rw [← hf, hJ, besselPotential_two_eq_sub_laplacian, map_sub, hb, hΔ,
      ContinuousLinearMap.map_smul_of_tower, hT]
  -- Solve for `T`, using `-(2πi) (2π)⁻² (2πi) = 1`.
  have hc : -(2 * π * Complex.I) * ((((2 * π) ^ 2)⁻¹ : ℝ) : ℂ) * (2 * π * Complex.I) = 1 := by
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  rw [Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_sub, hf', sub_sub_cancel,
    ← Complex.coe_smul, smul_smul, smul_smul, hc, one_smul]

/-- If every real `W^{1,1}` function is `H^{1,1}`, then `T` is bounded in the `L¹` norm on the
derivatives of `W^{1,1}(ℝ)` functions: `‖T g‖₁ ≤ C ‖u‖_{W^{1,1}}` when `g ∈ L²` is the weak
derivative of `u`, since `T g` is a combination of the `L¹` functions `J u` and `J^{-1} u`. -/
private theorem exists_eLpNorm_one_fourierMultiplierCLM_le_of_hasWeakLineDerivOn
    (h : WOneOneSubsetHOneOne) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1)
      (g : Lp ℝ 2 (volume : Measure ℝ)), HasWeakLineDerivOn volume ⊤ (valueLp w) g 1 →
      eLpNorm (Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _)
        (Complex.ofRealCLM.compLp g)) 1 volume ≤ ENNReal.ofReal (C * ‖w‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_besselPotential_valueDistrCLM_eq_and_norm_le h
  refine ⟨2 * π * (1 + C), by positivity, fun w g hg ↦ ?_⟩
  obtain ⟨f, hf, hfC⟩ := hC w
  obtain ⟨b, hb, -, hbu⟩ := exists_besselPotential_neg_eq_and_norm_le_norm one_pos
    (Complex.ofRealCLM.compLp (valueLp w))
  rw [eLpNorm_congr_ae (Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1
      (toTemperedDistribution_fourierMultiplierCLM_eq hg hf hb)),
    ← Lp.eNorm_def, ← ofReal_norm]
  gcongr
  -- `‖-2πi (b - f)‖₁ ≤ 2π (‖u‖₁ + C ‖w‖) ≤ 2π (1 + C) ‖w‖`.
  have hu : ‖Complex.ofRealCLM.compLp (valueLp w)‖ ≤ ‖w‖ :=
    calc ‖Complex.ofRealCLM.compLp (valueLp w)‖ ≤ ‖Complex.ofRealCLM‖ * ‖valueLp w‖ :=
          Complex.ofRealCLM.norm_compLp_le _
      _ = ‖W1p.value w‖ := by rw [Complex.ofRealCLM_norm, one_mul, LinearIsometryEquiv.norm_map]
      _ ≤ ‖w‖ := W1p.norm_value_le w
  have h2π : ‖-(2 * π * Complex.I)‖ = 2 * π := by
    simp [Complex.norm_real, abs_of_pos Real.pi_pos]
  rw [norm_smul, h2π]
  have := norm_sub_le b f
  have : 0 ≤ 2 * π := by positivity
  nlinarith

/-! ### The test functions: trapezoids with a steep ramp -/

/-- The trapezoid that rises with slope `ε⁻¹` on `[-ε, 0]`, equals `1` on `[0, 1]`, falls with
slope `-1` on `[1, 2]` and vanishes outside `[-ε, 2]`. -/
private def rampTrapezoid (ε x : ℝ) : ℝ := max 0 (min ((x + ε) / ε) 1) - max 0 (min (x - 1) 1)

/-- The derivative `ε⁻¹ 1_{[-ε, 0]} - 1_{[1, 2]}` of `rampTrapezoid ε`. -/
private def rampTrapezoidDeriv (ε x : ℝ) : ℝ :=
  (Icc (-ε) 0).indicator (fun _ ↦ ε⁻¹) x - (Icc (1 : ℝ) 2).indicator (fun _ ↦ 1) x

private theorem lipschitzWith_rampTrapezoid {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹ + 1) (rampTrapezoid ε) := by
  have hA : LipschitzWith (Real.toNNReal ε⁻¹) fun x : ℝ ↦ (x + ε) / ε :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.2 hε.le), ← sub_div,
        add_sub_add_right_eq_sub, abs_div, abs_of_pos hε, div_eq_inv_mul]
  convert (hA.min_const 1 |>.const_max 0).sub
    ((LipschitzWith.id.sub (LipschitzWith.const 1)).min_const 1 |>.const_max 0) using 1
  · norm_num
  · rfl

/-- For `ε ≤ 1`, `rampTrapezoid ε` takes values in `[0, 1]` and vanishes outside `[-1, 2]`. -/
private theorem abs_rampTrapezoid_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (x : ℝ) :
    |rampTrapezoid ε x| ≤ (Icc (-1 : ℝ) 2).indicator (fun _ ↦ 1) x := by
  unfold rampTrapezoid
  by_cases hx : x ∈ Icc (-1 : ℝ) 2
  · rw [indicator_of_mem hx, abs_le]
    constructor <;>
    linarith [le_max_left 0 (min ((x + ε) / ε) 1), le_max_left 0 (min (x - 1) 1),
      max_le (zero_le_one' ℝ) (min_le_right ((x + ε) / ε) 1),
      max_le (zero_le_one' ℝ) (min_le_right (x - 1) 1),
      max_le_max_left 0 (min_le_min_right 1 (by linarith [hx.2] : x - 1 ≤ 1))]
  · rw [indicator_of_notMem hx]
    rcases not_and_or.1 hx with h | h
    · have h' : (x + ε) / ε < 0 := div_neg_of_neg_of_pos (by linarith) hε
      rw [max_eq_left (by linarith [min_le_left ((x + ε) / ε) 1]),
        max_eq_left (by linarith [min_le_left (x - 1) 1])]
      simp
    · rw [min_eq_right ((one_le_div hε).2 (by linarith)), min_eq_right (by linarith)]
      simp

/-- Away from its corners `rampTrapezoid ε` is differentiable, with derivative
`rampTrapezoidDeriv ε`: it is affine near every other point. -/
private theorem hasDerivAt_rampTrapezoid {ε : ℝ} (hε : 0 < ε) {x : ℝ}
    (hx : x ∉ ({-ε, 0, 1, 2} : Set ℝ)) :
    HasDerivAt (rampTrapezoid ε) (rampTrapezoidDeriv ε x) x := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨h0, h1, h2, h3⟩ := hx
  -- On each of the five open intervals cut out by the corners, the trapezoid is affine.
  have key : ∀ {a b c d : ℝ}, a < x → x < b → (∀ y ∈ Ioo a b, rampTrapezoid ε y = c * y + d) →
      rampTrapezoidDeriv ε x = c → HasDerivAt (rampTrapezoid ε) (rampTrapezoidDeriv ε x) x :=
    fun {a b c d} hax hxb hy hc ↦ by
      have h := ((hasDerivAt_id x).const_mul c).add_const d
      rw [mul_one] at h
      rw [hc]
      exact h.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hax hxb) fun y hy' ↦ by simp only [hy y hy', id])
  -- The ramp `(y + ε) / ε` is negative left of `-ε`, in `(0, 1)` on `(-ε, 0)` and above `1`
  -- right of `0`; the remaining `min`, `max` and indicators split into linear cases.
  have hneg {y : ℝ} (hy : y < -ε) : (y + ε) / ε < 0 := div_neg_of_neg_of_pos (by linarith) hε
  have hpos {y : ℝ} (hy : -ε < y) : 0 < (y + ε) / ε := div_pos (by linarith) hε
  have hlt {y : ℝ} (hy : y < 0) : (y + ε) / ε < 1 := (div_lt_one hε).2 (by linarith)
  have hgt {y : ℝ} (hy : 0 < y) : 1 < (y + ε) / ε := (one_lt_div hε).2 (by linarith)
  rcases lt_or_gt_of_ne h0 with hx0 | hx0
  · refine key (a := x - 1) (b := -ε) (c := 0) (d := 0) (by linarith) hx0 (fun y hy ↦ ?_) ?_
    · have := hneg hy.2
      grind [rampTrapezoid]
    · grind [rampTrapezoidDeriv, indicator_apply]
  rcases lt_or_gt_of_ne h1 with hx1 | hx1
  · refine key (a := -ε) (b := 0) (c := ε⁻¹) (d := 1) hx0 hx1 (fun y hy ↦ ?_) ?_
    · have h₁ := hpos hy.1
      have h₂ := hlt hy.2
      rw [rampTrapezoid, min_eq_left h₂.le, max_eq_right h₁.le,
        min_eq_left (by linarith [hy.2]), max_eq_left (by linarith [hy.2])]
      field_simp
      ring
    · grind [rampTrapezoidDeriv, indicator_apply]
  rcases lt_or_gt_of_ne h2 with hx2 | hx2
  · refine key (a := 0) (b := 1) (c := 0) (d := 1) hx1 hx2 (fun y hy ↦ ?_) ?_
    · have := hgt hy.1
      grind [rampTrapezoid]
    · grind [rampTrapezoidDeriv, indicator_apply]
  rcases lt_or_gt_of_ne h3 with hx3 | hx3
  · refine key (a := 1) (b := 2) (c := -1) (d := 2) hx2 hx3 (fun y hy ↦ ?_) ?_
    · have := hgt (zero_lt_one.trans hy.1)
      grind [rampTrapezoid]
    · grind [rampTrapezoidDeriv, indicator_apply]
  · refine key (a := 2) (b := x + 1) (c := 0) (d := 0) hx3 (by linarith) (fun y hy ↦ ?_) ?_
    · have := hgt (by linarith [hy.1] : (0 : ℝ) < y)
      grind [rampTrapezoid]
    · grind [rampTrapezoidDeriv, indicator_apply]

private theorem ae_hasDerivAt_rampTrapezoid {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt (rampTrapezoid ε) (rampTrapezoidDeriv ε x) x :=
  (measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero volume)).mono
    fun _ hx ↦ hasDerivAt_rampTrapezoid hε hx

/-- The derivative of `rampTrapezoid ε` as an element of `L²(ℝ)`. -/
private abbrev rampTrapezoidDeriv₂ (ε : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Icc (-ε) 0) measurableSet_Icc measure_Icc_lt_top.ne ε⁻¹ -
    indicatorConstLp 2 (s := Icc (1 : ℝ) 2) measurableSet_Icc measure_Icc_lt_top.ne 1

private theorem rampTrapezoidDeriv₂_ae_eq (ε : ℝ) :
    ⇑(rampTrapezoidDeriv₂ ε) =ᵐ[volume] rampTrapezoidDeriv ε :=
  (Lp.coeFn_sub _ _).trans (indicatorConstLp_coeFn.sub indicatorConstLp_coeFn)

/-- `ε⁻¹` times the indicator of `[-ε, 0]` as an element of `L²(ℝ, ℂ)`. -/
private abbrev rampIndicator (ε : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Icc (-ε) 0) measurableSet_Icc measure_Icc_lt_top.ne (ε : ℂ)⁻¹

/-- The indicator of `[1, 2]` as an element of `L²(ℝ, ℂ)`. -/
private abbrev indicatorIcc₁₂ : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Icc (1 : ℝ) 2) measurableSet_Icc measure_Icc_lt_top.ne 1

/-- The complexification of `rampTrapezoidDeriv₂ ε` is the difference of complex indicators. -/
private theorem ofRealCLM_compLp_rampTrapezoidDeriv₂ (ε : ℝ) :
    Complex.ofRealCLM.compLp (rampTrapezoidDeriv₂ ε) = rampIndicator ε - indicatorIcc₁₂ := by
  rw [← ContinuousLinearMap.compLpₗ_apply, map_sub]
  simp

/-- The derivative of `rampTrapezoid ε` has `L¹` norm at most `2`. -/
private theorem eLpNorm_one_rampTrapezoidDeriv_le {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (rampTrapezoidDeriv ε) 1 volume ≤ 2 := by
  refine (eLpNorm_sub_le le_rfl).trans ?_
  rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet one_ne_zero ENNReal.one_ne_top,
    eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, Real.volume_Icc, eNorm_one, one_mul,
    sub_neg_eq_add, zero_add]
  rw [← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.2 hε.le),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hε.le), inv_mul_cancel₀ hε.ne']
  norm_num

private theorem eLpNorm_one_ofRealCLM_compLp_rampTrapezoidDeriv₂_le {ε : ℝ} (hε : 0 < ε) :
    eLpNorm (Complex.ofRealCLM.compLp (rampTrapezoidDeriv₂ ε)) 1 volume ≤ 2 := by
  refine (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    ((Lp.aestronglyMeasurable _).congr (rampTrapezoidDeriv₂_ae_eq ε)) ?_).trans_le
      (eLpNorm_one_rampTrapezoidDeriv_le hε)
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (rampTrapezoidDeriv₂ ε),
    rampTrapezoidDeriv₂_ae_eq ε] with x h₁ h₂
  rw [h₁, Complex.ofRealCLM_apply, Complex.norm_real, h₂]

/-- For `0 < ε ≤ 1`, `rampTrapezoid ε` is represented in `W^{1,1}(ℝ)` with norm at most `5`, and
its weak derivative is `rampTrapezoidDeriv₂ ε`. -/
private theorem exists_w1p_hasWeakLineDerivOn_rampTrapezoid {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ w : W1p volume (⊤ : TopologicalSpace.Opens ℝ) 1,
      HasWeakLineDerivOn volume ⊤ (valueLp w) (rampTrapezoidDeriv₂ ε) 1 ∧ ‖w‖ ≤ 5 := by
  have hLip : LocallyLipschitzOn ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) (rampTrapezoid ε) :=
    (lipschitzWith_rampTrapezoid hε).locallyLipschitz.locallyLipschitzOn
  have hu₁ : eLpNorm (rampTrapezoid ε) 1 volume ≤ 3 := by
    refine (eLpNorm_mono (lipschitzWith_rampTrapezoid hε).continuous.aestronglyMeasurable
      fun x ↦ ?_).trans_eq (b := eLpNorm ((Icc (-1 : ℝ) 2).indicator
      fun _ ↦ (1 : ℝ)) 1 volume) ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) x)]
      exact abs_rampTrapezoid_le hε hε₁ x
    · rw [eLpNorm_indicator_const measurableSet_Icc.nullMeasurableSet one_ne_zero
        ENNReal.one_ne_top]
      norm_num
  have hgrad : gradient (rampTrapezoid ε) =ᵐ[volume] rampTrapezoidDeriv ε :=
    (ae_hasDerivAt_rampTrapezoid hε).mono fun x hx ↦ by rw [gradient_eq_deriv', hx.deriv]
  have hg₁ : eLpNorm (gradient (rampTrapezoid ε)) 1 volume ≤ 2 :=
    (eLpNorm_congr_ae hgrad).trans_le (eLpNorm_one_rampTrapezoidDeriv_le hε)
  obtain ⟨w, hw, hwg⟩ := W1p.exists_value_gradient_ae_eq_of_locallyLipschitzOn (mu := volume)
    (Omega := ⊤) (p := 1) hLip
    (by rw [volume_restrict_top, memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
        exact hu₁.trans_lt (by norm_num))
    (by rw [volume_restrict_top, memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
        exact hg₁.trans_lt (by norm_num))
  refine ⟨w, ?_, ?_⟩
  · refine ((hLip.hasWeakLineDerivOn (u' := rampTrapezoidDeriv ε)
      ((ae_hasDerivAt_rampTrapezoid hε).mono fun x hx _ ↦ ?_)).congr_ae ?_).congr_ae_deriv ?_
    · simpa using hx.hasFDerivAt.hasLineDerivAt 1
    · exact hw.symm.trans (.of_forall fun x ↦ (coeFn_castLpₗᵢ _ _ x).symm)
    · rw [volume_restrict_top]
      exact (rampTrapezoidDeriv₂_ae_eq ε).symm
  · -- `‖w‖ ≤ ‖u‖₁ + ‖u'‖₁ ≤ 3 + 2`.
    have h := W1p.enorm_le_enorm_value_add_enorm_gradient w
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae hw, eLpNorm_congr_ae hwg] at h
    have hu₁' : eLpNorm (rampTrapezoid ε) 1 (volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) :
        Set ℝ)) ≤ 3 := by
      rwa [volume_restrict_top]
    have hg₁' : eLpNorm (gradient (rampTrapezoid ε)) 1 (volume.restrict
        ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ)) ≤ 2 := by
      rwa [volume_restrict_top]
    have h5 : ‖w‖ₑ ≤ ENNReal.ofReal 5 :=
      h.trans ((add_le_add hu₁' hg₁').trans_eq (by norm_num))
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h5

/-- On `(0, 1)`, the Hilbert transform of the derivative of `rampTrapezoid ε` is at least
`π⁻¹ (x + ε)⁻¹`: off the supports of the indicators it is
`π⁻¹ (ε⁻¹ log ((x + ε) / x) - log ((x - 1) / (x - 2)))`, where the second logarithm is negative
and `log ((x + ε) / x) ≥ ε / (x + ε)`. -/
private theorem ae_inv_le_norm_rieszTransform_rampTrapezoidDeriv₂ {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), π⁻¹ * (x + ε)⁻¹ ≤
      ‖rieszTransform ℂ (1 : ℝ) (Complex.ofRealCLM.compLp (rampTrapezoidDeriv₂ ε)) x‖ := by
  rw [ofRealCLM_compLp_rampTrapezoidDeriv₂, map_sub]
  filter_upwards [ae_restrict_of_ae
      ((ae_rieszTransform_indicatorConstLp_eq_log_smul (1 : ℝ) (neg_nonpos.2 hε.le)
        (ε : ℂ)⁻¹).and
        ((ae_rieszTransform_indicatorConstLp_eq_log_smul (1 : ℝ) one_le_two (1 : ℂ)).and
          (Lp.coeFn_sub (rieszTransform ℂ (1 : ℝ) (rampIndicator ε))
            (rieszTransform ℂ (1 : ℝ) indicatorIcc₁₂)))),
    ae_restrict_mem measurableSet_Ioo] with x ⟨h₁, h₂, hsub⟩ hx
  rw [hsub, Pi.sub_apply, h₁ fun h ↦ hx.1.not_ge h.2, h₂ fun h ↦ hx.2.not_ge h.1,
    Complex.real_smul, Complex.real_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have hL₁ : ε / (x + ε) ≤ Real.log ((x - -ε) / (x - 0)) := by
    simpa using Real.sub_div_sub_le_log_div_sub (a := -ε) (b := 0) (by linarith [hx.1]) hx.1
  have hL₂ : Real.log ((x - 1) / (x - 2)) ≤ 0 :=
    Real.log_nonpos (div_nonneg_of_nonpos (by linarith [hx.2]) (by linarith [hx.2]))
      ((div_le_one_of_neg (by linarith [hx.2])).2 (by linarith))
  have hxε : 0 < x + ε := by linarith [hx.1]
  calc π⁻¹ * (x + ε)⁻¹ = 1 / π * (ε / (x + ε)) * ε⁻¹ := by field_simp
    _ ≤ 1 / π * Real.log ((x - -ε) / (x - 0)) * ε⁻¹ := by gcongr
    _ ≤ 1 / π * Real.log ((x - -ε) / (x - 0)) * ε⁻¹ - 1 / π * Real.log ((x - 1) / (x - 2)) := by
        have : 1 / π * Real.log ((x - 1) / (x - 2)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hL₂
        linarith

/-- `∫₀¹ (π⁻¹ (x + ε)⁻¹ - A) dx = π⁻¹ log ((1 + ε) / ε) - A`. -/
private theorem setIntegral_Ioo_inv_add_sub {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, (π⁻¹ * (x + ε)⁻¹ - A) = π⁻¹ * Real.log ((1 + ε) / ε) - A := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (x + ε)⁻¹) (uIcc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ ↦ x + ε).continuousOn.inv₀ fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      exact (by linarith [hx.1] : 0 < x + ε).ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub ((hcont.intervalIntegrable).const_mul _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right (fun x ↦ x⁻¹), zero_add,
    integral_inv_of_pos hε (by linarith), intervalIntegral.integral_const]
  simp [add_comm]

/-- The bound `2 ‖ψ‖₁` for the multiplier `S` with the integrable symbol
`ψ = besselDerivSymbolSubSign`, applied to the derivatives of the trapezoids. -/
private abbrev subSignBound : ℝ := (eLpNorm besselDerivSymbolSubSign 1 volume).toReal * 2

/-- The multiplier `S` with the integrable symbol `besselDerivSymbolSubSign` is bounded by
`subSignBound` on the derivative of `rampTrapezoid ε`, whose `L¹` norm is at most `2`. -/
private theorem ae_norm_fourierMultiplierCLM_rampTrapezoidDeriv₂_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂volume, ‖Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbolSubSign.toLp _)
      (Complex.ofRealCLM.compLp (rampTrapezoidDeriv₂ ε)) x‖ ≤ subSignBound := by
  set S := Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbolSubSign.toLp _)
    (Complex.ofRealCLM.compLp (rampTrapezoidDeriv₂ ε))
  have hSA : eLpNorm S ∞ volume ≤ ENNReal.ofReal subSignBound := by
    refine (Lp.eLpNorm_fourierMultiplierCLM_top_le_of_memLp_one
      memLp_top_besselDerivSymbolSubSign.coeFn_toLp memLp_one_besselDerivSymbolSubSign _).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal memLp_one_besselDerivSymbolSubSign.eLpNorm_lt_top.ne]
    gcongr
    exact (eLpNorm_one_ofRealCLM_compLp_rampTrapezoidDeriv₂_le hε).trans_eq (by norm_num)
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable S)] at hSA
  filter_upwards [ae_le_eLpNormEssSup (f := ⇑S) (μ := volume)] with x hx
  rw [← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hx.trans hSA)

/-- On `(0, 1)`, `T` applied to the derivative of `rampTrapezoid ε` is at least
`π⁻¹ (x + ε)⁻¹ - subSignBound`: it is `i H` of the derivative, bounded below by
`ae_inv_le_norm_rieszTransform_rampTrapezoidDeriv₂`, plus `S` of it, bounded by `subSignBound`. -/
private theorem ae_inv_sub_le_norm_fourierMultiplierCLM_rampTrapezoidDeriv₂ {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), π⁻¹ * (x + ε)⁻¹ - subSignBound ≤
      ‖Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _)
        (Complex.ofRealCLM.compLp (rampTrapezoidDeriv₂ ε)) x‖ := by
  set G := Complex.ofRealCLM.compLp (rampTrapezoidDeriv₂ ε)
  set S := Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbolSubSign.toLp _) G
  have hTS := fourierMultiplierCLM_besselDerivSymbol_eq G
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (Complex.I • rieszTransform ℂ (1 : ℝ) G) S),
    ae_restrict_of_ae (Lp.coeFn_smul Complex.I (rieszTransform ℂ (1 : ℝ) G)),
    ae_restrict_of_ae (ae_norm_fourierMultiplierCLM_rampTrapezoidDeriv₂_le hε),
    ae_inv_le_norm_rieszTransform_rampTrapezoidDeriv₂ hε] with x h₁ h₂ h₃ h₄
  rw [← hTS] at h₁
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply]
  have h₅ := norm_sub_le (Complex.I • rieszTransform ℂ (1 : ℝ) G x + S x) (S x)
  rw [add_sub_cancel_right, norm_smul, Complex.norm_I, one_mul] at h₅
  linarith

/-- An `L¹` bound `K` on `T` applied to the derivative of `rampTrapezoid ε` bounds
`π⁻¹ log ((1 + ε) / ε) - subSignBound`, the integral over `(0, 1)` of the lower bound
`ae_inv_sub_le_norm_fourierMultiplierCLM_rampTrapezoidDeriv₂`. -/
private theorem inv_mul_log_sub_le_of_eLpNorm_le {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 0 ≤ K)
    (hT : eLpNorm (Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _)
      (Complex.ofRealCLM.compLp (rampTrapezoidDeriv₂ ε))) 1 volume ≤ ENNReal.ofReal K) :
    π⁻¹ * Real.log ((1 + ε) / ε) - subSignBound ≤ K := by
  set T := Lp.fourierMultiplierCLM ℂ (memLp_top_besselDerivSymbol.toLp _)
    (Complex.ofRealCLM.compLp (rampTrapezoidDeriv₂ ε))
  have hTi : Integrable T volume := memLp_one_iff_integrable.1
    ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 (hT.trans_lt ENNReal.ofReal_lt_top))
  have hc : ContinuousOn (fun x : ℝ ↦ (x + ε)⁻¹) (Icc 0 1) :=
    (by fun_prop : Continuous fun x : ℝ ↦ x + ε).continuousOn.inv₀
      fun x hx ↦ (by linarith [hx.1] : 0 < x + ε).ne'
  rw [← setIntegral_Ioo_inv_add_sub hε subSignBound]
  calc ∫ x in Ioo (0 : ℝ) 1, (π⁻¹ * (x + ε)⁻¹ - subSignBound)
      ≤ ∫ x in Ioo (0 : ℝ) 1, ‖T x‖ :=
        integral_mono_ae ((continuousOn_const.mul hc).sub continuousOn_const
          |>.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
          hTi.norm.integrableOn (ae_inv_sub_le_norm_fourierMultiplierCLM_rampTrapezoidDeriv₂ hε)
    _ ≤ ∫ x, ‖T x‖ := setIntegral_le_integral hTi.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
    _ ≤ K := by
        rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable T),
          ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable T)]
        exact ENNReal.toReal_le_of_le_ofReal hK hT

/-- **`W^{1,1}(ℝ)` is not contained in `H^{1,1}(ℝ)`.** There is a real integrable function `u` on
`ℝ` that agrees almost everywhere with an element of the weak-derivative Sobolev space
`W^{1,1}(ℝ)` but whose complexification does not lie in Mathlib's Bessel-potential space
`H^{1,1}(ℝ)`. So Calderón's identification
`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq` of the two scales for `1 < p < ∞`
fails at `p = 1` in this direction as well. -/
theorem exists_wkp_value_ae_eq_and_not_memSobolev_one_one :
    ∃ u : Lp ℝ 1 (volume : Measure ℝ),
      (∃ w : Wkp volume ⊤ 1 1, (Wkp.value 1 w : ℝ → ℝ) =ᵐ[volume] u) ∧
        ¬ MemSobolev 1 1 (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) := by
  by_contra! h
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_one_fourierMultiplierCLM_le_of_hasWeakLineDerivOn h
  -- Choose `ε` so small that `π⁻¹ log ε⁻¹ = 5 C + subSignBound + 1`.
  set M := C * 5 + subSignBound + 1
  set ε := Real.exp (-(π * M))
  have hε : 0 < ε := Real.exp_pos _
  have hε₁ : ε ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (by positivity)))
  -- The trapezoid `u_ε` has `W^{1,1}` norm at most `5`, so `‖T g_ε‖₁ ≤ 5 C`.
  obtain ⟨w, hw, hw5⟩ := exists_w1p_hasWeakLineDerivOn_rampTrapezoid hε hε₁
  have hint := inv_mul_log_sub_le_of_eLpNorm_le hε (K := C * 5) (by positivity)
    ((hC w _ hw).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  -- But `log ((1 + ε) / ε) ≥ log ε⁻¹ = π M`.
  have hlog : π * M ≤ Real.log ((1 + ε) / ε) := by
    rw [Real.log_div (by positivity) hε.ne', Real.log_exp]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + ε)]
  have hM : M ≤ π⁻¹ * Real.log ((1 + ε) / ε) := by
    rw [le_inv_mul_iff₀ Real.pi_pos]
    exact hlog
  linarith

end TauCeti

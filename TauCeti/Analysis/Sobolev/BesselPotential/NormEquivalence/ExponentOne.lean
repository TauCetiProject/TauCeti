/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.RieszTransform.Hilbert
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic

/-!
# The Bessel-potential and weak-derivative scales differ at `p = 1`

For `1 < p < ∞` and every natural order `k`, Calderón's theorem
(`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`) identifies the real functions in
Mathlib's Bessel-potential space `H^{k,p}(ℝⁿ)` with the values of the weak-derivative Sobolev space
`W^{k,p}(ℝⁿ)`. This file shows that the identification fails at `p = 1`, already on the line and at
order one: there is a real integrable function on `ℝ` lying in `H^{1,1}(ℝ)` that agrees almost
everywhere with no element of `W^{1,1}(ℝ)`
(`TauCeti.exists_memSobolev_one_one_and_not_exists_wkp_value_eq`). So `H^{1,1}(ℝ)` is not
contained in `W^{1,1}(ℝ)`, and Bessel-potential spaces cannot replace weak-derivative ones as the
domain theory at this endpoint.

The witness is not explicit; the argument is by contradiction. Let `J = (1 - (2π)⁻² Δ)^{1/2}` be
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
  `c ξ (1 + c² ξ²)^{-1/2}` tend to `sign ξ` as `c → ∞`. So the bound would pass to the multiplier
  with symbol `sign ξ`, which is `i` times the Hilbert transform; but the Hilbert transform is not
  bounded on `L¹` (`TauCeti.not_exists_eLpNorm_one_fourierMultiplierCLM_le_of_tendsto_sign`).

Since the symbol of `T` is smooth, only its behaviour at high frequencies, where it agrees with
that of `i H` asymptotically, enters the argument, and no explicit function is exhibited.

## References

* A.-P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math. **4** (1961), 33–49 (the identification for `1 < p < ∞`).
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Chapter V, §3
  (the identification for `1 < p < ∞`), and Chapter II, §1 (the Hilbert transform).
-/

public section

noncomputable section

open MeasureTheory Set TemperedDistribution Complex Filter Topology
open scoped ENNReal NNReal Real LineDeriv SchwartzMap BesselPotentialSpace

namespace TauCeti

/-! ### The symbol `ξ (1 + ξ²)^{-1/2}` -/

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

/-- Under the dilations `ξ ↦ (n + 1) ξ` the symbol `ξ (1 + ξ²)^{-1/2}` tends to `sign ξ`: it is
`ξ (c⁻² + ξ²)^{-1/2}` at `c = n + 1`. -/
private theorem tendsto_besselDerivSymbol_smul (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ besselDerivSymbol (((n : ℝ) + 1) • ξ)) atTop
      (𝓝 (Real.sign ξ : ℂ)) := by
  simp_rw [besselDerivSymbol_eq]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hsq : 0 < √(0 ^ 2 + ξ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hlim : Tendsto (fun n : ℕ ↦ ξ / √((1 / ((n : ℝ) + 1)) ^ 2 + ξ ^ 2)) atTop
      (𝓝 (ξ / √(0 ^ 2 + ξ ^ 2))) :=
    tendsto_const_nhds.div
      (((tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).add_const _).sqrt) hsq.ne'
  have hsign : ξ / √(0 ^ 2 + ξ ^ 2) = Real.sign ξ := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    rcases hξ.lt_or_gt with h | h
    · rw [abs_of_neg h, div_neg, div_self h.ne, Real.sign_of_neg h]
    · rw [abs_of_pos h, div_self h.ne', Real.sign_of_pos h]
  rw [← hsign]
  refine hlim.congr fun n ↦ ?_
  have hc : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- `√(1 + c² ξ²) = c √(c⁻² + ξ²)`.
  have h : √(1 + ((n + 1 : ℝ) • ξ) ^ 2) = ((n : ℝ) + 1) * √((1 / ((n : ℝ) + 1)) ^ 2 + ξ ^ 2) := by
    rw [smul_eq_mul, ← Real.sqrt_sq hc.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le]
    congr 1
    field_simp
  rw [h, smul_eq_mul, mul_div_mul_left _ _ hc.ne']

/-! ### `W^{1,1}` regularity of `H^{1,1}` would make `T` bounded on `L¹` -/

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
    refine congrArg _ (Lp.ext ?_)
    filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLp (Complex.reCLM.compLp g))
        (Complex.I • Complex.ofRealCLM.compLp (Complex.imCLM.compLp g)),
      Lp.coeFn_smul Complex.I (Complex.ofRealCLM.compLp (Complex.imCLM.compLp g)),
      Complex.ofRealCLM.coeFn_compLp (Complex.reCLM.compLp g),
      Complex.ofRealCLM.coeFn_compLp (Complex.imCLM.compLp g), Complex.reCLM.coeFn_compLp g,
      Complex.imCLM.coeFn_compLp g] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, h₃, h₄, Complex.ofRealCLM_apply,
      Complex.ofRealCLM_apply, h₅, h₆, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
      mul_comm, Complex.re_add_im]
  exact ⟨v₁ + Complex.I • v₂, by
    rw [hg, map_add, map_smul, hv₁, hv₂, Lp.toTemperedDistribution_add,
      Lp.toTemperedDistribution_smul]⟩

/-- If every real `H^{1,1}` function is `W^{1,1}`, the `L²` multiplier with symbol
`ξ (1 + ξ²)^{-1/2}` is bounded in the `L¹` norm: by the closed graph theorem, `T` is bounded on
`H^{0,1} = L¹`, and on `L¹ ∩ L²` it agrees with the `L²` multiplier. -/
private theorem exists_eLpNorm_one_fourierMultiplierCLM_le (h : HOneOneSubsetWOneOne) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      eLpNorm (Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _) f) 1 volume ≤
        C * eLpNorm f 1 volume := by
  have hA : ∀ u : H^{0, 1}(ℝ, ℂ),
      MemSobolev 0 1 (fourierMultiplierCLM ℂ besselDerivSymbol u.toDistr) := fun u ↦ by
    rw [← BesselPotentialSpace.toTemperedDistribution_toLp_zero u]
    exact memSobolev_zero_iff.2 (exists_fourierMultiplierCLM_eq h u.toLp)
  set A := BesselPotentialSpace.mapCLM (fourierMultiplierCLM ℂ besselDerivSymbol) hA
  refine ⟨‖A‖₊ + 1, fun f ↦ ?_⟩
  by_cases hf : MemLp f 1 volume
  swap
  · have hf' : eLpNorm f 1 volume = ∞ := not_lt_top_iff.1 (memLp_iff.not.1 hf)
    rw [hf', ENNReal.mul_top (by positivity)]
    exact le_top
  set g := hf.toLp f
  set ug : H^{0, 1}(ℝ, ℂ) := BesselPotentialSpace.ofLp 0 g
  -- The `L²` multiplier of `f` is the `L¹` function `(A ug).toLp`.
  have hTf : ⇑(Lp.fourierMultiplierCLM ℂ (memLp_besselDerivSymbol.toLp _) f) =ᵐ[volume]
      (A ug).toLp := by
    refine Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.1 ?_
    rw [← Lp.fourierMultiplierCLM_toTemperedDistribution_eq (F := ℂ) (g := besselDerivSymbol)
        (hg := by fun_prop) (hg' := memLp_besselDerivSymbol) (f := f),
      BesselPotentialSpace.toTemperedDistribution_toLp_zero, BesselPotentialSpace.toDistr_mapCLM,
      BesselPotentialSpace.toDistr_ofLp, neg_zero, besselPotential_zero,
      ContinuousLinearMap.id_apply,
      Lp.toTemperedDistribution_eq_toTemperedDistribution_iff.2 hf.coeFn_toLp]
  rw [eLpNorm_congr_ae hTf, ← Lp.eNorm_def, ← ofReal_norm, BesselPotentialSpace.norm_toLp_eq]
  calc ENNReal.ofReal ‖A ug‖ ≤ ENNReal.ofReal (‖A‖ * ‖ug‖) :=
        ENNReal.ofReal_le_ofReal (A.le_opNorm ug)
    _ ≤ (‖A‖₊ + 1 : ℝ≥0) * eLpNorm f 1 volume := by
        rw [← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_ofLp, Lp.norm_def,
          eLpNorm_congr_ae hf.coeFn_toLp, ENNReal.ofReal_mul (norm_nonneg _),
          ENNReal.ofReal_toReal hf.eLpNorm_ne_top, ofReal_norm]
        gcongr
        rw [eNorm_eq_nnNorm]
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
  refine not_exists_eLpNorm_one_fourierMultiplierCLM_le_of_tendsto_sign (F := ℂ)
    memLp_besselDerivSymbol.coeFn_toLp (c := fun n ↦ (n : ℝ) + 1) (fun n ↦ by positivity)
    (ae_of_all _ tendsto_besselDerivSymbol_smul) (exists_eLpNorm_one_fourierMultiplierCLM_le h)

end TauCeti

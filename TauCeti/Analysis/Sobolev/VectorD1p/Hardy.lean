/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.VectorD1p.Embedding
import TauCeti.Analysis.Inequalities.Hardy.Euclidean.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Hardy's inequality and multipliers on `\dot W^{1,p}(E; V)`

Let `n` be the dimension of `E`, let `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`, so that `1 ≤ p < n`, and let
`V` be a real Banach space, of finite dimension where stated. Hardy's inequality

`‖ |x|⁻¹ u ‖_p ≤ p / (n - p) ‖∇u‖_p`

holds for test functions, and passes to all `u` in
`\dot W^{1,p}(E; V) = {u ∈ L^{p⋆} : ∇u ∈ Lᵖ}` by density and Fatou's lemma.

It follows that multiplication by a bounded `C¹` function `T` with `|x| |∇T(x)| ≤ C` preserves
these spaces: in `∇(T u) = (∇T) u + T ∇u` the first term is at most `C |x|⁻¹ |u|`. Smooth functions
that are homogeneous of degree zero outside a ball have this property. Their gradient is in general
not in `Lⁿ`, so Hölder's inequality does not suffice for the first term.

## Main results

* `TauCeti.MemD1p.eLpNorm_norm_inv_smul_le`: Hardy's inequality.
* `TauCeti.MemD1p.bilin_of_norm_fderiv_le` and `TauCeti.MemD1p.clm_comp_of_norm_fderiv_le`: the
  action of multipliers, through a bilinear map and by composition of operators.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Hardy's inequality for `C¹` functions of compact support**, in terms of `Lᵖ` norms. -/
theorem eLpNorm_norm_inv_smul_le_of_hasCompactSupport [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpn : p < finrank ℝ E) {u : E → V}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    eLpNorm (fun x ↦ ‖x‖⁻¹ • u x) p μ ≤
      ENNReal.ofReal (p.toReal / (finrank ℝ E - p.toReal)) * eLpNorm (fderiv ℝ u) p μ := by
  have hptop : p ≠ ∞ := (hpn.trans (ENNReal.natCast_lt_top _)).ne
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  have hp0' : 0 < p.toReal := zero_lt_one.trans_le hp1
  have hpn' : p.toReal < finrank ℝ E := by
    simpa using (ENNReal.toReal_lt_toReal hptop (ENNReal.natCast_ne_top _)).2 hpn
  have h := hardy_fderiv_rpow_weight_le (μ := μ) (s := 0) hp1 hu (.inl ⟨by simpa using hpn', hc⟩)
  simp only [add_zero, zero_sub, Real.rpow_zero, ENNReal.ofReal_one, mul_one,
    abs_of_pos (sub_pos.2 hpn')] at h
  have hint (x : E) : ‖‖x‖⁻¹ • u x‖ₑ ^ p.toReal =
      ‖u x‖ₑ ^ p.toReal * ENNReal.ofReal (‖x‖ ^ (-p.toReal)) := by
    rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hp0'.le, mul_comm,
      Real.eNorm_of_nonneg (inv_nonneg.2 (norm_nonneg x)),
      ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 (norm_nonneg x)) hp0'.le,
      Real.inv_rpow (norm_nonneg x), Real.rpow_neg (norm_nonneg x)]
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖x‖⁻¹ • u x) μ :=
    continuous_norm.measurable.inv.aestronglyMeasurable.smul hu.continuous.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable]
  simp only [hint]
  refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg hp0'.le (sub_pos.2 hpn').le) hp0'.le,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0'.ne', ENNReal.rpow_one]

/-- The relation `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞` and `1 ≤ p` implies `p < n`. -/
private theorem lt_natCast_of_inv_add_inv_eq {p pstar : ℝ≥0∞} {n : ℕ} (hp : 1 ≤ p)
    (hpstar : pstar ≠ ∞) (hexp : pstar⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹) : p < n := by
  have hn : (n : ℝ≥0∞)⁻¹ ≠ ∞ := fun h ↦ by
    rw [h, add_top] at hexp
    exact ENNReal.inv_ne_top.2 (zero_lt_one.trans_le hp).ne' hexp.symm
  rw [← ENNReal.inv_lt_inv, ← hexp, add_comm]
  exact ENNReal.lt_add_right hn (ENNReal.inv_ne_zero.2 hpstar)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ V] {p pstar : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pstar)]

namespace MemD1p

/-- **Hardy's inequality on `\dot W^{1,p}(E; V)`.** Let `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞`. If
`u ∈ L^{p⋆}` has the weak derivative `D ∈ Lᵖ`, then `‖ |x|⁻¹ u ‖_p ≤ p / (n - p) ‖D‖_p`. -/
theorem eLpNorm_norm_inv_smul_le (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {u : E → V} (hu : MemD1p pstar p ⊤ u μ)
    {D : E → E →L[ℝ] V} (hD : HasWeakFDerivOn μ ⊤ u D) :
    eLpNorm (fun x ↦ ‖x‖⁻¹ • u x) p μ ≤
      ENNReal.ofReal (p.toReal / (finrank ℝ E - p.toReal)) * eLpNorm D p μ := by
  set C := ENNReal.ofReal (p.toReal / (finrank ℝ E - p.toReal))
  have hp : 1 ≤ p := Fact.out
  have hpstar0 : pstar ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ pstar)).ne'
  have hpn := lt_natCast_of_inv_add_inv_eq hp hpstar hexp
  have hDp := hu.memLp_of_hasWeakFDerivOn hD
  rw [Measure.restrict_coe_opens_top] at hDp
  have hum : AEStronglyMeasurable u μ := (memD1p_top_iff.1 hu).1.aestronglyMeasurable
  obtain ⟨φ, hφ, hφD⟩ := hu.exists_seq_tendsto_eLpNorm_sub hpstar hexp hD
  have hnorm : AEStronglyMeasurable (fun x : E ↦ ‖x‖⁻¹) μ :=
    continuous_norm.measurable.inv.aestronglyMeasurable
  have hφc (j : ℕ) : ContDiff ℝ 1 (φ j) := (φ j).contDiff.of_le (by exact_mod_cast le_top)
  have hbound : Tendsto (fun j ↦ C * (eLpNorm (fderiv ℝ (φ j) - D) p μ + eLpNorm D p μ)) atTop
      (𝓝 (C * eLpNorm D p μ)) := by
    simpa using ENNReal.Tendsto.const_mul (hφD.add tendsto_const_nhds)
      (Or.inr ENNReal.ofReal_ne_top)
  -- Fatou's lemma along an almost everywhere convergent subsequence.
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm hpstar0 hφ).exists_seq_tendsto_ae
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun j ↦ hnorm.smul (φ (ns j)).continuous.aestronglyMeasurable) _ (hnorm.smul hum)
    (hae.mono fun x hx ↦ hx.const_smul _)).trans ?_
  refine (liminf_le_liminf (.of_forall fun j ↦ ?_)).trans_eq
    (hbound.comp hns.tendsto_atTop).liminf_eq
  refine (eLpNorm_norm_inv_smul_le_of_hasCompactSupport hp hpn (hφc _)
    (φ (ns j)).hasCompactSupport).trans (mul_le_mul' le_rfl ?_)
  simpa only [sub_add_cancel] using
    eLpNorm_add_le (f := fderiv ℝ (φ (ns j)) - D) (g := D) (μ := μ) hp

/-- For `u ∈ \dot W^{1,p}(E; V)` the function `|x|⁻¹ u` is in `Lᵖ`. -/
theorem memLp_norm_inv_smul (hpstar : pstar ≠ ∞)
    (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹) {u : E → V} (hu : MemD1p pstar p ⊤ u μ) :
    MemLp (fun x ↦ ‖x‖⁻¹ • u x) p μ := by
  obtain ⟨-, D, hD, hDp⟩ := memD1p_top_iff.1 hu
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero hp0).2 <|
    (hu.eLpNorm_norm_inv_smul_le hpstar hexp hD).trans_lt <|
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((memLp_iff_eLpNorm_of_ne_zero hp0).1 hDp)

/-- **Multipliers of `\dot W^{1,p}(E; V)`.** Let `1/p⋆ + 1/n = 1/p` with `p⋆ ≠ ∞` and `p > 1`. Let
`T` be a bounded `C¹` function on `E` such that `|x| |∇T(x)|` is bounded, and let `L` be a
continuous bilinear map with values in `W`. If `u` is in `\dot W^{1,p}(E; V)`, then
`x ↦ L (T x) (u x)` is in `\dot W^{1,p}(E; W)`. -/
theorem bilin_of_norm_fderiv_le {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (hpstar : pstar ≠ ∞) (hp : 1 < p) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    (L : Z →L[ℝ] V →L[ℝ] W) {T : E → Z} (hT : ContDiff ℝ 1 T) {C₀ C₁ : ℝ} (h₀ : ∀ x, ‖T x‖ ≤ C₀)
    (h₁ : ∀ x, ‖x‖ * ‖fderiv ℝ T x‖ ≤ C₁) {u : E → V} (hu : MemD1p pstar p ⊤ u μ) :
    MemD1p pstar p ⊤ (fun x ↦ L (T x) (u x)) μ := by
  have hHardy := hu.memLp_norm_inv_smul hpstar hexp
  obtain ⟨hup, D, hD, hDp⟩ := memD1p_top_iff.1 hu
  have hple : p ≤ pstar := ENNReal.inv_le_inv.1 (hexp ▸ le_self_add)
  have hT' : Continuous (fderiv ℝ T) := hT.continuous_fderiv one_ne_zero
  have hTu : HasWeakFDerivOn μ ⊤ (fun x ↦ L (T x) (u x)) _ :=
    (hT.contDiffOn.hasWeakFDerivOn_fderiv (μ := μ) (Ω := ⊤)).bilin_of_holderTriple L
      (s := ∞) (t := p) hp hD
      (fun K hK hKΩ ↦ memLpLoc_iff.1 hT.continuous.memLpLoc K hKΩ hK)
      (fun K hK hKΩ ↦ memLpLoc_iff.1 hT'.memLpLoc K hKΩ hK)
      (fun K hK _ ↦ by
        have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
        exact (hup.restrict K).mono_exponent hple)
      fun K _ _ ↦ hDp.restrict K
  have hTum := hTu.locallyIntegrableOn.aestronglyMeasurable
  have hmeas := hTu.locallyIntegrableOn_deriv.aestronglyMeasurable
  rw [Measure.restrict_coe_opens_top] at hTum hmeas
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) <| Nat.pos_of_ne_zero fun h ↦ by
    simpa [h] using lt_natCast_of_inv_add_inv_eq hp.le hpstar hexp
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (h₀ 0)
  have hL (z : Z) (v : V) {c : ℝ} (hz : ‖z‖ ≤ c) : ‖L z v‖ ≤ ‖L‖ * c * ‖v‖ :=
    (L.le_opNorm₂ z v).trans (by gcongr)
  refine memD1p_top_iff.2 ⟨hup.of_le_mul (c := ‖L‖ * C₀) hTum (.of_forall fun x ↦
    hL _ _ (h₀ x)), _, hTu, ?_⟩
  refine ((hHardy.norm.const_mul C₁).add (hDp.norm.const_mul C₀)).of_le_mul (c := ‖L‖) hmeas ?_
  filter_upwards [Measure.ae_ne μ 0] with x hx
  have hC₁ : 0 ≤ C₁ := (by positivity : 0 ≤ ‖(0 : E)‖ * ‖fderiv ℝ T 0‖).trans (h₁ 0)
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hDT (v : E) : ‖fderiv ℝ T x v‖ ≤ C₁ * ‖x‖⁻¹ * ‖v‖ :=
    (fderiv ℝ T x).le_of_opNorm_le
      (by rw [← div_eq_mul_inv, le_div_iff₀' hx0]; exact h₁ x) v
  simp only [Pi.add_apply, norm_smul, norm_inv, norm_norm]
  rw [Real.norm_of_nonneg (by positivity)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.precompR_apply]
  calc _ ≤ ‖L‖ * (C₁ * ‖x‖⁻¹ * ‖v‖) * ‖u x‖ + ‖L‖ * C₀ * (‖D x‖ * ‖v‖) :=
        (norm_add_le _ _).trans <| add_le_add (hL _ _ (hDT v))
          ((hL _ _ (h₀ x)).trans (by gcongr; exact (D x).le_opNorm v))
    _ = _ := by ring

/-- The form of `TauCeti.MemD1p.bilin_of_norm_fderiv_le` for the composition of operators: if `T`
has values in the operators `V → W` and `u` in the operators `F → V`, then `x ↦ T x ∘ u x` is in
`\dot W^{1,p}`. For `F = E` these are `V`-valued one-forms. -/
theorem clm_comp_of_norm_fderiv_le {F U W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (hpstar : pstar ≠ ∞) (hp : 1 < p) (hexp : pstar⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = p⁻¹)
    {T : E → U →L[ℝ] W} (hT : ContDiff ℝ 1 T) {C₀ C₁ : ℝ} (h₀ : ∀ x, ‖T x‖ ≤ C₀)
    (h₁ : ∀ x, ‖x‖ * ‖fderiv ℝ T x‖ ≤ C₁) {u : E → F →L[ℝ] U} (hu : MemD1p pstar p ⊤ u μ) :
    MemD1p pstar p ⊤ (fun x ↦ T x ∘L u x) μ :=
  hu.bilin_of_norm_fderiv_le hpstar hp hexp (ContinuousLinearMap.compL ℝ F U W) hT h₀ h₁

end MemD1p

end TauCeti

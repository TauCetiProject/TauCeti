/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Norm
import TauCeti.Analysis.Fourier.L2Multiplier.LowPass
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.Multiplier.Density
import TauCeti.Analysis.Fourier.Multiplier.OperatorNorm
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.UnitBallBound
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Scalar Fourier multipliers on Hilbert-valued `Lᵖ`

A bounded scalar symbol `m ∈ L^∞(V)` acts on `L²(V; H)`, for a complex Hilbert space `H`, by the
Fourier multiplier `T_m f = 𝓕⁻ (m • 𝓕 f)` (`MeasureTheory.Lp.fourierMultiplierCLM`). It also
defines the operator-valued symbol `ξ ↦ m ξ • id_H`, whose Bochner multiplier bounds
(`TauCeti.FourierMultiplierBound`) are tested on inverse Fourier transforms of integrable
frequency data. For `1 ≤ p < ∞` the two descriptions give the same `Lᵖ` estimates:
`m • id_H` has multiplier bound `C` exactly when `‖T_m f‖_p ≤ C ‖f‖_p` for every `f ∈ L² ∩ Lᵖ`
(`TauCeti.fourierMultiplierBound_smul_id_iff`). Consequently the optimal multiplier norm is the
supremum of `‖T_m f‖_p` over the `L²` functions with `‖f‖_p ≤ 1`
(`TauCeti.fourierMultiplierNorm_smul_id_eq_iSup`). This is how the scalar multiplier norms of
Bochner `Lᵖ` are compared with norms of `Lᵖ` multipliers defined through `L²`, such as the level
norms of Schatten-valued Fourier multipliers. The bounded operator on `Lᵖ(V; H)` given by the
multiplier bound agrees with `T_m` on `L² ∩ Lᵖ`
(`ContinuousLinearMap.apply_toLp_ae_eq_fourierMultiplierCLM_of_fourier`).

Both directions pass through a common Fourier core. Inverse Fourier transforms of Schwartz data
are `L²` functions on which the two operators agree, and they suffice to test a multiplier bound
(`TauCeti.eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap`). Conversely, an `L² ∩ Lᵖ`
function `f` is approximated in `L²` and in `Lᵖ` by its low-pass truncations `T_{φ (R⁻¹ •)} f`
for a bump function `φ` (`ContDiffBump.tendsto_fourierMultiplierCLM_lowPassSchwartz` and
`ContDiffBump.tendsto_eLpNorm_fourierMultiplierCLM_lowPassSchwartz_sub`). Their Fourier
transforms are integrable, so they lie in the Bochner core, and Fatou's lemma along an almost
everywhere convergent subsequence passes the estimate to `f`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Section 5.3.
-/

public section

noncomputable section

open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal NNReal FourierTransform SchwartzMap Topology

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace TauCeti

open MeasureTheory.Lp

variable {p : ℝ≥0∞}

/-- An `L²` estimate on the Fourier core gives a Bochner multiplier bound. If the multiplier `T_m`
on `L²(V; H)` satisfies `‖T_m f‖_p ≤ C ‖f‖_p` for every `f ∈ L² ∩ Lᵖ`, then the operator-valued
symbol `m • id_H` has multiplier bound `C` on Bochner `Lᵖ`, for `1 ≤ p < ∞`. -/
theorem fourierMultiplierBound_smul_id_of_eLpNorm_fourierMultiplierCLM_le [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {m : Lp ℂ ∞ (volume : Measure V)} {C : ℝ≥0}
    (h : ∀ f : Lp H 2 (volume : Measure V), MemLp f p volume →
      eLpNorm (fourierMultiplierCLM H m f) p volume ≤ C * eLpNorm f p volume) :
    FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H) C := by
  refine .of_eLpNorm_le (zero_lt_one.trans_le Fact.out).ne' (Lp.isFourierSymbol_smul_id m)
    fun a ha hap ↦ ?_
  refine eLpNorm_fourierInv_clm_apply_le_of_forall_schwartzMap hp
    (Lp.isFourierSymbol_smul_id (X := H) m) (fun s ↦ ?_) ha hap
  -- Test the `L²` estimate on `f = 𝓕⁻ s`, whose `L²` Fourier transform is `s`.
  set f : Lp H 2 (volume : Measure V) := (𝓕⁻ s : 𝓢(V, H)).toLp 2
  have hFf : ⇑(𝓕 f : Lp H 2 (volume : Measure V)) =ᵐ[volume] s := by
    simpa only [f, SchwartzMap.toLp_fourier_eq, FourierInvPair.fourier_fourierInv_eq] using
      s.coeFn_toLp two_ne_zero
  have hf : ⇑f =ᵐ[volume] 𝓕⁻ (s : V → H) := by
    simpa only [f, SchwartzMap.fourierInv_coe] using (𝓕⁻ s : 𝓢(V, H)).coeFn_toLp two_ne_zero
  have hms : (fun ξ ↦ m ξ • 𝓕 f ξ) =ᵐ[volume] fun ξ ↦ (m ξ • ContinuousLinearMap.id ℂ H) (s ξ) := by
    filter_upwards [hFf] with ξ hξ
    rw [hξ, smul_apply, id_apply]
  have hint : Integrable (fun ξ ↦ m ξ • 𝓕 f ξ) volume :=
    ((Lp.isFourierSymbol_smul_id (X := H) m).integrable_apply s.integrable).congr hms.symm
  have hT : ⇑(fourierMultiplierCLM H m f) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ (m ξ • ContinuousLinearMap.id ℂ H) (s ξ)) := by
    filter_upwards [coeFn_fourierMultiplierCLM_of_integrable (ae_eq_refl m) hint] with x hx
    rw [hx, Real.fourierInv_congr_ae hms]
  have hfp : MemLp f p volume := ((𝓕⁻ s : 𝓢(V, H)).memLp p
    (zero_lt_one.trans_le Fact.out).ne' volume).ae_eq (by
      rw [SchwartzMap.fourierInv_coe]; exact hf.symm)
  rw [← eLpNorm_congr_ae hT, ← eLpNorm_congr_ae hf]
  exact h f hfp

/-- **`L²` functions with integrable Fourier transform lie in the Bochner core.** If `m • id_H`
has multiplier bound `C` and `f ∈ L² ∩ Lᵖ` has an integrable `L²` Fourier transform, then
`‖T_m f‖_p ≤ C ‖f‖_p`. -/
theorem FourierMultiplierBound.eLpNorm_fourierMultiplierCLM_le_of_integrable_fourier
    {m : Lp ℂ ∞ (volume : Measure V)} {C : ℝ≥0}
    (h : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H) C)
    {f : Lp H 2 (volume : Measure V)} (hf₁ : Integrable (𝓕 f : Lp H 2 (volume : Measure V)))
    (hfp : MemLp f p volume) :
    eLpNorm (fourierMultiplierCLM H m f) p volume ≤ C * eLpNorm f p volume := by
  -- `f` is the inverse Fourier integral of the integrable datum `𝓕 f`.
  have hf : ⇑f =ᵐ[volume] 𝓕⁻ (⇑(𝓕 f : Lp H 2 (volume : Measure V))) := by
    have h := Integrable.coeFn_fourierInv_toLp hf₁ (Lp.memLp _)
    rwa [Lp.toLp_coeFn, FourierTransform.fourierInv_fourier_eq] at h
  have hT : ⇑(fourierMultiplierCLM H m f) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ (m ξ • ContinuousLinearMap.id ℂ H) ((𝓕 f : Lp H 2 (volume : Measure V)) ξ)) :=
    coeFn_fourierMultiplierCLM_of_integrable (ae_eq_refl m)
      ((Lp.isFourierSymbol_smul_id m).integrable_apply hf₁)
  rw [eLpNorm_congr_ae hT, eLpNorm_congr_ae hf]
  exact (h.memLp_and_eLpNorm_le hf₁ (hfp.ae_eq hf)).2

/-- **A Bochner multiplier bound gives the `Lᵖ` bound of the `L²` multiplier.** If the
operator-valued symbol `m • id_H` has multiplier bound `C` on Bochner `Lᵖ`, `1 ≤ p < ∞`, then the
multiplier `T_m` on `L²(V; H)` satisfies `‖T_m f‖_p ≤ C ‖f‖_p` for every `f ∈ L² ∩ Lᵖ`. -/
theorem FourierMultiplierBound.eLpNorm_fourierMultiplierCLM_le [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {m : Lp ℂ ∞ (volume : Measure V)} {C : ℝ≥0}
    (h : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H) C)
    {f : Lp H 2 (volume : Measure V)} (hfp : MemLp f p volume) :
    eLpNorm (fourierMultiplierCLM H m f) p volume ≤ C * eLpNorm f p volume := by
  let φ : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  set g : ℕ → Lp H 2 (volume : Measure V) := fun n ↦ fourierMultiplierCLM H
    ((φ.lowPassSchwartz (Nat.cast_add_one_ne_zero n)).toLp ∞) f
  have hg := φ.tendsto_eLpNorm_fourierMultiplierCLM_lowPassSchwartz_sub hp hfp
  -- The truncations `g n` lie in `Lᵖ` and have integrable Fourier transforms.
  have hgC (n : ℕ) : eLpNorm (fourierMultiplierCLM H m (g n)) p volume ≤
      C * eLpNorm (g n) p volume := by
    set σ := φ.lowPassSchwartz (Nat.cast_add_one_ne_zero n)
    have h𝓕 : ⇑(𝓕 (g n) : Lp H 2 (volume : Measure V)) =ᵐ[volume]
        fun ξ ↦ σ ξ • (𝓕 f : Lp H 2 (volume : Measure V)) ξ := by
      filter_upwards [(coeFn_lpSMul (r := 2) (σ.toLp ∞ volume) (𝓕 f)),
        σ.coeFn_toLp ENNReal.top_ne_zero volume] with ξ h₁ h₂
      rw [fourier_fourierMultiplierCLM, h₁, Pi.smul_apply', h₂]
    refine h.eLpNorm_fourierMultiplierCLM_le_of_integrable_fourier ?_ ?_
    · exact (memLp_one_iff_integrable.1 ((σ.memLp 2 two_ne_zero volume).smul (r := 1)
        (Lp.memLp (𝓕 f)))).congr h𝓕.symm
    · refine (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2
        ((σ.eLpNorm_fourierMultiplierCLM_toLp_le f Fact.out).trans_lt
          (ENNReal.mul_lt_top ?_ hfp.eLpNorm_lt_top))
      rw [← SchwartzMap.fourierInv_coe]
      exact (memLp_one_iff_integrable.2 (𝓕⁻ σ : 𝓢(V, ℂ)).integrable).eLpNorm_lt_top
  -- `T_m (g n) → T_m f` in `L²`, hence almost everywhere along a subsequence; Fatou's lemma
  -- passes the bound to the limit, since `‖g n‖_p → ‖f‖_p`.
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((fourierMultiplierCLM H m).continuous.tendsto f).comp
      (φ.tendsto_fourierMultiplierCLM_lowPassSchwartz f))).exists_seq_tendsto_ae
  have hnorm : Tendsto (fun n ↦ eLpNorm (g n) p volume) atTop (𝓝 (eLpNorm f p volume)) := by
    simpa only [sub_zero] using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := (0 : V → H))
      (by simpa only [eLpNorm_sub_comm] using hg)
  calc eLpNorm (fourierMultiplierCLM H m f) p volume
      ≤ liminf (fun k ↦ eLpNorm (fourierMultiplierCLM H m (g (ns k))) p volume) atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
          (Lp.aestronglyMeasurable _) hae
    _ ≤ liminf (fun k ↦ C * eLpNorm (g (ns k)) p volume) atTop :=
        liminf_le_liminf (.of_forall fun k ↦ hgC (ns k))
    _ = C * eLpNorm f p volume :=
        (ENNReal.Tendsto.const_mul (hnorm.comp hns.tendsto_atTop)
          (.inr ENNReal.coe_ne_top)).liminf_eq

/-- **Bochner and `L²` descriptions of scalar multiplier bounds agree.** For `1 ≤ p < ∞`, the
symbol `m • id_H` has multiplier bound `C` on Bochner `Lᵖ` exactly when the multiplier `T_m` on
`L²(V; H)` satisfies `‖T_m f‖_p ≤ C ‖f‖_p` for every `f ∈ L² ∩ Lᵖ`. -/
theorem fourierMultiplierBound_smul_id_iff [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure V)) (C : ℝ≥0) :
    FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H) C ↔
      ∀ f : Lp H 2 (volume : Measure V), MemLp f p volume →
        eLpNorm (fourierMultiplierCLM H m f) p volume ≤ C * eLpNorm f p volume :=
  ⟨fun h _ hf ↦ h.eLpNorm_fourierMultiplierCLM_le hp hf,
    fourierMultiplierBound_smul_id_of_eLpNorm_fourierMultiplierCLM_le hp⟩

/-- On a Schwartz function `s`, the multiplier `T_m` on `L²` is the inverse Fourier integral of
`m • 𝓕 s`. -/
private theorem coeFn_fourierMultiplierCLM_toLp_schwartzMap (m : Lp ℂ ∞ (volume : Measure V))
    (s : 𝓢(V, H)) :
    fourierMultiplierCLM H m (s.toLp 2 volume) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ (m ξ • ContinuousLinearMap.id ℂ H) (𝓕 (s : V → H) ξ)) := by
  set f : Lp H 2 (volume : Measure V) := s.toLp 2
  have h𝓕 : ⇑(𝓕 f : Lp H 2 (volume : Measure V)) =ᵐ[volume] 𝓕 (s : V → H) := by
    rw [SchwartzMap.toLp_fourier_eq, ← SchwartzMap.fourier_coe]
    exact (𝓕 s).coeFn_toLp two_ne_zero volume
  have hm𝓕 : (fun ξ ↦ m ξ • (𝓕 f : Lp H 2 (volume : Measure V)) ξ) =ᵐ[volume]
      fun ξ ↦ (m ξ • ContinuousLinearMap.id ℂ H) (𝓕 (s : V → H) ξ) := by
    filter_upwards [h𝓕] with ξ hξ
    rw [hξ, smul_apply, id_apply]
  have hint : Integrable (𝓕 (s : V → H)) := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 s).integrable
  filter_upwards [coeFn_fourierMultiplierCLM_of_integrable (ae_eq_refl m)
    (((Lp.isFourierSymbol_smul_id (X := H) m).integrable_apply hint).congr hm𝓕.symm)] with x hx
  rw [hx, Real.fourierInv_congr_ae hm𝓕]

/-- **The operator on `Lᵖ` with symbol `m` extends the `L²` multiplier.** Let `T` be a bounded
operator on `Lᵖ(V; H)`, `1 ≤ p < ∞`, which acts by `T (𝓕⁻ a) = 𝓕⁻ (m a)` on inverse Fourier
transforms of integrable functions. Then `T f = T_m f` almost everywhere for every `f ∈ L² ∩ Lᵖ`. -/
theorem _root_.ContinuousLinearMap.apply_toLp_ae_eq_fourierMultiplierCLM_of_fourier [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {m : Lp ℂ ∞ (volume : Measure V)}
    (T : Lp H p (volume : Measure V) →L[ℂ] Lp H p (volume : Measure V))
    (hT : ∀ (a : V → H) (_ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume),
      T (hap.toLp (𝓕⁻ a)) =ᵐ[volume] 𝓕⁻ (fun ξ ↦ m ξ • a ξ))
    {f : Lp H 2 (volume : Measure V)} (hf : MemLp f p volume) :
    T (hf.toLp f) =ᵐ[volume] fourierMultiplierCLM H m f := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hb (f : Lp H 2 (volume : Measure V)) (hf : MemLp f p volume) :
      eLpNorm (fourierMultiplierCLM H m f) p volume ≤ ‖T‖₊ * eLpNorm f p volume :=
    (T.fourierMultiplierBound_of_fourier (Lp.isFourierSymbol_smul_id m)
      hT).eLpNorm_fourierMultiplierCLM_le hp hf
  -- `T` agrees on the dense Schwartz functions with the extension of `T_m` from `L² ∩ Lᵖ`.
  suffices T = LinearMap.strongTypeExtension (fourierMultiplierCLM H m).toLinearMap ‖T‖₊ hb from
    this ▸ LinearMap.strongTypeExtension_apply_of_memLp _ _ hb hp f hf
  refine DFunLike.coe_injective ((SchwartzMap.denseRange_toLpCLM (E := V) (F := H)
    (μ := volume) hp).equalizer T.continuous (ContinuousLinearMap.continuous _)
    (funext fun s ↦ Lp.ext ?_))
  have hs₂ := s.coeFn_toLp two_ne_zero (volume : Measure V)
  have hsp : MemLp (s.toLp 2 (volume : Measure V)) p volume := (s.memLp p hp0 volume).ae_eq hs₂.symm
  have hs : hsp.toLp _ = s.toLp p volume :=
    Lp.ext (hsp.coeFn_toLp.trans (hs₂.trans (s.coeFn_toLp hp0 volume).symm))
  have hS := LinearMap.strongTypeExtension_apply_of_memLp _ _ hb hp _ hsp
  rw [hs] at hS
  exact ((fourierMultiplier_apply_schwartz_of_frequency
    (m := fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H) hT s).trans
      (coeFn_fourierMultiplierCLM_toLp_schwartzMap m s).symm).trans hS.symm

/-- **The scalar multiplier norm through `L²`.** For `1 ≤ p < ∞`, the optimal Bochner multiplier
norm of the symbol `m • id_H` is the supremum of `‖T_m f‖_p` over the functions `f ∈ L²(V; H)`
with `‖f‖_p ≤ 1`. -/
theorem fourierMultiplierNorm_smul_id_eq_iSup [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (m : Lp ℂ ∞ (volume : Measure V)) :
    fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H) =
      ⨆ (f : Lp H 2 (volume : Measure V)) (_ : eLpNorm f p volume ≤ 1),
        eLpNorm (fourierMultiplierCLM H m f) p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ ?_)
  · set S := ⨆ (f : Lp H 2 (volume : Measure V)) (_ : eLpNorm f p volume ≤ 1),
      eLpNorm (fourierMultiplierCLM H m f) p volume
    rcases eq_or_ne S ∞ with hS | hS
    · rw [hS]
      exact le_top
    have hb : FourierMultiplierBound p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H) S.toNNReal := by
      refine (fourierMultiplierBound_smul_id_iff hp m _).2 fun f hf ↦ ?_
      rw [ENNReal.coe_toNNReal hS]
      exact eLpNorm_le_mul_of_forall_eLpNorm_le_one hp0 (fourierMultiplierCLM H m).toLinearMap
        (fun g hg ↦ le_iSup₂ (f := fun (g : Lp H 2 (volume : Measure V))
          (_ : eLpNorm g p volume ≤ 1) ↦ eLpNorm (fourierMultiplierCLM H m g) p volume) g hg)
        hf.eLpNorm_ne_top
    exact hb.norm_le.trans_eq (ENNReal.coe_toNNReal hS)
  · rcases eq_or_ne (fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H)) ∞
      with hN | hN
    · rw [hN]
      exact le_top
    calc eLpNorm (fourierMultiplierCLM H m f) p volume
        ≤ (fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H)).toNNReal *
            eLpNorm f p volume :=
          (fourierMultiplierBound_norm_toNNReal hN).eLpNorm_fourierMultiplierCLM_le hp
            ((memLp_iff_eLpNorm_of_ne_zero hp0).2 (hf.trans_lt ENNReal.one_lt_top))
      _ ≤ (fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H)).toNNReal * 1 := by
          gcongr
      _ = fourierMultiplierNorm p (fun ξ ↦ m ξ • ContinuousLinearMap.id ℂ H) := by
          rw [mul_one, ENNReal.coe_toNNReal hN]

end TauCeti

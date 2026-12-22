/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.TestFunctionDensity
public import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L1Inversion
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Norming Bochner functions by Fourier-core tests

A bounded measurable function with values in a Banach dual has its `L^q` norm determined by
integral pairings with inverse Fourier transforms of integrable data lying in `L¹ ∩ Lᵖ`.
The exponents `p < ∞` and `q` are conjugate. These tests suffice for adjoint Fourier multiplier
estimates without identifying the full dual of a Bochner space.

Symmetrically, a function in `Lᵖ(V; X)`, `1 < p ≤ ∞`, has its norm determined by pairings with
dual-valued inverse Fourier transforms of integrable data lying in `L¹ ∩ L^q`
(`MeasureTheory.MemLp.eLpNorm_le_of_forall_enorm_integral_fourierInv_apply_le`). To evaluate such
pairings, `MeasureTheory.Integrable.integral_bilin_fourierInv_fourierInv_eq` gives Parseval's
identity `∫ M (𝓕⁻ w x) (𝓕⁻ a x) dx = ∫ M (w ξ) (a (-ξ)) dξ` for integrable data whose inverse
transforms lie in conjugate Lebesgue spaces, with `w` essentially bounded. Neither inverse
transform need be integrable; the proof approximates `a` by Schwartz data.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.2–5.3.
-/

public section

open MeasureTheory Filter
open scoped ENNReal FourierTransform Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

namespace MeasureTheory.AEStronglyMeasurable

/-- Bounded measurable dual-valued functions are normed by the inverse Fourier core. The test
functions are inverse transforms of integrable data, required to lie in both `L¹` and `Lᵖ`.
No reflexivity or representation theorem for the dual of Bochner `Lᵖ` is needed. -/
theorem eLpNorm_le_of_forall_enorm_integral_apply_fourierInv_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [q.HolderConjugate p] (hp : p ≠ ∞)
    {h : V → StrongDual ℂ X} (hh : AEStronglyMeasurable h) {B : ℝ}
    (hb : ∀ᵐ x, ‖h x‖ ≤ B) {C : ℝ≥0∞}
    (htest : ∀ v : V → X, Integrable v → Integrable (𝓕⁻ v) → MemLp (𝓕⁻ v) p volume →
      ‖∫ x, h x (𝓕⁻ v x)‖ₑ ≤ C * eLpNorm (𝓕⁻ v) p volume) :
    eLpNorm h q volume ≤ C := by
  by_cases hC : C = ∞
  · simp [hC]
  refine hh.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p) fun g hg ↦ ?_
  obtain ⟨v, hv, h1, hpv⟩ := hg.exists_integrable_fourierInv_approximation
    ((SimpleFunc.memLp_iff_integrable hp).2 hg) hp
  have hint : Tendsto (fun n ↦ ∫ x, h x (𝓕⁻ (v n) x)) atTop
      (𝓝 (∫ x, h x (g x))) := by
    apply tendsto_integral_clm_apply_of_integral_norm_sub hh hb
      (.of_forall fun n ↦ (hv n).2.1) hg
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    have heq (n : ℕ) : (∫ x, ‖𝓕⁻ (v n) x - g x‖) =
        (eLpNorm (𝓕⁻ (v n) - (g : V → X)) 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm ((hv n).2.1.sub hg).aestronglyMeasurable]
      exact integral_norm_eq_lintegral_eNorm ((hv n).2.1.sub hg).aestronglyMeasurable
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← heq] using ht
  have hnorm : Tendsto (fun n ↦ eLpNorm (𝓕⁻ (v n)) p volume) atTop (𝓝 (eLpNorm g p volume)) := by
    have ht : Tendsto (fun n ↦ eLpNorm ((g : V → X) - 𝓕⁻ (v n)) p volume) atTop (𝓝 0) := by
      simpa only [eLpNorm_sub_comm] using hpv
    simpa only [sub_zero] using
      (TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := (0 : V → X)) ht)
  exact le_of_tendsto_of_tendsto hint.eNorm
    (ENNReal.Tendsto.const_mul hnorm (.inr hC))
    (.of_forall fun n ↦ htest (v n) (hv n).1 (hv n).2.1 (hv n).2.2)

end MeasureTheory.AEStronglyMeasurable

namespace MeasureTheory.MemLp

/-- Bochner `Lᵖ` functions, `1 < p ≤ ∞`, are normed by integral pairings with dual-valued
inverse Fourier transforms of integrable data lying in `L¹ ∩ L^q`, where `q < ∞` is the
conjugate exponent. -/
theorem eLpNorm_le_of_forall_enorm_integral_fourierInv_apply_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : q ≠ ∞)
    {f : V → X} (hf : MemLp f p volume) {C : ℝ≥0∞}
    (htest : ∀ v : V → StrongDual ℂ X, Integrable v → Integrable (𝓕⁻ v) →
      MemLp (𝓕⁻ v) q volume → ‖∫ x, 𝓕⁻ v x (f x)‖ₑ ≤ C * eLpNorm (𝓕⁻ v) q volume) :
    eLpNorm f p volume ≤ C := by
  by_cases hC : C = ∞
  · simp [hC]
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  refine hf.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le (𝕜 := ℂ)
    (q' := q) (Y := ⊤) (fun x r hr ↦ ?_) fun g _ hg ↦ ?_
  · obtain ⟨y, hy, hyx⟩ := exists_dual_vector'' ℂ x
    exact ⟨y, Submodule.mem_top, hy, by simpa [hyx] using hr⟩
  have hgq : MemLp g q volume := (SimpleFunc.memLp_iff_integrable hq).2 hg
  obtain ⟨v, hv, -, hqv⟩ := hg.exists_integrable_fourierInv_approximation hgq hq
  let L : X →L[ℂ] StrongDual ℂ X →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ
  have hω : MemLp (fun x ↦ L (f x)) p volume := by
    refine hf.of_le (f := fun x ↦ L (f x))
      (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_)
    simpa [L, mul_comm] using (φ : StrongDual ℂ X).le_opNorm (f x)
  have hint : Tendsto (fun n ↦ ∫ x, 𝓕⁻ (v n) x (f x)) atTop
      (𝓝 (∫ x, g x (f x))) := by
    simpa [L] using tendsto_integral_clm_apply_of_tendsto_eLpNorm_sub hω
      (.of_forall fun n ↦ (hv n).2.2) hgq hqv
  have hnorm : Tendsto (fun n ↦ eLpNorm (𝓕⁻ (v n)) q volume) atTop
      (𝓝 (eLpNorm g q volume)) := by
    have ht : Tendsto (fun n ↦ eLpNorm ((g : V → StrongDual ℂ X) - 𝓕⁻ (v n)) q volume)
        atTop (𝓝 0) := by
      simpa only [eLpNorm_sub_comm] using hqv
    simpa only [sub_zero] using
      (TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := (0 : V → StrongDual ℂ X)) ht)
  exact le_of_tendsto_of_tendsto hint.eNorm
    (ENNReal.Tendsto.const_mul hnorm (.inr hC))
    (.of_forall fun n ↦ htest (v n) (hv n).1 (hv n).2.1 (hv n).2.2)

end MeasureTheory.MemLp

namespace MeasureTheory.Integrable

/-- **Parseval's identity** for a bounded bilinear pairing of inverse Fourier transforms of
integrable data in conjugate Lebesgue spaces: if `w` is integrable and essentially bounded with
`𝓕⁻ w ∈ L^q`, and `a` is integrable with `𝓕⁻ a ∈ Lᵖ`, then
`∫ M (𝓕⁻ w x) (𝓕⁻ a x) dx = ∫ M (w ξ) (a (-ξ)) dξ`. Neither inverse transform need be
integrable. -/
theorem integral_bilin_fourierInv_fourierInv_eq {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p q : ℝ≥0∞} [q.HolderConjugate p]
    {w : V → E} (hw : Integrable w) {B : ℝ} (hwb : ∀ᵐ ξ, ‖w ξ‖ ≤ B)
    (hwq : MemLp (𝓕⁻ w) q volume) {a : V → F} (ha : Integrable a)
    (hap : MemLp (𝓕⁻ a) p volume) (M : E →L[ℂ] F →L[ℂ] G) :
    ∫ x, M (𝓕⁻ w x) (𝓕⁻ a x) = ∫ ξ, M (w ξ) (a (-ξ)) := by
  rcases eq_or_ne p ∞ with rfl | hp
  · -- For `p = ∞` the inverse transform of `w` is integrable, and Fubini applies directly.
    obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    have hwi : Integrable (𝓕⁻ w) := memLp_one_iff_integrable.1 hwq
    have hFw : 𝓕⁻ (𝓕⁻ w) =ᵐ[volume] fun ξ ↦ w (-ξ) := by
      filter_upwards [(Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.ae
        (hw.fourier_fourierInv_ae_eq hwi)] with ξ hξ
      rw [Real.fourierInv_eq_fourier_neg, hξ]
    have h := ha.integral_bilin_fourierInv_eq hwi M.flip
    simp only [ContinuousLinearMap.flip_apply] at h
    rw [h, integral_congr_ae (hFw.mono fun ξ hξ ↦ by rw [hξ])]
    simpa using integral_neg_eq_self (fun ξ ↦ M (w ξ) (a (-ξ))) (volume : Measure V)
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  -- Approximate `a` by Schwartz data, jointly in `L¹` and in the `Lᵖ` norm of the inverse
  -- transforms; for Schwartz data the identity is the self-duality of the inverse transform.
  obtain ⟨s, hs1, hsp⟩ := ha.exists_schwartzMap_tendsto_eLpNorm_sub_and_fourierInv_sub hp hap
  have hFs (n : ℕ) : 𝓕⁻ (𝓕⁻ (s n : V → F)) = fun ξ ↦ s n (-ξ) := by
    ext ξ
    rw [Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourierInv_coe,
      ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  have heq (n : ℕ) : ∫ x, M (𝓕⁻ w x) (𝓕⁻ (s n : V → F) x) = ∫ ξ, M (w ξ) (s n (-ξ)) := by
    rw [hw.integral_bilin_fourierInv_eq (by simpa [SchwartzMap.fourierInv_coe] using
      (SchwartzMap.integrable (𝓕⁻ (s n)) : Integrable _ volume)) M, hFs]
  have hL : Tendsto (fun n ↦ ∫ x, M (𝓕⁻ w x) (𝓕⁻ (s n : V → F) x)) atTop
      (𝓝 (∫ x, M (𝓕⁻ w x) (𝓕⁻ a x))) :=
    tendsto_integral_clm_apply_of_tendsto_eLpNorm_sub (M.comp_memLp' hwq)
      (.of_forall fun n ↦ by
        simpa [SchwartzMap.fourierInv_coe] using
          SchwartzMap.memLp (𝓕⁻ (s n)) p (zero_lt_one.trans_le Fact.out).ne' volume) hap hsp
  have hR : Tendsto (fun n ↦ ∫ ξ, M (w ξ) (s n (-ξ))) atTop
      (𝓝 (∫ ξ, M (w ξ) (a (-ξ)))) := by
    refine tendsto_integral_clm_apply_of_integral_norm_sub (C := ‖M‖ * B)
      (M.continuous.comp_aestronglyMeasurable hw.1) (hwb.mono fun ξ hξ ↦ ?_)
      (.of_forall fun n ↦ (s n).integrable.comp_neg) ha.comp_neg ?_
    · exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hξ (norm_nonneg M))
    have h1 (n : ℕ) : ∫ ξ, ‖s n (-ξ) - a (-ξ)‖ =
        (eLpNorm ((s n : V → F) - a) 1 volume).toReal := by
      rw [integral_neg_eq_self (fun ξ ↦ ‖s n ξ - a ξ‖),
        eLpNorm_one_eq_lintegral_eNorm ((s n).integrable.sub ha).aestronglyMeasurable,
        ← integral_norm_eq_lintegral_eNorm ((s n).integrable.sub ha).aestronglyMeasurable]
      simp only [Pi.sub_apply]
    simpa only [h1, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hs1
  exact tendsto_nhds_unique (hL.congr fun n ↦ heq n) hR

end MeasureTheory.Integrable

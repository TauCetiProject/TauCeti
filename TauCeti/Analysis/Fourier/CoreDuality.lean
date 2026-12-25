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
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.LimitBound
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
transform need be integrable; the proof approximates `a` by Schwartz data. As a consequence,
restricting the data `v` of a test to a reflected set `-B` does not change its pairing with
`𝓕⁻ a` when `a` vanishes off `B`
(`MeasureTheory.Integrable.integral_fourierInv_apply_eq_indicator`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.2–5.3.
-/

public section

open MeasureTheory Filter
open scoped ENNReal FourierTransform Topology Pointwise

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
  have hint : Tendsto (fun n ↦ ∫ x, h x (𝓕⁻ (v n) x)) atTop (𝓝 (∫ x, h x (g x))) :=
    tendsto_integral_clm_apply_of_tendsto_eLpNorm_sub (p := ∞) (q := 1)
      (memLp_top_of_bound hh B hb) (.of_forall fun n ↦ memLp_one_iff_integrable.2 (hv n).2.1)
      (memLp_one_iff_integrable.2 hg) h1
  exact TauCeti.enorm_le_of_tendsto_of_tendsto_eLpNorm_sub hint hpv hC
    fun n ↦ htest (v n) (hv n).1 (hv n).2.1 (hv n).2.2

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
  let L := NormedSpace.inclusionInDoubleDual ℂ X
  -- `L.comp_memLp' hf` does not elaborate here: unifying the operator topology on
  -- `StrongDual ℂ X →L[ℂ] ℂ` with its norm topology exhausts the heartbeat budget.
  have hω : MemLp (fun x ↦ L (f x)) p volume :=
    hf.of_le (f := fun x ↦ L (f x))
      (L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (.of_forall fun x ↦ NormedSpace.double_dual_bound ℂ X (f x))
  have hint : Tendsto (fun n ↦ ∫ x, 𝓕⁻ (v n) x (f x)) atTop
      (𝓝 (∫ x, g x (f x))) := by
    simpa [L, NormedSpace.dual_def] using tendsto_integral_clm_apply_of_tendsto_eLpNorm_sub hω
      (.of_forall fun n ↦ (hv n).2.2) hgq hqv
  exact TauCeti.enorm_le_of_tendsto_of_tendsto_eLpNorm_sub hint hqv hC
    fun n ↦ htest (v n) (hv n).1 (hv n).2.1 (hv n).2.2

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
  have heq (n : ℕ) : ∫ x, M (𝓕⁻ w x) (𝓕⁻ (s n : V → F) x) = ∫ ξ, M (w (-ξ)) (s n ξ) := by
    rw [hw.integral_bilin_fourierInv_eq (by simpa [SchwartzMap.fourierInv_coe] using
      (SchwartzMap.integrable (𝓕⁻ (s n)) : Integrable _ volume)) M, hFs,
      ← integral_neg_eq_self (fun ξ ↦ M (w (-ξ)) (s n ξ))]
    simp only [neg_neg]
  have hL : Tendsto (fun n ↦ ∫ x, M (𝓕⁻ w x) (𝓕⁻ (s n : V → F) x)) atTop
      (𝓝 (∫ x, M (𝓕⁻ w x) (𝓕⁻ a x))) :=
    tendsto_integral_clm_apply_of_tendsto_eLpNorm_sub (M.comp_memLp' hwq)
      (.of_forall fun n ↦ by
        simpa [SchwartzMap.fourierInv_coe] using
          SchwartzMap.memLp (𝓕⁻ (s n)) p (zero_lt_one.trans_le Fact.out).ne' volume) hap hsp
  have hneg := (Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving
  have hR : Tendsto (fun n ↦ ∫ ξ, M (w (-ξ)) (s n ξ)) atTop
      (𝓝 (∫ ξ, M (w (-ξ)) (a ξ))) := by
    refine tendsto_integral_clm_apply_of_tendsto_eLpNorm_sub (p := ∞) (q := 1)
      (memLp_top_of_bound ((M.continuous.comp_aestronglyMeasurable hw.1).comp_quasiMeasurePreserving
        hneg) (‖M‖ * B) ?_) (.of_forall fun n ↦ memLp_one_iff_integrable.2 (s n).integrable)
      (memLp_one_iff_integrable.2 ha) hs1
    filter_upwards [hneg.ae hwb] with ξ hξ
    exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left hξ (norm_nonneg M))
  conv_rhs => rw [← integral_neg_eq_self]
  simpa only [neg_neg] using tendsto_nhds_unique (hL.congr heq) hR

/-- A bounded scalar frequency weight moves to the dual test with reflected frequency under
the bilinear pairing. Both inverse transforms on the primal side and the weighted dual test
lie in the stated conjugate Lebesgue spaces; they need not be integrable. -/
theorem integral_fourierInv_apply_smul_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {p q : ℝ≥0∞} [q.HolderConjugate p]
    {v : V → StrongDual ℂ X} (hv : Integrable v) {K : ℝ} (hvK : ∀ᵐ ξ, ‖v ξ‖ ≤ K)
    (hvq : MemLp (𝓕⁻ v) q volume) {w : V → ℂ} (hw : MemLp w ∞ volume)
    (hwvq : MemLp (𝓕⁻ (fun ξ ↦ w (-ξ) • v ξ)) q volume)
    {a : V → X} (ha : Integrable a) (hap : MemLp (𝓕⁻ a) p volume)
    (hwap : MemLp (𝓕⁻ (fun ξ ↦ w ξ • a ξ)) p volume) :
    ∫ x, 𝓕⁻ v x (𝓕⁻ (fun ξ ↦ w ξ • a ξ) x) =
      ∫ x, 𝓕⁻ (fun ξ ↦ w (-ξ) • v ξ) x (𝓕⁻ a x) := by
  have hwneg := hw.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hwv : Integrable (fun ξ ↦ w (-ξ) • v ξ) := hv.smul_of_top_right hwneg
  have hwvtop : MemLp (fun ξ ↦ w (-ξ) • v ξ) ∞ volume :=
    hwneg.smul (memLp_top_of_bound hv.aestronglyMeasurable K hvK)
  have hwvK : ∀ᵐ ξ, ‖w (-ξ) • v ξ‖ ≤ lpNorm (fun ξ ↦ w (-ξ) • v ξ) ∞ volume :=
    ae_le_lpNorm_exponent_top hwvtop
  have h₁ := hv.integral_bilin_fourierInv_fourierInv_eq hvK hvq
    (ha.smul_of_top_right hw) hwap (ContinuousLinearMap.id ℂ (StrongDual ℂ X))
  have h₂ := hwv.integral_bilin_fourierInv_fourierInv_eq hwvK hwvq ha hap
    (ContinuousLinearMap.id ℂ (StrongDual ℂ X))
  simp only [ContinuousLinearMap.id_apply, Pi.smul_def'] at h₁ h₂
  rw [h₁, h₂]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply]

/-- Restricting integrable, essentially bounded dual-valued frequency data `v` of an inverse
Fourier test to the reflected set `-B` does not change its pairing with the inverse transform of
integrable data `a` vanishing almost everywhere off `B`, provided the inverse transforms lie in
conjugate Lebesgue spaces. By Parseval's identity, the pairing matches the frequency `ξ` of the
test with the frequency `-ξ` of `𝓕⁻ a`. -/
theorem integral_fourierInv_apply_eq_indicator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {p q : ℝ≥0∞} [q.HolderConjugate p]
    {v : V → StrongDual ℂ X} (hv : Integrable v) {K : ℝ} (hvK : ∀ᵐ ξ, ‖v ξ‖ ≤ K)
    (hvq : MemLp (𝓕⁻ v) q volume) {B : Set V} (hB : MeasurableSet B)
    (hBq : MemLp (𝓕⁻ ((-B).indicator v)) q volume)
    {a : V → X} (ha : Integrable a) (hs : ∀ᵐ ξ, ξ ∉ B → a ξ = 0)
    (hap : MemLp (𝓕⁻ a) p volume) :
    ∫ x, 𝓕⁻ v x (𝓕⁻ a x) = ∫ x, 𝓕⁻ ((-B).indicator v) x (𝓕⁻ a x) := by
  let M := ContinuousLinearMap.id ℂ (StrongDual ℂ X)
  have hBK : ∀ᵐ ξ, ‖(-B).indicator v ξ‖ ≤ K := hvK.mono fun ξ hξ ↦
    (norm_indicator_le_norm_self v ξ).trans hξ
  have h₁ := hv.integral_bilin_fourierInv_fourierInv_eq hvK hvq ha hap M
  have h₂ := (hv.indicator hB.neg).integral_bilin_fourierInv_fourierInv_eq hBK hBq ha hap M
  simp only [M, ContinuousLinearMap.id_apply] at h₁ h₂
  rw [h₁, h₂]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure V)).quasiMeasurePreserving.ae
    hs] with ξ hξ
  by_cases hmem : ξ ∈ -B
  · rw [Set.indicator_of_mem hmem]
  · simp [Set.indicator_of_notMem hmem, hξ (by simpa using hmem)]

end MeasureTheory.Integrable

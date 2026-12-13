/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Mollifier
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The symbol norm is bounded by the Fourier multiplier norm

An estimate on the inverse Fourier transforms of integrable frequency data bounds the operator
norm of a locally Bochner integrable symbol almost everywhere. In fact, the same bound holds at
every operator-norm Lebesgue point of the symbol. This gives the essential symbol bound needed
to pass uniformly bounded multiplier estimates to limits.

The proof uses compactly supported smooth frequency packets concentrated at the prescribed
frequency. After rescaling, their outputs converge pointwise to a fixed scalar packet times the
symbol value. Fatou's lemma preserves the multiplier estimate, and the nonzero scalar packet
cancels. Operator-norm differentiation gives a single exceptional null set, even for
nonseparable Banach spaces. Every positive exponent, including infinity, is allowed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Function
open scoped ENNReal NNReal Topology FourierTransform SchwartzMap RealInnerProductSpace ContDiff

variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {m : V → E →L[ℂ] F} {p : ℝ≥0∞} {C : ℝ≥0}

omit [CompleteSpace F] in
private theorem packet_core_bound
    (h : ∀ g : V → E, Integrable g → MemLp (𝓕⁻ g) p →
      Integrable (fun ξ ↦ m ξ (g ξ)) →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume)
    (hp : p ≠ 0) (hm : LocallyIntegrable m volume)
    (φ : 𝓢(V, ℂ)) (hφc : HasCompactSupport (φ : V → ℂ)) (a : V)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    Integrable (fun ξ ↦ φ (ε⁻¹ • (ξ - a)) • m ξ) ∧
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (φ (ε⁻¹ • (ξ - a)) • x)) p volume ≤
        C * (eLpNorm (𝓕⁻ fun ξ ↦ φ (ε⁻¹ • (ξ - a))) p volume * ‖x‖ₑ) := by
  let ψ : V → ℂ := fun ξ ↦ φ (ε⁻¹ • (ξ - a))
  have hψc : HasCompactSupport ψ :=
    (hφc.comp_smul (inv_ne_zero hε.ne')).comp_homeomorph (Homeomorph.subRight a)
  have hψd : ContDiff ℝ ∞ ψ := φ.smooth'.comp
    ((contDiff_const.smul (contDiff_id.sub contDiff_const)))
  let Ψ : 𝓢(V, ℂ) := hψc.toSchwartzMap hψd
  have hΨ : (Ψ : V → ℂ) = ψ := funext (hψc.toSchwartzMap_toFun hψd)
  have hi := hm.integrable_smul_left_of_hasCompactSupport hψd.continuous hψc
  have heq : (𝓕⁻ fun ξ ↦ ψ ξ • x) = fun z ↦ 𝓕⁻ ψ z • x := by
    ext z
    simpa only [Real.fourierInv_eq_fourier_neg] using fourier_smul_const ψ x (-z)
  have hinput : MemLp (𝓕⁻ fun ξ ↦ ψ ξ • x) p := by
    rw [heq, ← hΨ, ← SchwartzMap.fourierInv_coe]
    apply (memLp_iff_eLpNorm_of_ne_zero hp).2
    rw [eLpNorm_smul_const]
    exact ENNReal.mul_lt_top ((𝓕⁻ Ψ : 𝓢(V, ℂ)).eLpNorm_lt_top p volume) (by finiteness)
  have hout : Integrable (fun ξ ↦ m ξ (ψ ξ • x)) := by
    simpa using (ContinuousLinearMap.apply ℂ F x).integrable_comp hi
  refine ⟨hi, ?_⟩
  simpa only [heq, eLpNorm_smul_const] using
    h (fun ξ ↦ ψ ξ • x) ((hΨ ▸ Ψ.integrable).smul_const x) hinput hout

omit [CompleteSpace F] in
private theorem packet_bound
    (h : ∀ g : V → E, Integrable g → MemLp (𝓕⁻ g) p →
      Integrable (fun ξ ↦ m ξ (g ξ)) →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume)
    (hp : p ≠ 0) (hm : LocallyIntegrable m volume)
    (φ : 𝓢(V, ℂ)) (hφc : HasCompactSupport (φ : V → ℂ)) (a : V)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    Integrable (fun ξ ↦ φ ξ • m (a + ε • ξ)) ∧
      eLpNorm (𝓕⁻ fun ξ ↦ φ ξ • m (a + ε • ξ) x) p volume ≤
        C * (eLpNorm (𝓕⁻ (φ : V → ℂ)) p volume * ‖x‖ₑ) := by
  obtain ⟨hi, hb⟩ := packet_core_bound h hp hm φ hφc a hε x
  have hs : Integrable (fun ξ ↦ φ ξ • m (a + ε • ξ)) := by
    simpa [inv_smul_smul₀ hε.ne'] using (hi.comp_add_left a).comp_smul hε.ne'
  refine ⟨hs, ?_⟩
  have hnormF (u : V → F) (hu : Integrable u) :
      eLpNorm (𝓕⁻ fun ξ ↦ u (ε⁻¹ • (ξ - a))) p volume =
        ENNReal.ofReal (ε ^ ((Module.finrank ℝ V : ℝ) - Module.finrank ℝ V / p.toReal)) *
          eLpNorm (𝓕⁻ u) p volume := by
    rw [funext (fourierInv_comp_sub_const (fun ξ ↦ u (ε⁻¹ • ξ)) a)]
    have hc := (hu.comp_smul (inv_ne_zero hε.ne')).continuous_fourierInv
    have hchar : Continuous (fun z : V ↦ 𝐞 ⟪a, z⟫) := by fun_prop
    exact (eLpNorm_congr_norm_ae (hchar.smul hc).aestronglyMeasurable
      hc.aestronglyMeasurable (ae_of_all _ fun z ↦ Circle.norm_smul _ _)).trans
      (eLpNorm_fourierInv_comp_inv_smul u hε p)
  have hnormScalar (u : V → ℂ) (hu : Integrable u) :
      eLpNorm (𝓕⁻ fun ξ ↦ u (ε⁻¹ • (ξ - a))) p volume =
        ENNReal.ofReal (ε ^ ((Module.finrank ℝ V : ℝ) - Module.finrank ℝ V / p.toReal)) *
          eLpNorm (𝓕⁻ u) p volume := by
    rw [funext (fourierInv_comp_sub_const (fun ξ ↦ u (ε⁻¹ • ξ)) a)]
    have hc := (hu.comp_smul (inv_ne_zero hε.ne')).continuous_fourierInv
    have hchar : Continuous (fun z : V ↦ 𝐞 ⟪a, z⟫) := by fun_prop
    exact (eLpNorm_congr_norm_ae (hchar.smul hc).aestronglyMeasurable
      hc.aestronglyMeasurable (ae_of_all _ fun z ↦ Circle.norm_smul _ _)).trans
      (eLpNorm_fourierInv_comp_inv_smul u hε p)
  have hout_eq : (fun ξ ↦ m ξ (φ (ε⁻¹ • (ξ - a)) • x)) =
      fun ξ ↦ (fun η ↦ φ η • m (a + ε • η) x) (ε⁻¹ • (ξ - a)) := by
    ext ξ
    simp [smul_inv_smul₀ hε.ne']
  rw [hout_eq, hnormF (fun η ↦ φ η • m (a + ε • η) x)
    ((ContinuousLinearMap.apply ℂ F x).integrable_comp hs),
    hnormScalar (φ : V → ℂ) φ.integrable] at hb
  have hscl : ENNReal.ofReal
      (ε ^ ((Module.finrank ℝ V : ℝ) - Module.finrank ℝ V / p.toReal)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.2 (Real.rpow_pos_of_pos hε _)
  exact (ENNReal.mul_le_mul_iff_right hscl ENNReal.ofReal_ne_top).1
    (by simpa only [mul_assoc, mul_left_comm (C : ℝ≥0∞)] using hb)

private theorem packet_limit_bound
    (h : ∀ g : V → E, Integrable g → MemLp (𝓕⁻ g) p →
      Integrable (fun ξ ↦ m ξ (g ξ)) →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume)
    (hp : p ≠ 0) (hm : LocallyIntegrable m volume)
    (φ : 𝓢(V, ℂ)) (hφc : HasCompactSupport (φ : V → ℂ)) {a : V}
    (ha : Tendsto (fun r ↦ ⨍ ξ in ball a r, ‖m ξ - m a‖) (𝓝[>] 0) (𝓝 0))
    (x : E) :
    eLpNorm (fun z ↦ 𝓕⁻ (φ : V → ℂ) z • m a x) p volume ≤
      C * (eLpNorm (𝓕⁻ (φ : V → ℂ)) p volume * ‖x‖ₑ) := by
  have hlim (z : V) := tendsto_fourierInv_smul_comp_add_smul_of_tendsto_average_norm_sub
    φ.continuous hφc (hm a) ha z
  have heval {ε : ℝ} (hε : 0 < ε) (z : V) :
      (𝓕⁻ (fun ξ ↦ φ ξ • m (a + ε • ξ)) z) x =
        𝓕⁻ (fun ξ ↦ φ ξ • m (a + ε • ξ) x) z := by
    rw [Real.fourierInv_eq, ContinuousLinearMap.integral_apply]
    · simp [Real.fourierInv_eq, Circle.smul_def]
    · simpa only [inner_neg_right, neg_neg]
        using (Real.fourierIntegral_convergent_iff (-z)).2
          (packet_bound h hp hm φ hφc a hε x).1
  refine Lp.eLpNorm_le_of_ae_tendsto (u := 𝓝[>] (0 : ℝ))
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
      (packet_bound h hp hm φ hφc a hε x).2)
    (fun ε ↦ ?_) (φ.integrable.continuous_fourierInv.smul continuous_const).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  · by_cases hi : Integrable (fun ξ ↦ φ ξ • m (a + ε • ξ) x)
    · exact hi.continuous_fourierInv.aestronglyMeasurable
    · rw [Real.fourierInv_eq_zero_of_not_integrable hi]
      exact aestronglyMeasurable_zero
  · exact (((ContinuousLinearMap.apply ℂ F x).continuous.tendsto _).comp (hlim z)).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ heval hε z)

/-- At every operator-norm Lebesgue point, a locally Bochner integrable symbol has operator norm
at most any finite bound on its full inverse Fourier core. No separability or reflexivity of
the fibres is required. -/
theorem norm_symbol_le_of_fourierInv_bound_of_tendsto_average_norm_sub
    (hp : p ≠ 0) (hm : LocallyIntegrable m volume)
    (h : ∀ g : V → E, Integrable g → MemLp (𝓕⁻ g) p →
      Integrable (fun ξ ↦ m ξ (g ξ)) →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume)
    {a : V} (ha : Tendsto (fun r ↦ ⨍ ξ in ball a r, ‖m ξ - m a‖)
      (𝓝[>] 0) (𝓝 0)) : ‖m a‖ ≤ C := by
  let b : ContDiffBump (0 : V) := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : 𝓢(V, ℂ) := b.lowPassSchwartz one_ne_zero
  have hφ : (φ : V → ℂ) = fun ξ ↦ (b ξ : ℂ) := by
    ext ξ
    simp [φ, ContDiffBump.lowPassSchwartz_apply]
  have hφc : HasCompactSupport (φ : V → ℂ) := by
    rw [hφ]
    exact b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφnorm : eLpNorm (𝓕⁻ (φ : V → ℂ)) p volume ≠ 0 := by
    intro hz
    have hae := (eLpNorm_eq_zero_iff hp).1 hz
    have hint : ∫ z, 𝓕⁻ (φ : V → ℂ) z = 0 := by
      simpa using integral_congr_ae hae
    rw [← SchwartzMap.fourierInv_coe, SchwartzMap.integral_fourierInv_eq_apply_zero] at hint
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [hφ, hb0] at hint
  refine (m a).opNorm_le_bound C.coe_nonneg fun x ↦ ?_
  have hb := packet_limit_bound h hp hm φ hφc ha x
  rw [eLpNorm_smul_const] at hb
  have hφfinite : eLpNorm (𝓕⁻ (φ : V → ℂ)) p volume ≠ (∞ : ℝ≥0∞) := by
    simpa only [← SchwartzMap.fourierInv_coe] using
      ((𝓕⁻ φ : 𝓢(V, ℂ)).eLpNorm_lt_top p volume).ne
  have hx : ‖m a x‖ₑ ≤ C * ‖x‖ₑ :=
    (ENNReal.mul_le_mul_iff_right hφnorm hφfinite).1
      (by simpa only [mul_left_comm (C : ℝ≥0∞)] using hb)
  simpa only [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (norm_nonneg x))] using hx

/-- The operator norm of a locally Bochner integrable symbol is almost everywhere bounded by
any finite bound on the full inverse Fourier core, at every positive exponent. -/
theorem ae_norm_symbol_le_of_fourierInv_bound (hp : p ≠ 0) (hm : LocallyIntegrable m volume)
    (h : ∀ g : V → E, Integrable g → MemLp (𝓕⁻ g) p →
      Integrable (fun ξ ↦ m ξ (g ξ)) →
      eLpNorm (𝓕⁻ fun ξ ↦ m ξ (g ξ)) p volume ≤ C * eLpNorm (𝓕⁻ g) p volume) :
    ∀ᵐ ξ, ‖m ξ‖ ≤ C := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_ball_norm_sub volume hm] with ξ hξ
  exact norm_symbol_le_of_fourierInv_bound_of_tendsto_average_norm_sub hp hm h hξ

end TauCeti

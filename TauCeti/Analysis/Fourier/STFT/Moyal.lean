/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mixed-window Moyal identity and STFT reconstruction

Plancherel applies to the windowed product for almost every position. Integrating over
positions gives Moyal's identity, with conjugate-linearity in the window. The resulting
bounded analysis map has a Hilbert adjoint implementing weak synthesis. For an integrable
coefficient, the synthesis integral converges in L².
See Gröchenig, *Foundations of Time-Frequency Analysis*, Theorem 3.2.1.

Combined with the pointwise bound `|V_g f| ≤ ‖g‖₂ ‖f‖₂`, the energy form of Moyal's identity
gives `‖g‖₂ ‖f‖₂ ≤ ‖V_g f‖₁` whenever the coefficient is integrable
(`TauCeti.TimeFrequencyAnalysis.norm_mul_norm_le_integral_norm_stft`).

Reconstruction also shows that the shifts act irreducibly: a bounded operator commuting with
every shift is the scalar `⟪g, T g⟫` for any unit window `g`
(`TauCeti.TimeFrequencyAnalysis.eq_smul_one_of_commute_shift`).
-/

public section

noncomputable section

open MeasureTheory Complex TauCeti
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "K" => Lp ℂ 2 (volume : Measure (E × E))

private def kernel (g f : H) (z : E × E) := f z.2 * conj (g (z.2 - z.1))

private theorem memLp_kernel (g f : H) : MemLp (kernel g f) 2 := by
  have hg := (Lp.memLp g).star.comp_measurePreserving volume.measurePreserving_neg
  have ht : MemLp (fun z : E × E ↦ f z.1 * star (g (-z.2))) 2 (volume.prod volume) :=
    (Lp.memLp f).mul_prod hg
  unfold kernel
  rw [Measure.volume_eq_prod E E]
  simpa only [Function.comp_def, neg_sub, starRingEnd_apply] using
    ht.comp_measurePreserving (measurePreserving_prod_sub_swap volume volume)

/-- Square integrability of the pointwise STFT for product Euclidean volume. -/
theorem memLp_stft (g f : H) : MemLp (stft g f) 2 := by
  have hm := (continuous_stft g f).aestronglyMeasurable (μ := volume)
  have hk := memLp_kernel g f
  have heq : eLpNorm (stft g f) 2 volume = eLpNorm (kernel g f) 2 volume := by
    rw [Measure.volume_eq_prod E E, eLpNorm_prod_eq_eLpNorm_eLpNorm hm,
      eLpNorm_prod_eq_eLpNorm_eLpNorm hk.aestronglyMeasurable]
    apply eLpNorm_congr_ae
    filter_upwards [hk.ae_memLp_prod_right] with x hx
    simp_rw [stft_eq_fourier]
    exact (integrable_mul_conj_comp_sub g f x).eLpNorm_fourier_two_eq hx
  simpa only [memLp_iff, inhmgELpNorm_eq_eLpNorm one_le_two, heq] using hk

private theorem integral_inner_stft_eq_kernel (h k g f : H) :
    ∫ z, ⟪stft h k z, stft g f z⟫_ℂ = ∫ z, ⟪kernel h k z, kernel g f z⟫_ℂ := by
  have h₁ := memLp_kernel h k
  have h₂ := memLp_kernel g f
  rw [Measure.volume_eq_prod E E, integral_prod _ ((memLp_stft h k).integrable_inner
    (𝕜 := ℂ) (memLp_stft g f)), integral_prod _ (h₁.integrable_inner (𝕜 := ℂ) h₂)]
  apply integral_congr_ae
  filter_upwards [h₁.ae_memLp_prod_right, h₂.ae_memLp_prod_right] with x hx hx'
  simp_rw [stft_eq_fourier]
  exact (integrable_mul_conj_comp_sub h k x).integral_inner_fourier_fourier hx
    (integrable_mul_conj_comp_sub g f x) hx'

/-- Mixed-window Moyal orthogonality. The order of the windows is reversed. -/
theorem integral_inner_stft (h k g f : H) :
    ∫ z, ⟪stft h k z, stft g f z⟫_ℂ = ⟪k, f⟫_ℂ * ⟪g, h⟫_ℂ := by
  rw [integral_inner_stft_eq_kernel]
  let F (z : E × E) := ⟪k z.1, f z.1⟫_ℂ * ⟪g (-z.2), h (-z.2)⟫_ℂ
  have hm : MeasurePreserving (fun z : E × E ↦ (z.2, z.1 - z.2)) volume volume :=
    measurePreserving_prod_sub_swap volume volume
  calc
    _ = ∫ z : E × E, F (z.2, z.1 - z.2) := by
      apply integral_congr_ae
      exact .of_forall fun z ↦ by simp [F, kernel, RCLike.inner_apply]; ring
    _ = ∫ z, F z := hm.integral_comp
      (MeasurableEquiv.prodComm.trans (MeasurableEquiv.shearSubRight E)).measurableEmbedding F
    _ = _ := by
      rw [L2.inner_def, L2.inner_def]
      rw [← integral_neg_eq_self (fun t ↦ ⟪g t, h t⟫_ℂ) volume]
      exact integral_prod_mul (μ := volume) (ν := volume) (fun t ↦ ⟪k t, f t⟫_ℂ)
        (fun t ↦ ⟪g (-t), h (-t)⟫_ℂ)

/-- The energy form of Moyal's identity: the squared modulus of the coefficient integrates to
`(‖g‖ ‖f‖)²`. -/
theorem integral_norm_stft_sq (g f : H) : ∫ z, ‖stft g f z‖ ^ 2 = (‖g‖ * ‖f‖) ^ 2 := by
  have h := integral_inner_stft g f g f
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  rw [h]
  ring

/-- The coefficient vanishes identically only when the window or the signal is zero. -/
@[simp] theorem stft_eq_zero_iff {g f : H} : stft g f = 0 ↔ g = 0 ∨ f = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsq := integral_norm_stft_sq g f
    simp only [h, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero] at hsq
    simpa [eq_comm (a := (0 : ℝ)), mul_eq_zero] using hsq
  · rintro (rfl | rfl) <;> ext z <;> simp

/-- If the coefficient `V_g f` is integrable, its `L¹` norm dominates `‖g‖₂ ‖f‖₂`. This combines
Moyal's identity `‖V_g f‖₂ = ‖g‖₂ ‖f‖₂` with the pointwise bound `|V_g f| ≤ ‖g‖₂ ‖f‖₂`. -/
theorem norm_mul_norm_le_integral_norm_stft {g f : H} (hgf : Integrable (stft g f)) :
    ‖g‖ * ‖f‖ ≤ ∫ z, ‖stft g f z‖ := by
  have hN : 0 ≤ ‖g‖ * ‖f‖ := by positivity
  have hsq : (‖g‖ * ‖f‖) ^ 2 ≤ (‖g‖ * ‖f‖) * ∫ z, ‖stft g f z‖ := by
    rw [← integral_norm_stft_sq, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) (hgf.norm.const_mul _)
      (.of_forall fun z ↦ ?_)
    dsimp only
    rw [sq]
    exact mul_le_mul_of_nonneg_right (norm_stft_le g f z) (norm_nonneg _)
  rcases hN.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact integral_nonneg fun _ ↦ norm_nonneg _
  · exact le_of_mul_le_mul_left (by rwa [sq] at hsq) hpos

private theorem inner_toLp_stft (h k g f : H) :
    ⟪(memLp_stft h k).toLp _, (memLp_stft g f).toLp _⟫_ℂ = ⟪k, f⟫_ℂ * ⟪g, h⟫_ℂ :=
  (L2.toLp_inner_of_ae_eq (𝕜 := ℂ) (memLp_stft h k) (memLp_stft g f).coeFn_toLp).trans
    (integral_inner_stft h k g f)

private theorem norm_toLp_stft (g f : H) : ‖(memLp_stft g f).toLp _‖ = ‖g‖ * ‖f‖ := by
  have h := inner_toLp_stft g f g f
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  nlinarith [norm_nonneg ((memLp_stft g f).toLp _), mul_nonneg (norm_nonneg g) (norm_nonneg f)]

/-- STFT analysis with a fixed window, as a bounded linear map into phase-space L². -/
def analysis (g : H) : H →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_stft g f).toLp _
      map_add' := fun f k ↦ by
        rw [← MemLp.toLp_add]
        apply MemLp.toLp_congr
        exact .of_forall fun z ↦ by simp [stft_add_right]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        apply MemLp.toLp_congr
        exact .of_forall fun z ↦ by simp }
    ‖g‖ fun f ↦ (norm_toLp_stft g f).le

private theorem analysis_apply (g f : H) : analysis g f = (memLp_stft g f).toLp _ := by
  simp only [analysis, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- The analysis map is represented by the continuous pointwise coefficient. -/
theorem coeFn_analysis (g f : H) : ⇑(analysis g f) =ᵐ[volume] stft g f := by
  rw [analysis_apply]
  exact (memLp_stft g f).coeFn_toLp

/-- Analysis is additive in its window. -/
theorem analysis_add (g h : H) : analysis (g + h) = analysis g + analysis h := by
  ext f : 1
  apply Lp.ext
  filter_upwards [coeFn_analysis (g + h) f, Lp.coeFn_add (analysis g f) (analysis h f),
    coeFn_analysis g f, coeFn_analysis h f] with z hsum hadd hg hh
  simp only [add_apply, hsum, hadd, Pi.add_apply, hg, hh, stft_add_left]

/-- Scaling the window scales the analysis operator by the conjugate scalar. -/
@[simp] theorem analysis_smul (c : ℂ) (g : H) : analysis (c • g) = conj c • analysis g := by
  ext f : 1
  apply Lp.ext
  filter_upwards [coeFn_analysis (c • g) f, Lp.coeFn_smul (conj c) (analysis g f),
    coeFn_analysis g f] with z hscaled hsmul hg
  simp only [smul_apply, hscaled, hsmul, Pi.smul_apply, smul_eq_mul, hg,
    stft_smul_left]

/-- Analysis scales the signal norm by the window norm. -/
@[simp] theorem norm_analysis (g f : H) : ‖analysis g f‖ = ‖g‖ * ‖f‖ := by
  rw [analysis_apply, norm_toLp_stft]

/-- A unit window gives an isometric analysis operator. -/
theorem isometry_analysis {g : H} (hg : ‖g‖ = 1) : Isometry (analysis g) :=
  AddMonoidHomClass.isometry_of_norm _ fun f ↦ by simp [hg]

@[simp] theorem analysis_zero : analysis (0 : H) = 0 := by
  ext f : 1
  exact norm_eq_zero.mp (by simp)

/-- Moyal orthogonality for the bundled analysis operators. -/
theorem inner_analysis (h k g f : H) :
    ⟪analysis h k, analysis g f⟫_ℂ = ⟪k, f⟫_ℂ * ⟪g, h⟫_ℂ := by
  rw [analysis_apply, analysis_apply, inner_toLp_stft]

/-- Weak synthesis against an arbitrary test signal. -/
theorem inner_adjoint_analysis (g k : H) (F : K) :
    ⟪k, (analysis g).adjoint F⟫_ℂ = ∫ z, ⟪stft g k z, F z⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right, analysis_apply]
  exact L2.toLp_inner_of_ae_eq (memLp_stft g k) (Filter.EventuallyEq.refl _ ⇑F)

/-- Mixed-window reconstruction by synthesis after analysis. -/
theorem adjoint_analysis_analysis (g h f : H) :
    (analysis h).adjoint (analysis g f) = ⟪g, h⟫_ℂ • f := by
  apply ext_inner_left ℂ
  intro k
  rw [ContinuousLinearMap.adjoint_inner_right, inner_analysis, inner_smul_right, mul_comm]

/-- An integrable weight gives an absolutely convergent superposition of shifts. -/
theorem integrable_smul_shift {a : E × E → ℂ} (ha : Integrable a) (g : H) :
    Integrable fun z ↦ a z • shift z g :=
  ha.smul_bdd_of_continuous ‖g‖ (continuous_shift g) (.of_forall fun z ↦ ((shift z).norm_map g).le)

/-- Testing a superposition of shifts against a signal `k` integrates the weight against the
conjugate of `V_g k`. -/
theorem inner_integral_smul_shift (g k : H) {a : E × E → ℂ} (ha : Integrable a) :
    ⟪k, ∫ z, a z • shift z g⟫_ℂ = ∫ z, ⟪stft g k z, a z⟫_ℂ := by
  rw [← integral_inner (integrable_smul_shift ha g)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [inner_smul_right, stft_apply, inner_conj_symm, RCLike.inner_apply]

/-- On L¹ ∩ L², integrating the shifted window agrees with the adjoint analysis map. -/
theorem integral_smul_shift_eq_adjoint_analysis (g : H) {a : E × E → ℂ}
    (ha : Integrable a)
    {F : Lp ℂ 2 (volume : Measure (E × E))} (hF : ⇑F =ᵐ[volume] a) :
    (∫ z, a z • shift z g) = (analysis g).adjoint F := by
  refine ext_inner_left ℂ fun k ↦ ?_
  rw [inner_integral_smul_shift g k ha, inner_adjoint_analysis]
  refine integral_congr_ae ?_
  filter_upwards [hF] with z hz
  rw [hz]

/-- Strong mixed-window reconstruction in L² for integrable coefficients. -/
theorem integral_stft_smul_shift {g f : H} (hgf : Integrable (stft g f)) (h : H) :
    (∫ z, stft g f z • shift z h) = ⟪g, h⟫_ℂ • f := by
  rw [integral_smul_shift_eq_adjoint_analysis _ hgf (coeFn_analysis _ _), adjoint_analysis_analysis]

/-- **The commutant of the shifts consists of scalars.** A bounded operator `T` on `L²(E)` with
`T (shift z f) = shift z (T f)` for every `z` and `f` is the scalar `⟪g, T g⟫` for every unit
vector `g`. -/
theorem eq_smul_one_of_commute_shift (T : H →L[ℂ] H)
    (hT : ∀ z f, T (shift z f) = shift z (T f)) {g : H} (hg : ‖g‖ = 1) :
    T = ⟪g, T g⟫_ℂ • 1 := by
  -- `T` carries synthesis with the window `g` to synthesis with the window `T g`, as
  -- `stft g (T* k) = stft (T g) k`.
  have hsyn (F : K) : T ((analysis g).adjoint F) = (analysis (T g)).adjoint F := by
    refine ext_inner_left ℂ fun k ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
    congr 1
    refine Lp.ext ?_
    filter_upwards [coeFn_analysis g (T.adjoint k), coeFn_analysis (T g) k] with z h1 h2
    rw [h1, h2, stft_apply, stft_apply, ContinuousLinearMap.adjoint_inner_right, hT]
  -- Reconstruction `f = (analysis g)* (analysis g f)` for the unit window `g`.
  have hrec (f : H) : (analysis g).adjoint (analysis g f) = f := by
    rw [adjoint_analysis_analysis, inner_self_eq_norm_sq_to_K, hg]
    simp
  ext1 f
  calc T f = T ((analysis g).adjoint (analysis g f)) := by rw [hrec]
    _ = ⟪g, T g⟫_ℂ • f := by rw [hsyn, adjoint_analysis_analysis]
    _ = (⟪g, T g⟫_ℂ • (1 : H →L[ℂ] H)) f := by simp

/-- A nonzero window pairing yields a left inverse for analysis after rescaling synthesis. -/
theorem inv_inner_smul_adjoint_analysis_analysis (g h f : H) (hgh : ⟪g, h⟫_ℂ ≠ 0) :
    (⟪g, h⟫_ℂ)⁻¹ • (analysis h).adjoint (analysis g f) = f := by
  simp [adjoint_analysis_analysis, smul_smul, hgh]

end TauCeti.TimeFrequencyAnalysis

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger.Invariance
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.ZeroAtInftyRepresentative
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Continuous representatives of Feichtinger signals

Gaussian reconstruction gives a canonical representative of each signal in Feichtinger's
algebra. It vanishes at infinity and is integrable. The two inclusions are bounded by the
supremum norm and the integral norm of the unit Gaussian, respectively.

See Jakobsen, *On a (no longer) new Segal algebra*, Lemma 4.17, pp. 22–23.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace ZeroAtInfty

namespace TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "S₀" => FeichtingerAlgebra E
local notation "G" => TimeFrequencyAnalysis.unitGaussian E
local notation "γ" => SchwartzMap.toLp (TimeFrequencyAnalysis.unitGaussian E) 2 (volume : Measure E)

private def atom (f : S₀) (z : E × E) (t : E) : ℂ :=
  stft γ f.toL2 z * ((Real.fourierChar ⟪t, z.2⟫_ℝ : ℂ) * G (t - z.1))

private theorem continuous_atom (f : S₀) : Continuous (Function.uncurry (atom f)) :=
  ((continuous_stft _ _).comp continuous_fst).mul
    ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_snd.inner (continuous_snd.comp continuous_fst)))).mul
        ((G).continuous.comp (continuous_snd.sub (continuous_fst.comp continuous_fst))))

private theorem norm_atom (f : S₀) (z : E × E) (t : E) :
    ‖atom f z t‖ = ‖stft γ f.toL2 z‖ * ‖G (t - z.1)‖ := by
  rw [atom, norm_mul, norm_mul, Circle.norm_coe, one_mul]

private theorem norm_atom_le (f : S₀) (t : E) :
    ∀ᵐ z ∂volume, ‖atom f z t‖ ≤ ‖(G).toZeroAtInfty‖ * ‖stft γ f.toL2 z‖ := by
  refine .of_forall fun z ↦ ?_
  rw [norm_atom, mul_comm]
  exact mul_le_mul_of_nonneg_right ((G).toZeroAtInfty.norm_coe_le_norm _) (norm_nonneg _)

/-- The pointwise Gaussian reconstruction integral converges absolutely at every point. -/
theorem integrable_repr_integrand (f : S₀) (t : E) :
    Integrable fun z ↦ stft γ f.toL2 z *
      ((Real.fourierChar ⟪t, z.2⟫_ℝ : ℂ) * G (t - z.1)) :=
  (f.integrable_stft.norm.const_mul ‖(G).toZeroAtInfty‖).mono'
    ((continuous_atom f).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (norm_atom_le f t)

private theorem atom_zero_at_infty (f : S₀) (z : E × E) :
    Tendsto (atom f z) (cocompact E) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_atom]
  have h : Tendsto (fun t ↦ G (t - z.1)) (cocompact E) (𝓝 0) :=
    (zero_at_infty G).comp (Homeomorph.subRight z.1).isClosedEmbedding.tendsto_cocompact
  simpa only [norm_zero, mul_zero] using h.norm.const_mul ‖stft γ f.toL2 z‖

private def representative (f : S₀) : C₀(E, ℂ) where
  toFun t := ∫ z, atom f z t
  continuous_toFun := continuous_of_dominated
    (fun t ↦ (integrable_repr_integrand f t).aestronglyMeasurable) (norm_atom_le f)
    (f.integrable_stft.norm.const_mul _)
    (.of_forall fun z ↦ (continuous_atom f).comp (continuous_const.prodMk continuous_id))
  zero_at_infty' := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (F := fun t z ↦ atom f z t) (f := fun _ ↦ (0 : ℂ)) (l := cocompact E)
      (fun z ↦ ‖(G).toZeroAtInfty‖ * ‖stft γ f.toL2 z‖)
      (.of_forall fun t ↦ (integrable_repr_integrand f t).aestronglyMeasurable)
      (.of_forall (norm_atom_le f)) (f.integrable_stft.norm.const_mul _)
      (.of_forall (atom_zero_at_infty f))
    simpa only [integral_zero] using h

private theorem coeFn_toL2_representative (f : S₀) :
    ⇑f.toL2 =ᵐ[volume] representative f := by
  have h := (integrable_smul_shift f.integrable_stft γ).coeFn_integral_Lp
    (X := atom f) (continuous_atom f).aestronglyMeasurable
  rw [integral_stft_smul_shift f.integrable_stft, inner_self_eq_norm_sq_to_K,
    norm_toLp_unitGaussian] at h
  simp only [RCLike.ofReal_one, one_pow, one_smul] at h
  refine h (.of_forall fun z ↦ ?_)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [coeFn_shift z γ,
    (measurePreserving_sub_right volume z.1).quasiMeasurePreserving.ae_eq_comp
      ((G).coeFn_toLp (p := 2) (by simp))] with t ht he
  rw [Pi.smul_apply, smul_eq_mul, ht, atom]
  exact congrArg (fun c ↦ stft γ f.toL2 z * ((Real.fourierChar ⟪t, z.2⟫_ℝ : ℂ) * c)) he

private theorem norm_representative_le (f : S₀) :
    ‖representative f‖ ≤ ‖(G).toZeroAtInfty‖ * ‖f‖ := by
  refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun t ↦ ?_
  rw [norm_eq_integral_norm_stft f, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (f.integrable_stft.norm.const_mul _) (norm_atom_le f t)

private def representativeₗ : S₀ →ₗ[ℂ] C₀(E, ℂ) :=
  zeroAtInftyRepresentativeₗ (μ := volume) (f := fun f : S₀ ↦ ⇑f.toL2)
    (fun f ↦ ⟨representative f, coeFn_toL2_representative f⟩)
    (fun f g ↦ by rw [toL2_add]; exact Lp.coeFn_add _ _)
    (fun c f ↦ by rw [toL2_smul]; exact Lp.coeFn_smul _ _)

private theorem representativeₗ_apply (f : S₀) : representativeₗ f = representative f := by
  rw [representativeₗ, zeroAtInftyRepresentativeₗ_eq_iff]
  exact coeFn_toL2_representative f

/-- The unique representative continuous on the whole space and vanishing at infinity. -/
def repr : S₀ →L[ℂ] C₀(E, ℂ) :=
  representativeₗ.mkContinuous ‖(G).toZeroAtInfty‖ fun f ↦ by
    rw [representativeₗ_apply]
    exact norm_representative_le f

private theorem repr_eq_representative (f : S₀) : repr f = representative f := by
  rw [repr, LinearMap.mkContinuous_apply, representativeₗ_apply]

/-- Gaussian reconstruction evaluates the representative at each point. -/
theorem repr_apply (f : S₀) (t : E) :
    repr f t = ∫ z, stft γ f.toL2 z *
      ((Real.fourierChar ⟪t, z.2⟫_ℝ : ℂ) * G (t - z.1)) := by
  rw [repr_eq_representative]
  rfl

/-- The continuous representative agrees with the original signal almost everywhere. -/
theorem coeFn_toL2 (f : S₀) : ⇑f.toL2 =ᵐ[volume] repr f := by
  rw [repr, LinearMap.mkContinuous_apply, representativeₗ]
  exact ae_eq_zeroAtInftyRepresentativeₗ (𝕜 := ℂ) (μ := volume)
    (f := fun u : S₀ ↦ ⇑u.toL2) _ _ _ f

/-- Any continuous function representing the same signal agrees everywhere. -/
theorem repr_eq_of_ae_eq (f : S₀) {u : E → ℂ} (hu : Continuous u) (h : ⇑f.toL2 =ᵐ[volume] u) :
    ⇑(repr f) = u :=
  Measure.eq_of_ae_eq ((coeFn_toL2 f).symm.trans h) (repr f).continuous hu

/-- The continuous representative of a shift is the modulation of the translated representative. -/
@[simp] theorem repr_shift_apply (z : E × E) (f : S₀) (t : E) :
    repr (shift z f) t = (Real.fourierChar ⟪t, z.2⟫_ℝ : ℂ) * repr f (t - z.1) := by
  refine congrFun (repr_eq_of_ae_eq (shift z f)
    (u := fun x ↦ (Real.fourierChar ⟪x, z.2⟫_ℝ : ℂ) * repr f (x - z.1)) ?_ ?_) t
  · exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))).mul
        ((repr f).continuous.comp (continuous_id.sub continuous_const))
  · rw [toL2_shift]
    refine (coeFn_shift z f.toL2).trans ?_
    filter_upwards [(measurePreserving_sub_right volume z.1).quasiMeasurePreserving.ae
      (coeFn_toL2 f)] with x hx
    exact congrArg (_ * ·) hx

/-- The embedding into the continuous functions vanishing at infinity is injective. -/
theorem repr_injective : Function.Injective (repr (E := E)) := by
  intro f g h
  apply toL2_injective
  apply Lp.ext
  exact (coeFn_toL2 f).trans (h.symm ▸ (coeFn_toL2 g).symm)

/-- Uniform bound for the continuous representative. -/
theorem norm_repr_le (f : S₀) : ‖repr f‖ ≤ ‖(G).toZeroAtInfty‖ * ‖f‖ := by
  rw [repr_eq_representative]
  exact norm_representative_le f

private theorem integral_norm_atom (f : S₀) (z : E × E) :
    (∫ t, ‖atom f z t‖) = ‖stft γ f.toL2 z‖ * ‖(G).toLp 1 volume‖ := by
  simp_rw [norm_atom, integral_const_mul, SchwartzMap.norm_toLp_one]
  rw [integral_sub_right_eq_self (fun t ↦ ‖G t‖)]

private theorem integrable_atom (f : S₀) :
    Integrable (Function.uncurry (atom f)) (volume.prod volume) := by
  rw [integrable_prod_iff (continuous_atom f).aestronglyMeasurable]
  simp only [Function.uncurry_apply_pair, integral_norm_atom]
  refine ⟨.of_forall fun z ↦ ?_, f.integrable_stft.norm.mul_const _⟩
  have hc : Continuous (atom f z) := (continuous_atom f).comp
    (continuous_const.prodMk continuous_id)
  rw [← integrable_norm_iff hc.aestronglyMeasurable]
  simp only [norm_atom]
  exact ((G).integrable.norm.comp_sub_right z.1).const_mul _

/-- The continuous representative is absolutely integrable. -/
theorem integrable_repr (f : S₀) : Integrable (repr f) := by
  rw [repr_eq_representative]
  exact (integrable_atom f).integral_prod_right

/-- Representatives commute with complex conjugation. -/
@[simp] theorem repr_star (f : S₀) : repr (star f) = star (repr f) := by
  apply DFunLike.coe_injective
  apply repr_eq_of_ae_eq _ (map_continuous _)
  rw [toL2_star, ZeroAtInftyContinuousMap.coe_star]
  exact (Lp.coeFn_star f.toL2).trans (coeFn_toL2 f).star

/-- Parity reflects the continuous representative across the origin. -/
@[simp] theorem repr_parity_apply (f : S₀) (t : E) : repr (parity f) t = repr f (-t) := by
  refine congrFun (repr_eq_of_ae_eq (parity f) (u := fun x ↦ repr f (-x))
    ((repr f).continuous.comp continuous_neg) ?_) t
  rw [toL2_parity]
  exact (TauCeti.coeFn_negLpₗᵢ (𝕜 := ℂ) f.toL2).trans
    ((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp (coeFn_toL2 f))

/-- On continuous representatives the Fourier isometry is the Fourier integral. -/
@[simp] theorem coe_repr_fourier (f : S₀) : ⇑(repr (𝓕 f)) = 𝓕 (⇑(repr f)) := by
  apply repr_eq_of_ae_eq _ (integrable_repr f).continuous_fourier
  have hm := (Lp.memLp f.toL2).ae_eq (coeFn_toL2 f)
  rw [toL2_fourier, Lp.ext ((coeFn_toL2 f).trans hm.coeFn_toLp.symm)]
  exact (integrable_repr f).coeFn_fourier_toLp hm

/-- The inverse Fourier isometry agrees with the inverse Fourier integral on representatives. -/
@[simp] theorem coe_repr_fourierInv (f : S₀) : ⇑(repr (𝓕⁻ f)) = 𝓕⁻ (⇑(repr f)) := by
  obtain ⟨f, rfl⟩ := (fourierTransformₗᵢ E).surjective f
  rw [fourierTransformₗᵢ_apply, FourierTransform.fourierInv_fourier_eq, coe_repr_fourier]
  have hc : Continuous ⇑(repr f) := (repr f).continuous
  exact (hc.fourierInv_fourier_eq (integrable_repr f)
    (by rw [← coe_repr_fourier]; exact integrable_repr _)).symm

/-- In positive dimension no nonzero constant signal lies in Feichtinger's algebra. -/
theorem repr_ne_const [Nontrivial E] (f : S₀) {c : ℂ} (hc : c ≠ 0) :
    ⇑(repr f) ≠ fun _ ↦ c := by
  intro hf
  have h := integrable_repr f
  simp [hf, integrable_const_iff, hc, isFiniteMeasure_iff] at h

/-- The integral norm of a signal is at most that of its Gaussian window times the
Feichtinger norm. -/
theorem integral_norm_repr_le (f : S₀) :
    (∫ t, ‖repr f t‖) ≤ ‖(G).toLp 1 volume‖ * ‖f‖ := by
  calc
    _ ≤ ∫ t, ∫ z, ‖atom f z t‖ := integral_mono (integrable_repr f).norm
      (integrable_atom f).integral_norm_prod_right (fun t ↦ by
        rw [repr_apply]
        exact norm_integral_le_integral_norm _)
    _ = _ := by
      rw [← integral_integral_swap (f := fun z t ↦ ‖atom f z t‖) (integrable_atom f).norm]
      simp_rw [integral_norm_atom, integral_mul_const, ← norm_eq_integral_norm_stft f, mul_comm]

/-- The inclusion into `L¹(E)` of the signal itself, as distinct from the coefficient
map `toL1` into `L¹(E × E)`. -/
def reprL1 : S₀ →L[ℂ] Lp ℂ 1 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (integrable_repr f).toL1 _
      map_add' := fun f g ↦ by
        rw [← Integrable.toL1_add]
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (.of_forall fun t ↦ by simp)
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← Integrable.toL1_smul']
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (.of_forall fun t ↦ by simp) }
    ‖(G).toLp 1 volume‖ fun f ↦
      (L1.norm_of_fun_eq_integral_norm (integrable_repr f)).trans_le (integral_norm_repr_le f)

/-- The `L¹` class is represented by the same continuous function as the `L²` class. -/
theorem coeFn_reprL1 (f : S₀) : ⇑(reprL1 f) =ᵐ[volume] repr f :=
  (integrable_repr f).coeFn_toL1

/-- The inclusion into `L¹` is injective. -/
theorem reprL1_injective : Function.Injective (reprL1 (E := E)) := by
  intro f g h
  apply toL2_injective
  apply Lp.ext
  exact ((coeFn_toL2 f).trans (coeFn_reprL1 f).symm).trans
    (h.symm ▸ (coeFn_reprL1 g).trans (coeFn_toL2 g).symm)

/-- The signal’s `L¹` norm is bounded by the Gaussian integral norm times its Feichtinger norm. -/
theorem norm_reprL1_le (f : S₀) : ‖reprL1 f‖ ≤ ‖(G).toLp 1 volume‖ * ‖f‖ :=
  (L1.norm_of_fun_eq_integral_norm (integrable_repr f)).trans_le (integral_norm_repr_le f)

/-- The continuous representative of the Gaussian is the normalized Schwartz function. -/
@[simp] theorem repr_unitGaussian : repr (unitGaussian E) = (G).toZeroAtInfty := by
  apply DFunLike.coe_injective
  rw [funext (G).toZeroAtInfty_apply]
  apply repr_eq_of_ae_eq _ (G).continuous
  rw [toL2_unitGaussian]
  exact (G).coeFn_toLp two_ne_zero

/-- The inclusion into `L¹` sends the Gaussian to its ordinary `L¹` class. -/
@[simp] theorem reprL1_unitGaussian : reprL1 (unitGaussian E) = (G).toLp 1 volume := by
  apply Lp.ext
  refine (coeFn_reprL1 _).trans ?_
  rw [repr_unitGaussian, funext (G).toZeroAtInfty_apply]
  exact ((G).coeFn_toLp one_ne_zero).symm

/-- Time-frequency shifts vary continuously in the uniform norm. -/
theorem continuous_repr_shift (f : S₀) : Continuous fun z ↦ repr (shift z f) :=
  repr.continuous.comp (continuous_shift f)

/-- Time-frequency shifts vary continuously in the integral norm. -/
theorem continuous_reprL1_shift (f : S₀) : Continuous fun z ↦ reprL1 (shift z f) :=
  reprL1.continuous.comp (continuous_shift f)

end TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra

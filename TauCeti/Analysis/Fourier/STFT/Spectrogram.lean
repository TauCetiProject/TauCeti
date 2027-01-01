/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Symplectic
public import TauCeti.Analysis.Fourier.STFT.Ambiguity
import TauCeti.Analysis.InnerProductSpace.Complex.Basic

/-!
# Mixed spectrograms

The symplectic Fourier transform of a product of STFT coefficients, the second
conjugated, is a product of ambiguity functions. The identity holds at every
point for the integral transform and in L² for the unitary transform.
At equal signals and equal windows it recovers the spectrogram formula.

Compare Bartusel, *Injectivity conditions for STFT phase retrieval on ℤ, ℤ_d
and ℝᵈ*, Theorem 2.2.3, pp. 7–8, at ordinary frequency `(ω, -x)`. Our ambiguity
functions include a centering phase, which cancels in the product.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

/-- Shifting both arguments of the STFT gives modulation by the symplectic character. -/
theorem stft_shift_shift (g f : H) (z w : E × E) :
    stft (shift z g) (shift z f) w = (Real.fourierChar (sigma z w) : ℂ) * stft g f w := by
  have h : shift w (shift z g) = (Real.fourierChar (-sigma z w) : ℂ) •
      shift z (shift w g) := by
    rw [shift_shift, shift_shift, add_comm w, smul_smul, ← Circle.coe_mul,
      ← AddChar.map_add_eq_mul, sigma_apply, real_inner_comm z.2 w.1]
    ring_nf
  rw [stft_apply, h, inner_smul_left, LinearIsometry.inner_map_map, stft_apply,
    AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj, inv_inv]

/-- The phases relating centered and uncentered coefficients cancel in a mixed product. -/
theorem ambiguity_mul_conj_ambiguity (f h g k : H) (z : E × E) :
    ambiguity f h z * conj (ambiguity g k z) = stft h f z * conj (stft k g z) := by
  rw [← RCLike.inner_apply, ← RCLike.inner_apply, ambiguity_eq_stft, ambiguity_eq_stft,
    ← smul_eq_mul, ← smul_eq_mul]
  exact inner_smul_smul_of_norm_eq_one (Circle.norm_coe _) _ _

/-- A mixed spectrogram is integrable by Cauchy–Schwarz. -/
theorem integrable_stft_mul_conj_stft (f h g k : H) :
    Integrable (fun w ↦ stft g f w * conj (stft k h w)) :=
  (memLp_stft g f).integrable_mul (memLp_stft k h).star

/-- A mixed spectrogram is square integrable since STFT coefficients are bounded. -/
theorem memLp_stft_mul_conj_stft (f h g k : H) :
    MemLp (fun w ↦ stft g f w * conj (stft k h w)) 2 :=
  (memLp_top_of_bound (continuous_stft g f).aestronglyMeasurable _
    (Filter.Eventually.of_forall (norm_stft_le g f))).fun_mul (memLp_stft k h).star

/-- Mixed spectrogram identity at every point of phase space. -/
theorem symplecticFourier_mul_stft_conj_stft (f h g k : H) (z : E × E) :
    symplecticFourierIntegral (fun w ↦ stft g f w * conj (stft k h w)) z =
      ambiguity f h z * conj (ambiguity g k z) := by
  rw [ambiguity_mul_conj_ambiguity, stft_apply, stft_apply, inner_conj_symm,
    ← integral_inner_stft, symplecticFourierIntegral_apply]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, stft_shift_shift, map_mul, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, mul_assoc, mul_comm (conj (stft k h w))]

/-- The ambiguity product represents the L² symplectic Fourier transform. -/
theorem coeFn_symplecticFourier_mul_stft_conj_stft (f h g k : H) :
    ⇑(symplecticFourier ((memLp_stft_mul_conj_stft f h g k).toLp _)) =ᵐ[volume]
      fun z ↦ ambiguity f h z * conj (ambiguity g k z) := by
  have he := (memLp_stft_mul_conj_stft f h g k).coeFn_toLp
  have hi := (integrable_stft_mul_conj_stft f h g k).congr he.symm
  refine (coeFn_symplecticFourier _ hi).trans (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← symplecticFourier_mul_stft_conj_stft, symplecticFourierIntegral_apply,
    symplecticFourierIntegral_apply]
  exact integral_congr_ae (he.mul .rfl)

/-- Mixed spectrogram identity in L², with the two middle arguments interchanged. -/
theorem symplecticFourier_toLp_stft_mul_conj_stft (f h g k : H) :
    symplecticFourier ((memLp_stft_mul_conj_stft f h g k).toLp _) =
      (memLp_stft_mul_conj_stft f g h k).toLp _ := by
  apply Lp.ext
  refine (coeFn_symplecticFourier_mul_stft_conj_stft f h g k).trans ?_
  simp_rw [ambiguity_mul_conj_ambiguity]
  exact (memLp_stft_mul_conj_stft f g h k).coeFn_toLp.symm

/-- The symplectic Fourier transform of the spectrogram of `f` with window `g`. -/
theorem symplecticFourierIntegral_norm_stft_sq (g f : H) (z : E × E) :
    symplecticFourierIntegral (fun w ↦ (‖stft g f w‖ : ℂ) ^ 2) z =
      ambiguity f f z * conj (ambiguity g g z) := by
  simpa only [Complex.mul_conj'] using symplecticFourier_mul_stft_conj_stft f f g g z

end TauCeti.TimeFrequencyAnalysis

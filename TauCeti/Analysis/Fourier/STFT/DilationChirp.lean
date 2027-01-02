/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Localization.Covariance
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.Fourier.STFT.Covariance
import TauCeti.Analysis.FunctionalSpaces.FourierRestriction.FreeEvolution
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilations and chirps acting on phase space

For `a > 0` and `b ∈ ℝ` the unitary

    U f(t) = a^(d/2) e(b‖t‖²/2) f(a t),    e(s) = exp(2πis),

of `L²(E)`, a dilation followed by multiplication with a chirp, moves the time-frequency shifts
along the lower triangular linear map

    S(x, ω) = (a⁻¹ x, a ω + b a⁻¹ x)

of phase space, a dilation followed by a shear: `U π(z) U⁻¹ = e(-b‖a⁻¹ x‖²/2) π(S z)` for
`z = (x, ω)`. Since `S` preserves volume, conjugating a localization operator by `π(u) U` carries
the mask `m` to `w ↦ m (S⁻¹(w - u))` and replaces each window `g` by `U g`. For `b = 0` the unitary
is a dilation and the map stretches the two factors of phase space reciprocally.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.dilationShear`: the map `S`, with its volume preservation
  `TauCeti.TimeFrequencyAnalysis.measurePreserving_dilationShear` and, for `b = 0`, the image of a
  centered ball `TauCeti.TimeFrequencyAnalysis.image_dilationShear_zero_setOf_norm_lt`.
* `TauCeti.TimeFrequencyAnalysis.dilationChirp`: the unitary `U`, with the almost everywhere formula
  `TauCeti.TimeFrequencyAnalysis.coeFn_dilationChirp`.
* `TauCeti.TimeFrequencyAnalysis.dilationChirp_shift` and
  `TauCeti.TimeFrequencyAnalysis.stft_dilationChirp`: covariance of the shifts and of the
  short-time Fourier transform, with the phase.
* `TauCeti.TimeFrequencyAnalysis.localization_dilationChirp` and
  `TauCeti.TimeFrequencyAnalysis.concentration_dilationChirp`: covariance of localization
  with a bounded mask and of concentration on a region.

## References

* Ingrid Daubechies, [*Time-frequency localization operators: a geometric phase space
  approach*](https://sites.math.duke.edu/~ingrid/publications/ieee34-1988.pdf), IEEE Trans. Inform.
  Theory 34 (1988), §V.B, pp. 611–612. Formula (22) there is the case `b = 0` of the covariance of
  the shifts, in one dimension and for a Gaussian window.
-/

public section

noncomputable section

open MeasureTheory Module TauCeti
open scoped InnerProductSpace ENNReal Pointwise

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The linear map of phase space -/

/-- The lower triangular linear automorphism `(x, ω) ↦ (a⁻¹ x, a ω + b a⁻¹ x)` of phase space. -/
def dilationShear (a b : ℝ) (ha : a ≠ 0) : (E × E) ≃L[ℝ] E × E :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)⁻¹).skewProd
    (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)) ((b * a⁻¹) • ContinuousLinearMap.id ℝ E)

@[simp] theorem dilationShear_apply (a b : ℝ) (ha : a ≠ 0) (z : E × E) :
    dilationShear a b ha z = (a⁻¹ • z.1, a • z.2 + (b * a⁻¹) • z.1) := (rfl)

/-- The inverse is the lower triangular map `(x, ω) ↦ (a x, a⁻¹ (ω - b x))`. -/
@[simp] theorem dilationShear_symm_apply (a b : ℝ) (ha : a ≠ 0) (w : E × E) :
    (dilationShear a b ha).symm w = (a • w.1, a⁻¹ • (w.2 - b • w.1)) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, dilationShear_apply]
  simp [ha, smul_smul]

/-- For `b = 0` the map stretches the two factors of phase space reciprocally: it carries the ball
of radius `R` to the ellipsoid `a²‖x‖² + a⁻²‖ω‖² < R²`. In one dimension this is the ellipse of
Daubechies, §V.B, p. 611, without its boundary. -/
theorem image_dilationShear_zero_setOf_norm_lt {a : ℝ} (ha : a ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    dilationShear a 0 ha '' {z : E × E | ‖WithLp.toLp 2 z‖ < R} =
      {w | a ^ 2 * ‖w.1‖ ^ 2 + (a ^ 2)⁻¹ * ‖w.2‖ ^ 2 < R ^ 2} := by
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  ext w
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    ← sq_lt_sq₀ (norm_nonneg _) hR, WithLp.prod_norm_sq_eq_of_L2]
  simp [norm_smul, mul_pow]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The triangular map preserves the volume of phase space: the scaling of positions by `a⁻¹`
compensates the scaling of frequencies by `a`. -/
theorem measurePreserving_dilationShear (a b : ℝ) (ha : a ≠ 0) :
    MeasurePreserving (dilationShear (E := E) a b ha) volume volume := by
  have hdet : LinearMap.det (dilationShear (E := E) a b ha).toLinearEquiv.toLinearMap = 1 := by
    rw [← LinearEquiv.coe_det]
    refine (congrArg Units.val (LinearEquiv.det_skewProd _ _ _)).trans ?_
    simp
  exact (ContinuousAffineMap.measurePreserving_iff_abs_det_eq_one volume
    (dilationShear (E := E) a b ha).toContinuousLinearMap.toContinuousAffineMap).2
      ((congrArg abs hdet).trans abs_one)

/-! ### The unitary -/

local notation "H" => Lp ℂ 2 (volume : Measure E)
local notation "M" => Lp ℂ ∞ (volume : Measure (E × E))

/-- The unitary `U f(t) = a^(d/2) e(b‖t‖²/2) f(a t)` of `L²(E)`, where `d` is the dimension of `E`:
the normalized dilation by `a⁻¹` followed by multiplication with the chirp `e(b‖t‖²/2)`. -/
def dilationChirp (a b : ℝ) (ha : 0 < a) : H ≃ₗᵢ[ℂ] H :=
  (Measure.dilateLp volume ℂ 2 a⁻¹ (inv_pos.2 ha)).trans
    (freeEvolution (h := fun t ↦ ‖t‖ ^ 2 / 2) (by fun_prop) b)

/-- The unitary dilates any representative and multiplies it by the chirp almost everywhere. -/
theorem coeFn_dilationChirp (a b : ℝ) (ha : 0 < a) (f : H) :
    ⇑(dilationChirp a b ha f) =ᵐ[volume] fun t ↦
      ((a ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * (Real.fourierChar (b * ‖t‖ ^ 2 / 2) : ℂ) *
        f (a • t) := by
  rw [dilationChirp, LinearIsometryEquiv.trans_apply]
  filter_upwards [coeFn_freeEvolution (h := fun t : E ↦ ‖t‖ ^ 2 / 2) (by fun_prop) b
    (Measure.dilateLp volume ℂ 2 a⁻¹ (inv_pos.2 ha) f),
    Measure.coeFn_dilateLp (𝕜 := ℂ) (inv_pos.2 ha) f] with t h₁ h₂
  rw [h₁, h₂, inv_inv, Real.inv_rpow ha.le, Real.rpow_neg ha.le, inv_inv, ENNReal.toReal_ofNat,
    Complex.real_smul, smul_eq_mul, mul_div_assoc]
  ring

/-- In one dimension the unitary of `dilationChirp a b` is `U f(t) = √a e(b t²/2) f(a t)`. -/
theorem coeFn_dilationChirp_real (a b : ℝ) (ha : 0 < a) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(dilationChirp a b ha f) =ᵐ[volume] fun t ↦
      (√a : ℂ) * (Real.fourierChar (b * t ^ 2 / 2) : ℂ) * f (a * t) := by
  filter_upwards [coeFn_dilationChirp a b ha f] with t ht
  simpa [Real.sqrt_eq_rpow] using ht

/-- Without the chirp, for `b = 0`, the unitary is the normalized dilation by `a⁻¹`. -/
theorem dilationChirp_zero (a : ℝ) (ha : 0 < a) :
    dilationChirp (E := E) a 0 ha = Measure.dilateLp volume ℂ 2 a⁻¹ (inv_pos.2 ha) := by
  ext1 f
  rw [dilationChirp, LinearIsometryEquiv.trans_apply, freeEvolution_zero_apply]

/-- **Covariance of the time-frequency shifts.** The unitary `U` of `dilationChirp a b` and the
linear map `S` of `dilationShear a b` satisfy `U π(z) = e(-b‖a⁻¹ x‖²/2) π(S z) U` for
`z = (x, ω)`. See Daubechies, (22), p. 612, for `b = 0` and a Gaussian window in one dimension. -/
theorem dilationChirp_shift (a b : ℝ) (ha : 0 < a) (z : E × E) (f : H) :
    dilationChirp a b ha (shift z f) =
      (Real.fourierChar (-(b * ‖a⁻¹ • z.1‖ ^ 2 / 2)) : ℂ) •
        shift (dilationShear a b ha.ne' z) (dilationChirp a b ha f) := by
  have dilateLp_shift {r : ℝ} (hr : 0 < r) (z : E × E) (g : H) :
      Measure.dilateLp volume ℂ 2 r hr (shift z g) =
        shift (r • z.1, r⁻¹ • z.2) (Measure.dilateLp volume ℂ 2 r hr g) := by
    refine Lp.ext ?_
    filter_upwards [Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℂ) hr (coeFn_shift z g),
      coeFn_shift (r • z.1, r⁻¹ • z.2) (Measure.dilateLp volume ℂ 2 r hr g),
      (measurePreserving_sub_right volume (r • z.1)).quasiMeasurePreserving.ae_eq_comp
        (Measure.coeFn_dilateLp (𝕜 := ℂ) hr g)] with t h₁ h₂ h₃
    simp only [Function.comp_apply] at h₃
    rw [h₁, h₂, h₃, mul_smul_comm, smul_sub, inv_smul_smul₀ hr.ne', real_inner_smul_left,
      real_inner_smul_right]
  rw [dilationChirp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    dilateLp_shift, dilationShear_apply, inv_inv, mul_smul]
  have hU (k : H) := coeFn_freeEvolution (h := fun t : E ↦ ‖t‖ ^ 2 / 2) (by fun_prop) b k
  generalize a⁻¹ • z.1 = x, a • z.2 = ω, Measure.dilateLp volume ℂ 2 a⁻¹ (inv_pos.2 ha) f = k,
    (freeEvolution (h := fun t : E ↦ ‖t‖ ^ 2 / 2) (by fun_prop) b : H ≃ₗᵢ[ℂ] H) = U at hU ⊢
  -- It remains to move the chirp past `π(x, ω)`.
  refine Lp.ext ?_
  filter_upwards [hU (shift (x, ω) k), coeFn_shift (x, ω) k,
    Lp.coeFn_smul (Real.fourierChar (-(b * ‖x‖ ^ 2 / 2)) : ℂ) (shift (x, ω + b • x) (U k)),
    coeFn_shift (x, ω + b • x) (U k),
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp (hU k)]
    with t h₁ h₂ h₃ h₄ h₅
  simp only [Function.comp_apply] at h₅
  -- Completing the square turns the chirp at `t` into the chirp at `t - x`.
  have hphase : b * (‖t‖ ^ 2 / 2) + ⟪t, ω⟫_ℝ =
      -(b * ‖x‖ ^ 2 / 2) + (⟪t, ω + b • x⟫_ℝ + b * (‖t - x‖ ^ 2 / 2)) := by
    rw [norm_sub_sq_real, inner_add_right, inner_smul_right]
    ring
  have hchar := congrArg (fun s ↦ (Real.fourierChar s : ℂ)) hphase
  simp only [AddChar.map_add_eq_mul, Circle.coe_mul] at hchar
  rw [h₁, h₂, h₃, Pi.smul_apply, h₄, h₅]
  simp only [smul_eq_mul]
  linear_combination k (t - x) * hchar

/-- **Covariance of the short-time Fourier transform.** Transforming the window and the signal by
`U` moves the coefficient along `S`, up to a phase: `V_(U g) (U f)(w) = e(-b‖y‖²/2) V_g f(S⁻¹ w)`
for `w = (y, η)`. -/
theorem stft_dilationChirp (a b : ℝ) (ha : 0 < a) (g f : H) (w : E × E) :
    stft (dilationChirp a b ha g) (dilationChirp a b ha f) w =
      (Real.fourierChar (-(b * ‖w.1‖ ^ 2 / 2)) : ℂ) *
        stft g f ((dilationShear a b ha.ne').symm w) := by
  obtain ⟨z, rfl⟩ := (dilationShear a b ha.ne').surjective w
  rw [ContinuousLinearEquiv.symm_apply_apply]
  simpa using stft_eq_mul_stft_adjoint (A := dilationChirp (E := E) a b ha)
    (dilationChirp_shift a b ha z g) (dilationChirp a b ha f)

/-- Transforming the window and the signal by `U` moves the modulus of the coefficient along `S`:
`|V_(U g) (U f)(w)| = |V_g f(S⁻¹ w)|`. -/
theorem norm_stft_dilationChirp (a b : ℝ) (ha : 0 < a) (g f : H) (w : E × E) :
    ‖stft (dilationChirp a b ha g) (dilationChirp a b ha f) w‖ =
      ‖stft g f ((dilationShear a b ha.ne').symm w)‖ := by
  rw [stft_dilationChirp, norm_mul, Circle.norm_coe, one_mul]

/-! ### Localization -/

/-- **Covariance of weak localization.** If `T` localizes with the mask `m` and the windows
`g, h`, then `π(u) U T U⁻¹ π(u)*` localizes with the mask `w ↦ m (S⁻¹(w - u))` and the windows
`U g, U h`. -/
theorem IsLocalization.conj_dilationChirp {g h : H} {m : E × E → ℂ} {T : H →L[ℂ] H}
    (hT : IsLocalization g h m T) (a b : ℝ) (ha : 0 < a) (u : E × E) :
    IsLocalization (dilationChirp a b ha g) (dilationChirp a b ha h)
      (fun w ↦ m ((dilationShear a b ha.ne').symm (w - u)))
      ((shift u).toContinuousLinearMap ∘L (dilationChirp a b ha).conjStarAlgEquiv T ∘L
        (shift u).toContinuousLinearMap.adjoint) := by
  have := hT.conj_adjoint (A := dilationChirp (E := E) a b ha)
    (S := (dilationShear a b ha.ne').toHomeomorph.toMeasurableEquiv)
    (measurePreserving_dilationShear a b ha.ne')
    (dilationChirp_shift a b ha · g) (dilationChirp_shift a b ha · h)
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  simpa using this.conj_adjoint_shift u

/-- **Covariance of localization with a bounded mask.** Conjugation by `π(u) U` carries the windows
`g, h` to `U g, U h` and the mask `m` to the mask `m'` with `m'(w) = m (S⁻¹(w - u))` for almost
every `w`. -/
theorem localization_dilationChirp (a b : ℝ) (ha : 0 < a) (u : E × E) (g h : H) {m m' : M}
    (hm : m' =ᵐ[volume] fun w ↦ m ((dilationShear a b ha.ne').symm (w - u))) :
    localization (dilationChirp a b ha g) (dilationChirp a b ha h) m' =
      (shift u).toContinuousLinearMap ∘L
        (dilationChirp a b ha).conjStarAlgEquiv (localization g h m) ∘L
          (shift u).toContinuousLinearMap.adjoint :=
  (isLocalization_localization _ _ _).unique
    (((isLocalization_localization g h m).conj_dilationChirp a b ha u).congr hm.symm)

/-- **Covariance of concentration.** Conjugation by `π(u) U` carries concentration on `Ω` with the
window `g` to concentration on the translated image `u + S Ω` with the window `U g`. See
Daubechies, §V, pp. 611–612, for a disk, `b = 0` and a Gaussian window. -/
theorem concentration_dilationChirp (a b : ℝ) (ha : 0 < a) (u : E × E) (g : H)
    {Ω : Set (E × E)} (hΩ : MeasurableSet Ω) :
    concentration (dilationChirp a b ha g)
        (((dilationShear a b ha.ne').toHomeomorph.toMeasurableEquiv.measurableSet_image.2
          hΩ).const_vadd u) =
      (shift u).toContinuousLinearMap ∘L
        (dilationChirp a b ha).conjStarAlgEquiv (concentration g hΩ) ∘L
          (shift u).toContinuousLinearMap.adjoint := by
  let S := (dilationShear (E := E) a b ha.ne').toHomeomorph.toMeasurableEquiv
  rw [concentration_vadd u _ (S.measurableSet_image.2 hΩ),
    concentration_image (S := S) (A := dilationChirp (E := E) a b ha)
      (measurePreserving_dilationShear a b ha.ne') (dilationChirp_shift a b ha · g) hΩ]
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply]

end TauCeti.TimeFrequencyAnalysis

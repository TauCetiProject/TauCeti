/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Covariance
public import TauCeti.Analysis.Fourier.STFT.Feichtinger

/-!
# Time-frequency shifts, parity, conjugation and the Fourier transform on Feichtinger's algebra

Feichtinger's algebra `S₀(E)` is invariant under the basic symmetries of time-frequency analysis,
and each of them preserves its norm `‖f‖₀ = ∫ |V_γ f(z)| dz`. The coefficient identities behind
this are in `TauCeti.Analysis.Fourier.STFT.Covariance` (arbitrary windows) and
`TauCeti.Analysis.Fourier.STFT.Gaussian` (the Gaussian window).

* **Time-frequency shifts.** Shifting the signal translates the modulus of its coefficient, so
  `π(z)` restricts to a linear isometry of `S₀(E)`
  (`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.shift`). Dominated convergence with
  translated bounds shows that the shifts act strongly continuously on `S₀(E)`.
* **Parity.** The Gaussian window is even, so reflection `P f(t) = f(-t)` reflects the Gaussian
  coefficient and restricts to an isometric involution of `S₀(E)`
  (`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.parity`).
* **Conjugation.** The Gaussian window is real, so conjugation restricts to an isometric
  conjugate-linear involution of `S₀(E)`, recorded as a normed star group and star module
  structure.
* **The Fourier transform.** The Gaussian window is its own Fourier transform, and the Fourier
  transform rotates the modulus of the Gaussian coefficient by a quarter turn of phase space. So the
  Fourier transform restricts to a linear isometric equivalence of `S₀(E)`
  (`TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.fourierTransformₗᵢ`), recorded through the
  Fourier transform notation classes.

## Main declarations

* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.shift`,
  `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.continuous_shift` and
  `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.shift_shift`: time-frequency shifts as
  strongly continuous isometries of `S₀(E)`, with their composition law.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.parity` and the `NormedStarGroup` and
  `StarModule` instances on `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra`: parity and
  conjugation on `S₀(E)`.
* `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.fourierTransformₗᵢ` and
  `TauCeti.TimeFrequencyAnalysis.FeichtingerAlgebra.norm_fourier_eq`: the Fourier transform on
  `S₀(E)`.

## References

* Hans G. Feichtinger, *On a new Segal algebra*, Monatsh. Math. 92 (1981).
* Mads S. Jakobsen, *On a (no longer) new Segal algebra*, J. Fourier Anal. Appl. 24 (2018), §4.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace ComplexConjugate FourierTransform ENNReal

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

/-! ### Invariance of Feichtinger's algebra -/

/-- A time-frequency shift preserves Feichtinger's algebra. -/
theorem shift_mem_feichtingerSubmodule_iff (z : E × E) {f : H} :
    shift z f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  simp only [mem_feichtingerSubmodule_iff, integrable_stft_shift_iff]

/-- Reflection preserves Feichtinger's algebra. -/
theorem negLpₗᵢ_mem_feichtingerSubmodule_iff {f : H} :
    negLpₗᵢ ℂ f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  simp only [mem_feichtingerSubmodule_iff, integrable_stft_unitGaussian_negLpₗᵢ_iff]

/-- Complex conjugation preserves Feichtinger's algebra. -/
theorem star_mem_feichtingerSubmodule_iff {f : H} :
    star f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  simp only [mem_feichtingerSubmodule_iff, integrable_stft_unitGaussian_star_iff]

/-- The Fourier transform preserves Feichtinger's algebra. -/
theorem fourier_mem_feichtingerSubmodule_iff {f : H} :
    𝓕 f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  simp only [mem_feichtingerSubmodule_iff, integrable_stft_unitGaussian_fourier_iff]

/-- The inverse Fourier transform preserves Feichtinger's algebra. -/
theorem fourierInv_mem_feichtingerSubmodule_iff {f : H} :
    𝓕⁻ f ∈ feichtingerSubmodule E ↔ f ∈ feichtingerSubmodule E := by
  simp only [mem_feichtingerSubmodule_iff, integrable_stft_unitGaussian_fourierInv_iff]

namespace FeichtingerAlgebra

/-! #### Time-frequency shifts -/

/-- The time-frequency shift `π(z)` as a linear isometry of Feichtinger's algebra. -/
def shift (z : E × E) : FeichtingerAlgebra E →ₗᵢ[ℂ] FeichtingerAlgebra E where
  toFun f := ⟨TimeFrequencyAnalysis.shift z f.toL2,
    (shift_mem_feichtingerSubmodule_iff z).2 f.toL2_mem⟩
  map_add' f g := FeichtingerAlgebra.ext (map_add _ _ _)
  map_smul' c f := FeichtingerAlgebra.ext (map_smul _ _ _)
  norm_map' f := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq_integral_norm_stft,
      integral_norm_stft_shift]

/-- The shift on Feichtinger's algebra is the shift of the underlying signal. -/
@[simp]
theorem toL2_shift (z : E × E) (f : FeichtingerAlgebra E) :
    (shift z f).toL2 = TimeFrequencyAnalysis.shift z f.toL2 := (rfl)

/-- The shift at the origin is the identity. -/
@[simp]
theorem shift_zero_apply (f : FeichtingerAlgebra E) : shift (0 : E × E) f = f :=
  FeichtingerAlgebra.ext (TimeFrequencyAnalysis.shift_zero_apply f.toL2)

/-- Composition of two shifts of Feichtinger's algebra introduces the phase from commuting
translation and modulation. -/
theorem shift_shift (z w : E × E) (f : FeichtingerAlgebra E) :
    shift z (shift w f) = (Real.fourierChar (-⟪z.1, w.2⟫_ℝ) : ℂ) • shift (z + w) f :=
  FeichtingerAlgebra.ext (TimeFrequencyAnalysis.shift_shift z w f.toL2)

/-- Each shift of Feichtinger's algebra is onto. -/
theorem shift_surjective (z : E × E) :
    Function.Surjective (shift z : FeichtingerAlgebra E → _) := by
  intro f
  obtain ⟨g, hg⟩ := TimeFrequencyAnalysis.shift_surjective z f.toL2
  refine ⟨⟨g, (shift_mem_feichtingerSubmodule_iff z).1 (hg ▸ f.toL2_mem)⟩, ?_⟩
  exact FeichtingerAlgebra.ext hg

/-- **Strong continuity.** Shifting a fixed element of Feichtinger's algebra is continuous on
phase space for the norm of the algebra. -/
theorem continuous_shift (f : FeichtingerAlgebra E) : Continuous fun z ↦ shift z f := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  simpa only [norm_eq_integral_norm_stft, toL2_sub, toL2_shift, stft_apply, inner_sub_right] using
    tendsto_integral_norm_stft_shift_sub f.integrable_stft z₀

/-- The shift orbit is essentially bounded in the algebra norm. -/
theorem memLp_shift (g : FeichtingerAlgebra E) : MemLp (fun z ↦ shift z g) ∞ volume :=
  memLp_top_of_bound (continuous_shift g).aestronglyMeasurable ‖g‖
    (ae_of_all _ fun z ↦ ((shift z).norm_map g).le)

/-! #### Parity -/

/-- **Parity** `P f(t) = f(-t)` as an isometric involution of Feichtinger's algebra. -/
def parity : FeichtingerAlgebra E ≃ₗᵢ[ℂ] FeichtingerAlgebra E where
  toFun f := ⟨negLpₗᵢ ℂ f.toL2, negLpₗᵢ_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩
  invFun f := ⟨negLpₗᵢ ℂ f.toL2, negLpₗᵢ_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩
  left_inv f := FeichtingerAlgebra.ext (negLpₗᵢ_negLpₗᵢ f.toL2)
  right_inv f := FeichtingerAlgebra.ext (negLpₗᵢ_negLpₗᵢ f.toL2)
  map_add' f g := FeichtingerAlgebra.ext (map_add _ _ _)
  map_smul' c f := FeichtingerAlgebra.ext (map_smul _ _ _)
  norm_map' f := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_eq_integral_norm_stft]
    exact integral_norm_stft_unitGaussian_negLpₗᵢ f.toL2

/-- Parity on Feichtinger's algebra is reflection of the underlying signal. -/
@[simp]
theorem toL2_parity (f : FeichtingerAlgebra E) : (parity f).toL2 = negLpₗᵢ ℂ f.toL2 := (rfl)

/-- Parity is an involution. -/
@[simp]
theorem parity_parity (f : FeichtingerAlgebra E) : parity (parity f) = f :=
  FeichtingerAlgebra.ext (negLpₗᵢ_negLpₗᵢ f.toL2)

/-- Parity is its own inverse. -/
@[simp]
theorem parity_symm : (parity (E := E)).symm = parity := (rfl)

/-- The unit Gaussian is even. -/
@[simp]
theorem parity_unitGaussian : parity (unitGaussian E) = unitGaussian E :=
  FeichtingerAlgebra.ext (by rw [toL2_parity, toL2_unitGaussian, negLpₗᵢ_toLp_unitGaussian])

/-- Parity conjugates the shift at `z` into the shift at `-z`. -/
theorem parity_shift (z : E × E) (f : FeichtingerAlgebra E) :
    parity (shift z f) = shift (-z) (parity f) :=
  FeichtingerAlgebra.ext (negLpₗᵢ_shift z f.toL2)

/-! #### Conjugation -/

/-- Complex conjugation of the underlying signal. -/
instance : Star (FeichtingerAlgebra E) :=
  ⟨fun f ↦ ⟨star f.toL2, star_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩⟩

/-- Conjugation on Feichtinger's algebra is conjugation of the underlying signal. -/
@[simp]
theorem toL2_star (f : FeichtingerAlgebra E) : (star f).toL2 = star f.toL2 := (rfl)

instance : StarAddMonoid (FeichtingerAlgebra E) :=
  toL2_injective.starAddMonoid _ toL2_star toL2_add

instance : StarModule ℂ (FeichtingerAlgebra E) :=
  toL2_injective.starModule _ ℂ toL2_star toL2_smul

/-- Complex conjugation preserves the norm of Feichtinger's algebra, so `norm_star` applies. -/
instance : NormedStarGroup (FeichtingerAlgebra E) where
  norm_star_le f := by
    rw [norm_eq_integral_norm_stft, norm_eq_integral_norm_stft, toL2_star,
      integral_norm_stft_unitGaussian_star]

/-- The unit Gaussian is real. -/
@[simp]
theorem star_unitGaussian : star (unitGaussian E) = unitGaussian E :=
  FeichtingerAlgebra.ext (by rw [toL2_star, toL2_unitGaussian, star_toLp_unitGaussian])

/-- Conjugation carries the shift at `(x, ω)` to the shift at `(x, -ω)`. -/
theorem star_shift (z : E × E) (f : FeichtingerAlgebra E) :
    star (shift z f) = shift (z.1, -z.2) (star f) :=
  FeichtingerAlgebra.ext (TimeFrequencyAnalysis.star_shift z f.toL2)

/-! #### The Fourier transform

The construction of the Fourier transform and of its notation class instances follows
`MeasureTheory.Lp.fourierTransformₗᵢ` and the accompanying instances in
`Mathlib.Analysis.Fourier.LpSpace`. -/

variable (E) in
/-- The Fourier transform as a linear isometric equivalence of Feichtinger's algebra. -/
def fourierTransformₗᵢ : FeichtingerAlgebra E ≃ₗᵢ[ℂ] FeichtingerAlgebra E where
  toFun f := ⟨𝓕 f.toL2, fourier_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩
  invFun f := ⟨𝓕⁻ f.toL2, fourierInv_mem_feichtingerSubmodule_iff.2 f.toL2_mem⟩
  left_inv f := FeichtingerAlgebra.ext (FourierTransform.fourierInv_fourier_eq f.toL2)
  right_inv f := FeichtingerAlgebra.ext (FourierTransform.fourier_fourierInv_eq f.toL2)
  map_add' f g := FeichtingerAlgebra.ext (FourierTransform.fourier_add f.toL2 g.toL2)
  map_smul' c f := FeichtingerAlgebra.ext (FourierTransform.fourier_smul c f.toL2)
  norm_map' f := by
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, norm_eq_integral_norm_stft]
    exact integral_norm_stft_unitGaussian_fourier f.toL2

instance instFourierTransform : FourierTransform (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourier := fourierTransformₗᵢ E

instance instFourierTransformInv :
    FourierTransformInv (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourierInv := (fourierTransformₗᵢ E).symm

/-- The bundled Fourier transform on Feichtinger's algebra is the Fourier transform. -/
@[simp]
theorem fourierTransformₗᵢ_apply (f : FeichtingerAlgebra E) : fourierTransformₗᵢ E f = 𝓕 f := (rfl)

/-- The inverse of the bundled Fourier transform on Feichtinger's algebra is the inverse Fourier
transform. -/
@[simp]
theorem fourierTransformₗᵢ_symm_apply (f : FeichtingerAlgebra E) :
    (fourierTransformₗᵢ E).symm f = 𝓕⁻ f := (rfl)

/-- The Fourier transform on Feichtinger's algebra is the `L²` Fourier transform. -/
@[simp]
theorem toL2_fourier (f : FeichtingerAlgebra E) : (𝓕 f).toL2 = 𝓕 f.toL2 := (rfl)

/-- The inverse Fourier transform on Feichtinger's algebra is the inverse `L²` Fourier
transform. -/
@[simp]
theorem toL2_fourierInv (f : FeichtingerAlgebra E) : (𝓕⁻ f).toL2 = 𝓕⁻ f.toL2 := (rfl)

instance instFourierAdd : FourierAdd (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourier_add := (fourierTransformₗᵢ E).map_add

instance instFourierSMul : FourierSMul ℂ (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourier_smul := (fourierTransformₗᵢ E).map_smul

instance instContinuousFourier :
    ContinuousFourier (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  continuous_fourier := (fourierTransformₗᵢ E).continuous

instance instFourierInvAdd : FourierInvAdd (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourierInv_add := (fourierTransformₗᵢ E).symm.map_add

instance instFourierInvSMul : FourierInvSMul ℂ (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourierInv_smul := (fourierTransformₗᵢ E).symm.map_smul

instance instContinuousFourierInv :
    ContinuousFourierInv (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  continuous_fourierInv := (fourierTransformₗᵢ E).symm.continuous

instance instFourierPair : FourierPair (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourierInv_fourier_eq := (fourierTransformₗᵢ E).symm_apply_apply

instance instFourierPairInv : FourierInvPair (FeichtingerAlgebra E) (FeichtingerAlgebra E) where
  fourier_fourierInv_eq := (fourierTransformₗᵢ E).apply_symm_apply

/-- **Fourier invariance of the norm.** The Fourier transform preserves the norm of Feichtinger's
algebra. -/
@[simp]
theorem norm_fourier_eq (f : FeichtingerAlgebra E) : ‖𝓕 f‖ = ‖f‖ :=
  (fourierTransformₗᵢ E).norm_map f

/-- **Fourier invariance of the norm.** The inverse Fourier transform preserves the norm of
Feichtinger's algebra. -/
@[simp]
theorem norm_fourierInv_eq (f : FeichtingerAlgebra E) : ‖𝓕⁻ f‖ = ‖f‖ :=
  (fourierTransformₗᵢ E).symm.norm_map f

/-- The unit Gaussian is its own Fourier transform in Feichtinger's algebra. -/
@[simp]
theorem fourier_unitGaussian : 𝓕 (unitGaussian E) = unitGaussian E :=
  FeichtingerAlgebra.ext (by rw [toL2_fourier, toL2_unitGaussian, fourier_toLp_unitGaussian])

/-- The unit Gaussian is its own inverse Fourier transform in Feichtinger's algebra. -/
@[simp]
theorem fourierInv_unitGaussian : 𝓕⁻ (unitGaussian E) = unitGaussian E :=
  (fourierTransformₗᵢ E).symm_apply_eq.2 fourier_unitGaussian.symm

/-- The Fourier transform carries the shift at `(x, ω)` to the shift at `(ω, -x)`, with the
phase `e(x·ω)`. -/
theorem fourier_shift (z : E × E) (f : FeichtingerAlgebra E) :
    𝓕 (shift z f) = (Real.fourierChar ⟪z.1, z.2⟫_ℝ : ℂ) • shift (z.2, -z.1) (𝓕 f) :=
  FeichtingerAlgebra.ext (TimeFrequencyAnalysis.fourier_shift z f.toL2)

end FeichtingerAlgebra

end TauCeti.TimeFrequencyAnalysis

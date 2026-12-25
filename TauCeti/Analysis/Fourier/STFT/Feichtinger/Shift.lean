/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Feichtinger
import TauCeti.MeasureTheory.Integral.Scheffe
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic

/-!
# Time-frequency shifts on Feichtinger's algebra

Shifting the signal translates the modulus of its Gaussian coefficient. Its integral
is therefore constant, and pointwise continuity upgrades to continuity in the algebra
norm by Scheffé's lemma.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "S₀" => FeichtingerAlgebra E

namespace FeichtingerAlgebra

/-- The isometric action of a time-frequency shift on Feichtinger's algebra. -/
def shift (z : E × E) : S₀ →ₗᵢ[ℂ] S₀ where
  toFun f := ⟨TimeFrequencyAnalysis.shift z f.toL2, by
    rw [mem_feichtingerSubmodule_iff, integrable_stft_shift_iff]
    exact f.integrable_stft⟩
  map_add' f g := by apply toL2_injective; simp
  map_smul' c f := by apply toL2_injective; simp
  norm_map' f := by
    rw [norm_eq_integral_norm_stft, norm_eq_integral_norm_stft f]
    simpa [stft_shift] using
      integral_sub_right_eq_self
        (fun w ↦ ‖stft ((TimeFrequencyAnalysis.unitGaussian E).toLp 2 volume) f.toL2 w‖) z

@[simp] theorem toL2_shift (z : E × E) (f : S₀) :
    (shift z f).toL2 = TimeFrequencyAnalysis.shift z f.toL2 := (rfl)

@[simp] theorem shift_zero_apply (f : S₀) : shift (0 : E × E) f = f := by
  apply toL2_injective
  simp

/-- The phase in the product of two shifts is determined by the first position and
the second frequency. -/
theorem shift_shift (z w : E × E) (f : S₀) :
    shift z (shift w f) =
      (Real.fourierChar (-⟪z.1, w.2⟫_ℝ) : ℂ) • shift (z + w) f := by
  apply toL2_injective
  simp [TimeFrequencyAnalysis.shift_shift]

/-- Every time-frequency shift orbit is continuous in the Feichtinger norm. -/
theorem continuous_shift (f : S₀) : Continuous fun z ↦ shift z f := by
  let V := fun z ↦ stft ((TimeFrequencyAnalysis.unitGaussian E).toLp 2 volume) (shift z f).toL2
  have hc (w : E × E) : Continuous fun z ↦ V z w := by
    simp only [V, toL2_shift, stft_apply]
    exact continuous_const.inner (TimeFrequencyAnalysis.continuous_shift _)
  have hi (z) : Integrable (V z) := (shift z f).integrable_stft
  have hn (z) : ∫ w, ‖V z w‖ = ‖f‖ := by
    exact (shift z f).norm_eq_integral_norm_stft.symm.trans ((shift z).norm_map f)
  refine continuous_iff_continuousAt.2 fun z ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hd (y : E × E) : ‖shift y f - shift z f‖ = ∫ w, ‖V y w - V z w‖ := by
    simp only [V, norm_eq_integral_norm_stft, toL2_sub, stft_apply, inner_sub_right]
  simp only [hd]
  refine tendsto_integral_norm_of_norm_le_of_tendsto_integral
    (f := fun y w ↦ V y w - V z w) (g := fun y w ↦ ‖V y w‖ + ‖V z w‖)
    (G := fun w ↦ ‖V z w‖ + ‖V z w‖)
    (.of_forall fun y ↦ ((hi y).sub (hi z)).aestronglyMeasurable)
    (.of_forall fun y ↦ (hi y).norm.add (hi z).norm) ((hi z).norm.add (hi z).norm)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_sub_le _ _) (.of_forall fun w ↦ ?_)
    (.of_forall fun w ↦ ((hc w).tendsto z).norm.add tendsto_const_nhds) ?_
  · simpa using ((hc w).tendsto z).sub (tendsto_const_nhds (x := V z w))
  · simp_rw [integral_add (hi _).norm (hi z).norm, hn]
    exact tendsto_const_nhds

/-- The shift orbit is essentially bounded in the algebra norm. -/
theorem memLp_shift (g : S₀) : MemLp (fun z ↦ shift z g) ∞ volume :=
  memLp_top_of_bound (continuous_shift g).aestronglyMeasurable ‖g‖
    (ae_of_all _ fun z ↦ ((shift z).norm_map g).le)

end FeichtingerAlgebra

end TauCeti.TimeFrequencyAnalysis

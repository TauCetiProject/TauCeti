/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Localization.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Berezin transform of a localization operator

Testing an operator on shifted copies of a vector gives a bounded continuous
function on phase space. For a localization operator the two STFT phases cancel.
The resulting convolution uses the reflected product of the two coefficients.

See Luef–Skrettingland, *Convolutions for localization operators*, §2.7, p. 8
and Theorem 5.1, p. 16, with the same testing window in both slots.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped BoundedContinuousFunction InnerProductSpace ComplexConjugate ENNReal ComplexOrder

namespace TauCeti.TimeFrequencyAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "H" => Lp ℂ 2 (volume : Measure E)

private theorem norm_inner_shift_le (u : H) (T : H →L[ℂ] H) (z : E × E) :
    ‖⟪shift z u, T (shift z u)⟫_ℂ‖ ≤ ‖u‖ ^ 2 * ‖T‖ := by
  simpa using ContinuousLinearMap.norm_innerPositiveLinearMap_apply_le (shift z u) T

/-- The Berezin transform with testing window `u`, linear in the operator. -/
def berezin (u : H) : (H →L[ℂ] H) →L[ℂ] (E × E →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun z ↦ ⟪shift z u, T (shift z u)⟫_ℂ)
        ((continuous_shift u).inner (T.continuous.comp (continuous_shift u)))
        _ (norm_inner_shift_le u T)
      map_add' := fun S T ↦ by
        ext z : 1
        simp [inner_add_right]
      map_smul' := fun c T ↦ by
        ext z : 1
        simp [inner_smul_right] }
    (‖u‖ ^ 2) fun T ↦
      (BoundedContinuousFunction.norm_le (by positivity)).mpr (norm_inner_shift_le u T)

@[simp] theorem berezin_apply (u : H) (T : H →L[ℂ] H) (z : E × E) :
    berezin u T z = ⟪shift z u, T (shift z u)⟫_ℂ := (rfl)

/-- The transform has norm at most one for a unit testing window. -/
theorem norm_berezin_le (u : H) : ‖berezin u‖ ≤ ‖u‖ ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- A positive operator gives a nonnegative function. -/
theorem berezin_nonneg (u : H) {T : H →L[ℂ] H} (hT : T.IsPositive) (z : E × E) :
    0 ≤ berezin u T z := by
  rw [berezin_apply]
  exact hT.inner_nonneg_right _

/-- The convolution kernel for analysis window `g`, synthesis window `h` and test window `u`. -/
def berezinKernel (g h u : H) (v : E × E) : ℂ :=
  stft g u (-v) * conj (stft h u (-v))

theorem berezinKernel_apply (g h u : H) (v : E × E) :
    berezinKernel g h u v = stft g u (-v) * conj (stft h u (-v)) := (rfl)

theorem continuous_berezinKernel (g h u : H) : Continuous (berezinKernel g h u) :=
  ((continuous_stft g u).mul (continuous_stft h u).star).comp continuous_neg

theorem memLp_top_berezinKernel (g h u : H) : MemLp (berezinKernel g h u) ∞ := by
  apply memLp_top_of_bound (continuous_berezinKernel g h u).aestronglyMeasurable
    (‖g‖ * ‖u‖ * (‖h‖ * ‖u‖))
  refine Filter.Eventually.of_forall fun v ↦ ?_
  rw [berezinKernel_apply, norm_mul, Complex.norm_conj]
  exact mul_le_mul (norm_stft_le g u _) (norm_stft_le h u _) (norm_nonneg _) (by positivity)

-- Inferring negation invariance of the product from scratch exceeds the instance
-- search size bound here. Supply the product instance explicitly in the three proofs below.
theorem integrable_berezinKernel (g h u : H) : Integrable (berezinKernel g h u) := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  exact (Measure.measurePreserving_neg (volume : Measure (E × E))).integrable_comp_of_integrable
    ((memLp_stft g u).integrable_mul (memLp_stft h u).star)

/-- The kernel has mass `⟪g, h⟫` when the testing window is normalized. -/
@[simp] theorem integral_berezinKernel (g h u : H) :
    ∫ v, berezinKernel g h u v = (‖u‖ : ℂ) ^ 2 * ⟪g, h⟫_ℂ := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  rw [← integral_neg_eq_self (berezinKernel g h u) volume]
  simpa only [berezinKernel_apply, neg_neg, RCLike.inner_apply, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal] using integral_inner_stft h u g u

/-- The convolution converges absolutely at every point for either mask class. -/
theorem convolutionExistsAt_berezinKernel {m : E × E → ℂ} (hm : Integrable m ∨ MemLp m ∞)
    (g h u : H) (z : E × E) :
    ConvolutionExistsAt m (berezinKernel g h u) z (ContinuousLinearMap.mul ℂ ℂ) := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  rcases hm with hm | hm
  · exact ConvolutionExists.of_memLp_memLp _ (memLp_one_iff_integrable.mpr hm)
      (memLp_top_berezinKernel g h u) z
  · exact ConvolutionExists.of_memLp_memLp _ hm
      (memLp_one_iff_integrable.mpr (integrable_berezinKernel g h u)) z

/-- For any operator satisfying the weak localization identity, its Berezin
transform is convolution with the reflected kernel. -/
theorem berezin_localization {g h : H} {m : E × E → ℂ} {T : H →L[ℂ] H}
    (hT : IsLocalization g h m T) (u : H) (z : E × E) :
    berezin u T z = convolution m (berezinKernel g h u) (ContinuousLinearMap.mul ℂ ℂ) volume z := by
  rw [berezin_apply, isLocalization_iff.mp hT, convolution_def]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w ↦ ?_
  simp only [stft_shift, map_mul, berezinKernel_apply, neg_sub,
    ← Circle.coe_inv_eq_conj]
  rw [mul_assoc, mul_mul_mul_comm (↑(Real.fourierChar _) : ℂ)]
  simp

end TauCeti.TimeFrequencyAnalysis

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous

/-!
# The Fourier transform of a finite sum

Mathlib's `VectorFourier.fourierIntegral_add` splits the transform over a sum of two integrable
functions. This file extends it to finite sums: for a continuous character `e` and a continuous
pairing `L`, the transform of `∑ i ∈ s, g i` is `∑ i ∈ s, 𝓕 (g i)` when every `g i` is integrable.

## Main results

* `VectorFourier.fourierIntegral_finsetSum`: the transform of a finite sum of integrable functions
  is the sum of their transforms.
* `MeasureTheory.Integrable.fourierInv_finsetSum`: the inverse transform of a finite sum of
  integrable functions is the sum of their inverse transforms.
* `Finset.fourier_sum_smul_comp_sub_const`: the transform of a finite weighted sum of
  translates factors into a character sum acting on the transform of the original function.
-/

public section

open MeasureTheory

namespace VectorFourier

variable {𝕜 V W E : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V] [MeasurableSpace V]
  [AddCommGroup W] [Module 𝕜 W] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [TopologicalSpace V] [BorelSpace V]
  [TopologicalSpace W] {e : AddChar 𝕜 Circle} {μ : Measure V} {L : V →ₗ[𝕜] W →ₗ[𝕜] 𝕜}

/-- The Fourier transform of a finite sum of integrable functions is the sum of their
transforms. -/
theorem fourierIntegral_finsetSum (he : Continuous e)
    (hL : Continuous fun p : V × W ↦ L p.1 p.2) {ι : Type*} (s : Finset ι) {g : ι → V → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    fourierIntegral e μ L (∑ i ∈ s, g i) = ∑ i ∈ s, fourierIntegral e μ L (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext w; simp [fourierIntegral]
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, Integrable (g j) μ := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, fourierIntegral_add he hL
      (hg i (Finset.mem_insert_self i s)) (integrable_finsetSum' s hs), ih hs]

end VectorFourier

open scoped FourierTransform RealInnerProductSpace

namespace MeasureTheory.Integrable

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The inverse Fourier integral of a finite sum of integrable functions is the sum of their
inverse Fourier integrals. -/
theorem fourierInv_finsetSum {ι : Type*} (s : Finset ι) {g : ι → V → E}
    (hg : ∀ i ∈ s, Integrable (g i)) :
    𝓕⁻ (∑ i ∈ s, g i) = ∑ i ∈ s, 𝓕⁻ (g i) :=
  VectorFourier.fourierIntegral_finsetSum (L := -innerₗ V) Real.continuous_fourierChar
    continuous_inner.neg s hg

end MeasureTheory.Integrable

namespace Finset

/-- The Fourier transform of a finite weighted sum of translates of an integrable function
is the transform of the original function multiplied by the corresponding character sum. -/
theorem fourier_sum_smul_comp_sub_const {ι D F : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (s : Finset ι) (a : ι → ℂ) (freq : ι → D)
    {g : D → F} (hg : Integrable g) (t : D) :
    𝓕 (∑ j ∈ s, fun x ↦ a j • g (x - freq j)) t =
      (∑ j ∈ s, a j * (Real.fourierChar (-⟪freq j, t⟫) : ℂ)) • 𝓕 g t := by
  have hsum : 𝓕 (∑ j ∈ s, fun x ↦ a j • g (x - freq j)) t =
      ∑ j ∈ s, 𝓕 (fun x ↦ a j • g (x - freq j)) t := by
    have h := VectorFourier.fourierIntegral_finsetSum (μ := volume) (L := innerₗ D)
      Real.continuous_fourierChar
      (by simpa only [innerₗ_apply_apply] using continuous_inner (𝕜 := ℝ)) s
      fun j _ ↦ (hg.smul (a j)).comp_sub_right (freq j)
    -- The function-space instance `Real.instFourierTransform` is the inner-product specialization.
    have hfourier (k : D → F) :
        𝓕 k t = VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ D) k t := rfl
    simpa only [hfourier, Finset.sum_apply, Pi.smul_apply] using congrFun h t
  rw [hsum, Finset.sum_smul]
  refine sum_congr rfl fun j _ ↦ ?_
  calc
    _ = Real.fourierChar (-⟪freq j, t⟫) • 𝓕 (a j • g) t :=
      TauCeti.fourier_comp_sub_const (a j • g) (freq j) t
    _ = _ := by
      rw [Real.fourier_const_smul]
      simp only [Pi.smul_apply, Circle.smul_def, smul_smul, mul_comm]

end Finset

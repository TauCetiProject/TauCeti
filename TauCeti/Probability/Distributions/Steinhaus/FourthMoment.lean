/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Analysis.Fourier.AdditiveEnergy
import TauCeti.Combinatorics.Additive.Sidon.Basic
import TauCeti.Probability.Distributions.Steinhaus.Comparison
import TauCeti.Probability.RandomSums.CoefficientLaw

/-!
# Fourth moment of a sum of independent phases

The fourth moment of a sum of `n` independent uniform phases is `2n² - n`. This is the
reference value for fourth-moment comparisons with trigonometric polynomials. On the
product torus the frequencies are the coordinate vectors, so their pair sums agree
only up to permutation, precisely the case of `Finset.isSidon_iff_addEnergy`.
-/

public section

open MeasureTheory Finset
open scoped ENNReal Combinatorics.Additive

namespace TauCeti

/-- Only the two matchings of each pair contribute to the fourth moment of a sum of
independent phases. The diagonal pairs count once. -/
theorem IndependentPhases.eLpNorm_sum_pow_four {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {r : ι → Ω → Circle} (hr : IndependentPhases μ r) :
    eLpNorm (fun ω ↦ ∑ i, (r i ω : ℂ)) 4 μ ^ 4 =
      ((2 * Fintype.card ι ^ 2 - Fintype.card ι : ℕ) : ℝ≥0∞) := by
  classical
  let e : ι → ι → ℤ := fun i ↦ Pi.single i 1
  have he : Function.Injective e := Pi.single_left_injective one_ne_zero
  have hs : (univ.image e).IsSidon := by
    simp only [isSidon_iff, forall_mem_image, mem_univ, forall_const]
    intro i j k l h
    simp only [he.eq_iff]
    simpa [e, Pi.single_add_single_eq_single_add_single one_ne_zero one_ne_zero]
      using h
  have hcard := isSidon_iff_addEnergy.mp hs
  rw [card_image_of_injective _ he, card_univ] at hcard
  have ht := Orthonormal.eLpNorm_sum_pow_four_eq_addEnergy
    (μ := Measure.pi fun _ : ι ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (φ := UnitAddTorus.mFourier) UnitAddTorus.orthonormal_mFourier
    (fun _ _ _ ↦ UnitAddTorus.mFourier_add) (univ.image e)
  simp_rw [sum_image he.injOn, e, UnitAddTorus.mFourier_single] at ht
  have h := hr.eLpNorm_sum_smul_eq_lawNorm 4 (fun _ ↦ (1 : ℂ))
  rw [Measure.lawNorm_phaseLaw_eq_eLpNorm, UnitAddTorus.volume_eq_pi_haarAddCircle] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [h, ht, Nat.sub_eq_of_eq_add hcard.symm]

end TauCeti

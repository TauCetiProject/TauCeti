/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.BoundedFn.Basic
public import TauCeti.Probability.RandomField.CanonicalDist

import TauCeti.MeasureTheory.Measure.BoundedFn.Tight
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Intrinsic semimetrics and sample-path continuity for tight Gaussian laws on `ℓ^∞(T)`

For a tight Borel law `L` on `ℓ^∞(T)` whose increments `z ↦ z s - z t` are centred Gaussian, the
canonical standard-deviation distance `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L` is a semimetric
via `TauCeti.canonicalDist_triangle_of_memLp`. Moreover, `(T, ρ)` is totally bounded and `L` is
concentrated on `UC(T, ρ)` (van der Vaart, Lemma 18.15).

## Main results

* `TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_gaussian`: for a tight centred
  Gaussian law `L` on `ℓ^∞(T)`, `(T, ρ)` is totally bounded for
  `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`.
* `TauCeti.BoundedFn.measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_gaussian`:
  for a tight centred Gaussian law `L` on `ℓ^∞(T)`, `L (UC(T, ρ))ᶜ = 0` for
  `ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §18.2,
  Lemma 18.15, pp. 262–263.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.BoundedFn

variable {T : Type*}

private theorem measurable_sub_eval (s t : T) : Measurable (fun z : BoundedFn T ↦ z s - z t) :=
  ((measurable_pi_apply s).comp measurable_coeFn).sub
    ((measurable_pi_apply t).comp measurable_coeFn)

/-- Uniform lower tail at scale `canonicalDist (fun t z ↦ z t) L` for centred Gaussian
increments. -/
private theorem exists_pos_le_measure_of_gaussian {L : Measure (BoundedFn T)}
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    ∃ c > 0, ∀ s t, 0 < canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t →
      c ≤ L {z | canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t ≤ |z s - z t|} := by
  refine ⟨gaussianReal 0 1 {x : ℝ | 1 ≤ |x|}, ?_, fun s t hpos ↦ ?_⟩
  · have hvol : volume (Ici (1 : ℝ)) ≠ 0 := by simp
    have hne : gaussianReal 0 1 (Ici (1 : ℝ)) ≠ 0 := fun h ↦
      hvol (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
    exact (pos_of_ne_zero hne).trans_le
      (measure_mono fun x hx ↦ (mem_Ici.1 hx).trans (le_abs_self x))
  · obtain ⟨v, hv⟩ := hG s t
    have hsq : ∫ z, (z s - z t) ^ 2 ∂L = (v : ℝ) := by
      simpa using (HasLaw.mk (measurable_sub_eval s t).aemeasurable hv).integral_sq_gaussianReal
    rw [canonicalDist_def, hsq] at hpos ⊢
    have hset : MeasurableSet {x : ℝ | √(v : ℝ) ≤ |x|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) :=
      (TauCeti.Probability.gaussianReal_zero_one_map_const_mul √(v : ℝ)
        (Real.sq_sqrt v.coe_nonneg)).symm
    have hpre : (√(v : ℝ) * ·) ⁻¹' {x : ℝ | √(v : ℝ) ≤ |x|} = {x : ℝ | 1 ≤ |x|} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, abs_mul, abs_of_pos hpos]
      exact ⟨fun h ↦ le_of_mul_le_mul_left (by rwa [mul_one]) hpos,
        fun h ↦ by simpa only [mul_one] using mul_le_mul_of_nonneg_left h hpos.le⟩
    have hLset : L {z | √(v : ℝ) ≤ |z s - z t|} = gaussianReal 0 v {x | √(v : ℝ) ≤ |x|} := by
      rw [← hv, Measure.map_apply (measurable_sub_eval s t) hset, preimage_ofPred_eq]
    rw [hLset, hmap, Measure.map_apply (measurable_const_mul _) hset, hpre]

/-- **Total boundedness of the intrinsic semimetric for a tight centred Gaussian law on `ℓ^∞(T)`**
(van der Vaart, Lemma 18.15). If `L` is a tight Borel law on `ℓ^∞(T)` whose increments
`z ↦ z s - z t` are centred Gaussian, then `T` is totally bounded for
`ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`. -/
theorem totallyBounded_of_isTightMeasureSet_of_gaussian {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L})
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    ∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S,
      canonicalDist (fun t (z : BoundedFn T) ↦ z t) L s t < δ :=
  totallyBounded_of_isTightMeasureSet_of_le_measure hL (exists_pos_le_measure_of_gaussian hG)

/-- **Sample-path continuity for a tight centred Gaussian law on `ℓ^∞(T)`** (van der Vaart,
Lemma 18.15). If `L` is a tight Borel law on `ℓ^∞(T)` whose increments `z ↦ z s - z t` are centred
Gaussian, then `L` is concentrated on `UC(T, ρ)` for the intrinsic standard-deviation semimetric
`ρ = TauCeti.canonicalDist (fun t z ↦ z t) L`. -/
theorem measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_gaussian
    {L : Measure (BoundedFn T)} (hL : IsTightMeasureSet {L})
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    L (uniformContinuousSet (canonicalDist (fun t (z : BoundedFn T) ↦ z t) L))ᶜ = 0 := by
  by_cases hT : Nonempty T
  · obtain ⟨t₀⟩ := hT
    obtain ⟨v, hv⟩ := hG t₀ t₀
    have : IsProbabilityMeasure (L.map fun z : BoundedFn T ↦ z t₀ - z t₀) := hv ▸ inferInstance
    have : IsProbabilityMeasure L :=
      Measure.isProbabilityMeasure_of_map (measurable_sub_eval t₀ t₀).aemeasurable
    exact measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_memLp hL
      (fun s t ↦ let ⟨_, hst⟩ := hG s t
        (HasLaw.mk (measurable_sub_eval s t).aemeasurable hst).memLp
          (memLp_id_gaussianReal' 2 (by simp)))
      (exists_pos_le_measure_of_gaussian hG)
  · have hEmpty : IsEmpty T := not_nonempty_iff.1 hT
    have : uniformContinuousSet (canonicalDist (fun t (z : BoundedFn T) ↦ z t) L) = univ :=
      eq_univ_of_forall fun _ ↦ mem_uniformContinuousSet_iff.2 fun _ _ ↦
        ⟨1, one_pos, fun s ↦ hEmpty.elim s⟩
    simp [this]

end TauCeti.BoundedFn

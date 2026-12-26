/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.BoundedFn.Basic

import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Measure.BoundedFn.Tight

/-!
# Intrinsic semimetrics and sample-path continuity for tight Gaussian laws on `ℓ^∞(T)`

For a tight Borel law `L` on `ℓ^∞(T)` whose increments `z ↦ z s - z t` are centred Gaussian, the
increments lie in every finite `Lᵖ(L)` (`TauCeti.BoundedFn.memLp_sub_of_map_gaussianReal`), so the
intrinsic standard-deviation distance `ρ(s, t) = √(∫ (z s - z t)² dL)` is a semimetric via
`TauCeti.BoundedFn.sqrt_integral_sq_sub_triangle`. Moreover, `(T, ρ)` is totally bounded and `L` is
concentrated on `UC(T, ρ)` (van der Vaart, Lemma 18.15).

## Main results

* `TauCeti.BoundedFn.memLp_sub_of_map_gaussianReal`: an increment `z ↦ z s - z t` with Gaussian law
  under `L` belongs to `Lᵖ(L)` for every finite exponent `p`.
* `TauCeti.BoundedFn.totallyBounded_of_isTightMeasureSet_of_gaussian`: for a tight centred
  Gaussian law `L` on `ℓ^∞(T)`, `(T, ρ)` is totally bounded for `ρ(s, t) = √(∫ (z s - z t)² dL)`.
* `TauCeti.BoundedFn.measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_gaussian`:
  for a tight centred Gaussian law `L` on `ℓ^∞(T)`, `L (UC(T, ρ))ᶜ = 0` for
  `ρ(s, t) = √(∫ (z s - z t)² dL)`.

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

/-- If the increment `z ↦ z s - z t` has law `gaussianReal m v` under `L`, then it belongs to
`Lᵖ(L)` for every finite exponent `p`. -/
theorem memLp_sub_of_map_gaussianReal {L : Measure (BoundedFn T)} {s t : T} {m : ℝ} {v : ℝ≥0}
    (h : L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal m v) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun z : BoundedFn T ↦ z s - z t) p L := by
  have h2 : MemLp id p (gaussianReal m v) := memLp_id_gaussianReal' p hp
  rwa [← h, memLp_map_measure_iff h2.aestronglyMeasurable
    (measurable_sub_eval s t).aemeasurable] at h2

/-- If the law of `z ↦ z s - z t` under `L` is `gaussianReal 0 v`, then `∫ (z s - z t)² dL = v`. -/
private theorem integral_sq_sub_eq_of_map_gaussianReal {L : Measure (BoundedFn T)} {s t : T}
    {v : ℝ≥0} (h : L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    ∫ z, (z s - z t) ^ 2 ∂L = (v : ℝ) := by
  have hvar : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
    simpa only [id_eq] using
      (variance_of_integral_eq_zero (μ := gaussianReal 0 v) aemeasurable_id
        integral_id_gaussianReal).symm.trans variance_id_gaussianReal
  rw [← hvar, ← h,
    integral_map (measurable_sub_eval s t).aemeasurable (continuous_pow 2).aestronglyMeasurable]

/-- Uniform lower tail at scale `√(∫ (z s - z t)² dL)` for centred Gaussian increments. -/
private theorem exists_pos_le_measure_of_gaussian {L : Measure (BoundedFn T)}
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    ∃ c > 0, ∀ s t, 0 < √(∫ z, (z s - z t) ^ 2 ∂L) →
      c ≤ L {z | √(∫ z, (z s - z t) ^ 2 ∂L) ≤ |z s - z t|} := by
  refine ⟨gaussianReal 0 1 {x : ℝ | 1 ≤ |x|}, ?_, fun s t hpos ↦ ?_⟩
  · have hvol : volume (Ici (1 : ℝ)) ≠ 0 := by simp
    have hne : gaussianReal 0 1 (Ici (1 : ℝ)) ≠ 0 := fun h ↦
      hvol (gaussianReal_absolutelyContinuous' 0 one_ne_zero h)
    exact (pos_of_ne_zero hne).trans_le
      (measure_mono fun x hx ↦ (mem_Ici.1 hx).trans (le_abs_self x))
  · obtain ⟨v, hv⟩ := hG s t
    have hsq : ∫ z, (z s - z t) ^ 2 ∂L = (v : ℝ) := integral_sq_sub_eq_of_map_gaussianReal hv
    rw [hsq] at hpos ⊢
    have hset : MeasurableSet {x : ℝ | √(v : ℝ) ≤ |x|} :=
      (isClosed_le continuous_const continuous_abs).measurableSet
    have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (√(v : ℝ) * ·) := by
      have := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
      rw [mul_zero, mul_one] at this
      rw [this]
      congr 1
      ext
      exact (Real.sq_sqrt v.coe_nonneg).symm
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
`ρ(s, t) = √(∫ (z s - z t)² dL)`. -/
theorem totallyBounded_of_isTightMeasureSet_of_gaussian {L : Measure (BoundedFn T)}
    (hL : IsTightMeasureSet {L})
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    ∀ δ > 0, ∃ S : Finset T, ∀ t, ∃ s ∈ S, √(∫ z, (z s - z t) ^ 2 ∂L) < δ :=
  totallyBounded_of_isTightMeasureSet_of_le_measure hL (exists_pos_le_measure_of_gaussian hG)

/-- **Sample-path continuity for a tight centred Gaussian law on `ℓ^∞(T)`** (van der Vaart,
Lemma 18.15). If `L` is a tight Borel law on `ℓ^∞(T)` whose increments `z ↦ z s - z t` are centred
Gaussian, then `L` is concentrated on `UC(T, ρ)` for the intrinsic standard-deviation semimetric
`ρ(s, t) = √(∫ (z s - z t)² dL)`. -/
theorem measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_gaussian
    {L : Measure (BoundedFn T)} (hL : IsTightMeasureSet {L})
    (hG : ∀ s t : T, ∃ v : ℝ≥0, L.map (fun z : BoundedFn T ↦ z s - z t) = gaussianReal 0 v) :
    L (uniformContinuousSet fun s t ↦ √(∫ z, (z s - z t) ^ 2 ∂L))ᶜ = 0 := by
  by_cases hT : Nonempty T
  · obtain ⟨t₀⟩ := hT
    obtain ⟨v, hv⟩ := hG t₀ t₀
    have : IsProbabilityMeasure L := ⟨by
      have := congrArg (fun μ : Measure ℝ ↦ μ univ) hv
      rw [Measure.map_apply (measurable_sub_eval t₀ t₀) MeasurableSet.univ, preimage_univ,
        measure_univ (μ := gaussianReal 0 v)] at this
      exact this⟩
    exact measure_uniformContinuousSet_compl_eq_zero_of_isTightMeasureSet_of_memLp hL
      (fun s t ↦ let ⟨_, hst⟩ := hG s t; memLp_sub_of_map_gaussianReal hst (by simp))
      (exists_pos_le_measure_of_gaussian hG)
  · have hEmpty : IsEmpty T := not_nonempty_iff.1 hT
    have : (uniformContinuousSet fun s t : T ↦ √(∫ z, (z s - z t) ^ 2 ∂L)) = univ :=
      eq_univ_of_forall fun _ ↦ mem_uniformContinuousSet_iff.2 fun _ _ ↦
        ⟨1, one_pos, fun s ↦ hEmpty.elim s⟩
    simp [this]

end TauCeti.BoundedFn

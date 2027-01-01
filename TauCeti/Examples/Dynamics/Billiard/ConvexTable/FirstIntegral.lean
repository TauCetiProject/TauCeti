/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.BilliardMap
public import TauCeti.Dynamics.FirstIntegral.ContMDiff
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Dynamics.Annulus.Sides
import TauCeti.Dynamics.Billiard.ConvexTable.FirstIntegral
import TauCeti.Dynamics.Billiard.ConvexTable.InvariantRegion
import TauCeti.Examples.Dynamics.Billiard.ConvexTable.RotationalInvariantCurve

/-!
# First integrals of the circular billiard

Checks for `TauCeti.IsRegularFirstIntegral` and for the invariant regions of
`TauCeti.Dynamics.Billiard.ConvexTable.InvariantRegion`, on the circle of radius `R`, where
`T(s, δ) = (s + 2Rδ, δ)` on the phase cylinder `A = {0 < δ < π}`.

* Every smooth function of `δ` is a first integral of `T` on `A`. So `δ` and `cos δ` are regular
  first integrals on `A`, and `(δ - π/2)²` is regular on `A` minus the curve `δ = π/2` but not on
  `A`.
* The region `S = {0 < δ ≤ π/4}` below the invariant curve `δ = π/4`, together with the curve, is
  mapped onto itself. Regularity on `S` is asked on the curve too: `cos δ` is regular on `S`, and
  `(δ - π/4)²` is regular on `{0 < δ < π/4}` but not on `S`.
* Time reversal: the first integral `δ` on `{0 < δ < π/2}` gives the first integral `π - δ` on
  `{π/2 < δ < π}`.
-/

public section

open Function Set TauCeti ConvexTable
open scoped ContDiff Manifold

namespace TauCeti.Examples.ConvexTableFirstIntegral

variable {R : ℝ} [Fact (0 < 2 * Real.pi * R)]

/-- On the phase cylinder, the billiard ball map of the circle preserves `δ`. -/
theorem billiardMap_circle_snd {x : AddCircle (2 * Real.pi * R) × ℝ} (hx : x.2 ∈ Ioo 0 Real.pi) :
    ((circle R).billiardMap x).2 = x.2 := by
  obtain ⟨θ, δ⟩ := x
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hδ : δ ∈ Ioo 0 Real.pi := hx
  have h := (circle R).billiardMap_mk s hδ
  rw [billiardLift_circle R s hδ] at h
  simpa using congrArg Prod.snd h

/-- `δ` is a regular first integral of the circular billiard on the phase cylinder. -/
theorem isRegularFirstIntegral_snd :
    IsRegularFirstIntegral (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ)
      (mapRel (circle R).billiardMap) (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) Prod.snd where
  isFirstIntegral := isFirstIntegral_mapRel_iff.2 fun _ hx _ ↦ billiardMap_circle_snd hx.2
  contMDiffOn := contMDiffOn_snd
  subset := Subset.rfl
  isRegularPoint x _ := isRegularPoint_snd x

/-- A point of the real line is a regular point of `f` exactly when the derivative is not zero. -/
theorem isRegularPoint_iff_deriv_ne_zero {f : ℝ → ℝ} {t : ℝ} :
    IsRegularPoint 𝓘(ℝ) 𝓘(ℝ) f t ↔ deriv f t ≠ 0 := by
  rw [isRegularPoint_iff_surjective_fderiv, ContinuousLinearMap.surjective_iff_ne_zero, ne_eq,
    ne_eq, ContinuousLinearMap.ext_ring_iff, fderiv_apply_one_eq_deriv, zero_apply]

/-- **Smooth functions of `δ`.** For a `C¹` function `f` and a subset `S` of the phase cylinder,
`f(δ)` is a first integral which is regular on `S` exactly when `f'(δ) ≠ 0` on `S`. -/
theorem isRegularFirstIntegral_comp_snd_iff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {S : Set (AddCircle (2 * Real.pi * R) × ℝ)} (hS : S ⊆ univ ×ˢ Ioo 0 Real.pi) :
    IsRegularFirstIntegral (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (mapRel (circle R).billiardMap)
      (univ ×ˢ Ioo 0 Real.pi) S (f ∘ Prod.snd) ↔ ∀ x ∈ S, deriv f x.2 ≠ 0 := by
  simp only [← isRegularPoint_iff_deriv_ne_zero]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · exact (h.isRegularPoint x hx).of_comp
      (hf.contMDiff.mdifferentiableAt one_ne_zero) mdifferentiableAt_snd
  · exact (isRegularFirstIntegral_snd.mono_right hS).comp_left (V := univ)
      hf.contMDiff.contMDiffOn (mapsTo_univ _ _) h

/-- `cos δ` is a regular first integral on the phase cylinder. -/
theorem isRegularFirstIntegral_cos :
    IsRegularFirstIntegral (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (mapRel (circle R).billiardMap)
      (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi) (Real.cos ∘ Prod.snd) :=
  (isRegularFirstIntegral_comp_snd_iff Real.contDiff_cos Subset.rfl).2 fun x hx ↦ by
    simpa using (Real.sin_pos_of_mem_Ioo hx.2).ne'

/-- `(δ - c)²` is regular on `S` exactly when `S` does not meet the curve `δ = c`. -/
theorem isRegularFirstIntegral_sub_sq_iff (c : ℝ) {S : Set (AddCircle (2 * Real.pi * R) × ℝ)}
    (hS : S ⊆ univ ×ˢ Ioo 0 Real.pi) :
    IsRegularFirstIntegral (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (mapRel (circle R).billiardMap)
      (univ ×ˢ Ioo 0 Real.pi) S ((fun t ↦ (t - c) ^ 2) ∘ Prod.snd) ↔ ∀ x ∈ S, x.2 ≠ c := by
  rw [isRegularFirstIntegral_comp_snd_iff (by fun_prop) hS]
  simp [sub_eq_zero]

/-- `(δ - π/2)²` is regular off the curve `δ = π/2` and not on the whole phase cylinder. -/
example :
    IsRegularFirstIntegral (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (mapRel (circle R).billiardMap)
      (univ ×ˢ Ioo 0 Real.pi) ((univ ×ˢ Ioo 0 Real.pi) \ {x | x.2 = Real.pi / 2})
      ((fun t ↦ (t - Real.pi / 2) ^ 2) ∘ Prod.snd) ∧
    ¬ IsRegularFirstIntegral (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (mapRel (circle R).billiardMap)
      (univ ×ˢ Ioo 0 Real.pi) (univ ×ˢ Ioo 0 Real.pi)
      ((fun t ↦ (t - Real.pi / 2) ^ 2) ∘ Prod.snd) := by
  rw [isRegularFirstIntegral_sub_sq_iff _ sdiff_subset,
    isRegularFirstIntegral_sub_sq_iff _ Subset.rfl]
  exact ⟨fun x hx ↦ hx.2, fun h ↦ h (0, Real.pi / 2)
    ⟨mem_univ _, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩ rfl⟩

/-- The region `{0 < δ ≤ π/4}` is mapped onto itself. -/
example : (circle R).billiardMap '' {x | 0 < x.2 ∧ x.2 ≤ Real.pi / 4} =
    {x | 0 < x.2 ∧ x.2 ≤ Real.pi / 4} := by
  have hc : Real.pi / 4 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  exact (circle R).image_billiardMap_setOf_le_graph (ψ := fun _ ↦ ⟨_, hc⟩) continuous_const
    (ConvexTableRotationalInvariantCurve.isRotationalInvariantCurve_circle hc)

/-- Regularity on `{0 < δ ≤ π/4}` is asked on the boundary curve `δ = π/4` too: `cos δ` is regular
there, and `(δ - π/4)²` is regular on `{0 < δ < π/4}` only. -/
example :
    IsRegularFirstIntegral (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (mapRel (circle R).billiardMap)
      (univ ×ˢ Ioo 0 Real.pi) {x | 0 < x.2 ∧ x.2 ≤ Real.pi / 4} (Real.cos ∘ Prod.snd) ∧
    IsRegularFirstIntegral (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (mapRel (circle R).billiardMap)
      (univ ×ˢ Ioo 0 Real.pi) {x | 0 < x.2 ∧ x.2 < Real.pi / 4}
      ((fun t ↦ (t - Real.pi / 4) ^ 2) ∘ Prod.snd) ∧
    ¬ IsRegularFirstIntegral (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) (mapRel (circle R).billiardMap)
      (univ ×ˢ Ioo 0 Real.pi) {x | 0 < x.2 ∧ x.2 ≤ Real.pi / 4}
      ((fun t ↦ (t - Real.pi / 4) ^ 2) ∘ Prod.snd) := by
  have hle : {x : AddCircle (2 * Real.pi * R) × ℝ | 0 < x.2 ∧ x.2 ≤ Real.pi / 4} ⊆
      univ ×ˢ Ioo 0 Real.pi :=
    fun x hx ↦ ⟨mem_univ _, hx.1, hx.2.trans_lt (by linarith [Real.pi_pos])⟩
  have hlt : {x : AddCircle (2 * Real.pi * R) × ℝ | 0 < x.2 ∧ x.2 < Real.pi / 4} ⊆
      univ ×ˢ Ioo 0 Real.pi := fun x hx ↦ hle ⟨hx.1, hx.2.le⟩
  rw [isRegularFirstIntegral_sub_sq_iff _ hlt, isRegularFirstIntegral_sub_sq_iff _ hle]
  exact ⟨isRegularFirstIntegral_cos.mono_right hle, fun x hx ↦ hx.2.ne,
    fun h ↦ h (0, Real.pi / 4) ⟨by positivity, le_rfl⟩ rfl⟩

/-- Time reversal turns the first integral `δ` on `{0 < δ < π/2}` into the first integral `π - δ`
on `{π/2 < δ < π}`. -/
example : IsFirstIntegral (mapRel (circle R).billiardMap)
    {x : AddCircle (2 * Real.pi * R) × ℝ | Real.pi / 2 < x.2 ∧ x.2 < Real.pi}
    fun x ↦ Real.pi - x.2 := by
  have hU : {x : AddCircle (2 * Real.pi * R) × ℝ | 0 < x.2 ∧ x.2 < Real.pi / 2} ⊆
      univ ×ˢ Ioo 0 Real.pi := fun x hx ↦ ⟨mem_univ _, hx.1, hx.2.trans (half_lt_self Real.pi_pos)⟩
  refine ((circle R).isFirstIntegral_comp_reversal hU
    (isRegularFirstIntegral_snd.isFirstIntegral.mono hU)).mono fun x hx ↦ ?_
  exact ⟨(x.1, Real.pi - x.2), ⟨sub_pos.2 hx.2, by linarith [hx.1]⟩, by simp⟩

end TauCeti.Examples.ConvexTableFirstIntegral

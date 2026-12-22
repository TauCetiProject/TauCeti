/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.Euclidean
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Group.Prod

/-!
# The norm of a weak differential for the maximum norm of the plane

The norm of the weak differential of a map of a Euclidean domain is the operator norm for the given
norms of source and target, with no reference to an inner product. On the plane `ℝ × ℝ` with the
norm `max |x₁| |x₂|`, the function `f(x) = x₁ + x₂` has `‖Df‖ = 2`, the dual norm of `(1, 1)`
(`TauCeti.Examples.ae_norm_weakDifferential_add_eq_two`). The Euclidean norm would give `√2`.
-/

public section

open MeasureTheory TopologicalSpace
open scoped Manifold

namespace TauCeti.Examples

/-- For the maximum norm of `ℝ × ℝ`, the linear form `x ↦ x₁ + x₂` has operator norm `2`. -/
theorem norm_fst_add_snd :
    ‖ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ‖ = 2 := by
  refine le_antisymm ((norm_add_le _ _).trans ?_) ?_
  · exact (add_le_add (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans_eq one_add_one_eq_two
  · have h := (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).le_opNorm (1, 1)
    simpa [one_add_one_eq_two] using h

/-- On an open subset `Ω` of the plane with the maximum norm, every weak differential of the
restriction of `f(x) = x₁ + x₂` has norm `2` almost everywhere. -/
theorem ae_norm_weakDifferential_add_eq_two {Ω : Opens (ℝ × ℝ)}
    {Df : (x : Ω) → TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (x.val.1 + x.val.2)}
    (hDf : HasWeakMFDerivMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ)
      ((fun x : ℝ × ℝ ↦ x.1 + x.2) ∘ ((↑) : Ω → ℝ × ℝ)) Df) :
    ∀ᶠ x : Ω in Manifold.ae 𝓘(ℝ, ℝ × ℝ) Ω, norm (E := ℝ × ℝ →L[ℝ] ℝ) (Df x) = 2 := by
  have _ : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL : HasWeakFDerivOn volume Ω (fun x : ℝ × ℝ ↦ x.1 + x.2) fun _ ↦ L := by
    have h := (L.contDiff (n := 1)).contDiffOn (s := Ω) |>.hasWeakFDerivOn_fderiv (μ := volume)
    have hd : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [hd] at h
    exact h
  exact (hDf.ae_norm_eq_of_hasWeakFDerivOn hL).mono fun _ hx ↦
    hx.trans norm_fst_add_snd

end TauCeti.Examples

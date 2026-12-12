/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic
public import TauCeti.Analysis.Complex.VerticalStrip.Disk
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# Harmonic majorants bound the complex interpolation norm

Let `(X₀, X₁)` be a compatible couple of complex normed spaces, `0 < θ < 1`, and let `F` be a
bounded-boundary strip function with boundary traces `g = (g₀, g₁)` and `F θ = u`. The
three-lines bound `‖u‖_θ ≤ max ‖g₀‖ ‖g₁‖` uses only the suprema of the boundary norms. The finer
bound proved here averages their logarithms against the harmonic measure of the strip seen from
`θ`: transport the two boundary lines to the unit circle by the conformal map
`TauCeti.Complex.HadamardThreeLines.stripToDisk θ`, which sends `θ` to the centre. If `φ` is a
continuous function on the circle with `‖g₀ t‖ ≤ exp (φ (stripToDisk θ (t i)))` and
`‖g₁ t‖ ≤ exp (φ (stripToDisk θ (1 + t i)))` for all real `t`, then

`‖u‖_θ ≤ exp (⨍ φ)`,

where `⨍ φ` is the average of `φ` over the unit circle
(`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_le_exp_circleAverage`).

The bound is the vector-valued form of the estimate of `log ‖F θ‖` by the Poisson integral of the
logarithms of the boundary norms. It lets the boundary bounds vary along the lines, which is what
is needed to compare complex interpolation of vector-valued `ℓ^q` sums with the `ℓ^q` sums of
the interpolation spaces of the coordinates.

## The argument

For `η > 0`, multiply `F` by a bounded holomorphic function `m` on the strip with
`‖m‖ ≤ exp (η - φ ∘ stripToDisk θ)` on both boundary lines and `‖m θ‖ = exp (-⨍ φ)`
(`TauCeti.Complex.HadamardThreeLines.exists_diffContOnCl_norm_le_exp_sub_stripToDisk`). The
product has boundary traces of norm at most `exp η` and value `m θ • u` at `θ`, so
`exp (-⨍ φ) ‖u‖_θ ≤ exp η`. Let `η → 0`.

## References

* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.3 and §5.1.
-/

public section

open Complex Complex.HadamardThreeLines Metric Set
open scoped BoundedContinuousFunction

namespace TauCeti.CompatibleCouple.ComplexMethodSpace

open TauCeti.Complex.HadamardThreeLines

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℂ X₀ X₁ V} {θ : ℝ}

/-- **Harmonic majorant bound.** Let `0 < θ < 1` and let `F` be a bounded-boundary strip function
with traces `g` and `F θ = u`. If `φ` is continuous on the unit circle and dominates the
logarithms of the boundary norms of `F`, transported to the circle by `stripToDisk θ`, then
`‖u‖_θ ≤ exp (⨍ φ)`, where `⨍ φ` is the average of `φ` over the unit circle. -/
theorem norm_le_exp_circleAverage (hθ : θ ∈ Ioo 0 1) {u : C.ComplexMethodSpace θ}
    {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)} (hF : C.IsBoundedStripFunction F g)
    (hu : toSum u = F θ) {φ : ℂ → ℝ} (hφ : ContinuousOn φ (sphere 0 1))
    (h₀ : ∀ t : ℝ, ‖g.1 t‖ ≤ Real.exp (φ (stripToDisk θ (t * I))))
    (h₁ : ∀ t : ℝ, ‖g.2 t‖ ≤ Real.exp (φ (stripToDisk θ (1 + t * I)))) :
    ‖u‖ ≤ Real.exp (Real.circleAverage φ 0 1) := by
  refine Real.le_of_forall_pos_le_exp_mul (c := 1) fun η hη ↦ ?_
  obtain ⟨m, hm, ⟨K, hK⟩, hm₀, hm₁, hmθ⟩ :=
    exists_diffContOnCl_norm_le_exp_sub_stripToDisk hθ hφ hη
  have hmc : ContinuousOn m (verticalClosedStrip 0 1) := by
    simpa [closure_verticalStrip zero_lt_one] using hm.continuousOn
  -- The multiplied boundary traces have norm at most `exp η`.
  have hb {a : ℂ} {x s : ℝ} (ha : ‖a‖ ≤ Real.exp (η - s)) (hx : x ≤ Real.exp s) (hx0 : 0 ≤ x) :
      ‖a‖ * x ≤ Real.exp η := by
    calc ‖a‖ * x ≤ Real.exp (η - s) * Real.exp s := by gcongr
      _ = Real.exp η := by rw [← Real.exp_add, sub_add_cancel]
  have hB₀ (t : ℝ) : ‖m (t * I) • g.1 t‖ ≤ Real.exp η :=
    (norm_smul _ _).trans_le (hb (hm₀ t) (h₀ t) (norm_nonneg _))
  have hB₁ (t : ℝ) : ‖m (1 + t * I) • g.2 t‖ ≤ Real.exp η :=
    (norm_smul _ _).trans_le (hb (hm₁ t) (h₁ t) (norm_nonneg _))
  have hc₀ : Continuous fun t : ℝ ↦ m (t * I) • g.1 t :=
    (hmc.comp_continuous (by fun_prop) fun t ↦ by simp [verticalClosedStrip]).smul g.1.continuous
  have hc₁ : Continuous fun t : ℝ ↦ m (1 + t * I) • g.2 t :=
    (hmc.comp_continuous (by fun_prop) fun t ↦ by simp [verticalClosedStrip]).smul g.2.continuous
  let g₀ : ℝ →ᵇ X₀ := .ofNormedAddCommGroup _ hc₀ (Real.exp η) hB₀
  let g₁ : ℝ →ᵇ X₁ := .ofNormedAddCommGroup _ hc₁ (Real.exp η) hB₁
  have hG := hF.smul hm hK (g' := (g₀, g₁)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hle := norm_le_of_isBoundedStripFunction (u := m θ • u) ⟨hθ.1.le, hθ.2.le⟩ hG
    (by rw [map_smul, hu])
  have hg : ‖(g₀, g₁)‖ ≤ Real.exp η :=
    max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₀ (Real.exp_pos η).le hB₀)
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hc₁ (Real.exp_pos η).le hB₁)
  rw [norm_smul, hmθ] at hle
  have key := mul_le_mul_of_nonneg_left (hle.trans hg) (Real.exp_pos (Real.circleAverage φ 0 1)).le
  rw [mul_one, mul_comm]
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at key

end TauCeti.CompatibleCouple.ComplexMethodSpace

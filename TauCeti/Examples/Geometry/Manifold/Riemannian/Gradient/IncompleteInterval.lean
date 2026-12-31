/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Real
import Mathlib.Analysis.Calculus.MeanValue

/-!
# No Gaffney cutoffs on a bounded interval

On a complete Riemannian manifold there are smooth compactly supported cutoffs which equal one on a
prescribed compact set and have arbitrarily small gradients
(`TauCeti.Manifold.exists_contMDiff_hasCompactSupport_norm_mgradient_le`). Completeness cannot be
dropped. On the open interval `(0, 1)` with its flat metric, a compactly supported smooth function
extends by zero to the real line, so if its gradient has length at most one, its value at `1 / 2` is
at most `1 / 2`.

## Main results

* `TauCeti.Manifold.not_exists_contMDiff_hasCompactSupport_norm_mgradient_le_one_Ioo`: no
  compactly supported smooth function on `(0, 1)` with value one at `1 / 2` has gradient of length
  at most one.
-/

public section

open Bundle Set TopologicalSpace
open scoped ContDiff Gradient Manifold

namespace TauCeti.Manifold

/-- **There are no Gaffney cutoffs on the incomplete interval `(0, 1)`**: for the flat metric, no
compactly supported smooth function with value one at `1 / 2` has gradient of length at most one. -/
theorem not_exists_contMDiff_hasCompactSupport_norm_mgradient_le_one_Ioo :
    let U : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
    let g := (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
    let : RiemannianBundle (fun r : U ↦ TangentSpace 𝓘(ℝ) r) :=
      ⟨(g.restrictOpenTangentSpace U).toRiemannianMetric⟩
    ¬ ∃ χ : U → ℝ, ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      χ ⟨1 / 2, by constructor <;> norm_num⟩ = 1 ∧ ∀ x, ‖mgradient 𝓘(ℝ) χ x‖ ≤ 1 := by
  rintro U g _ ⟨χ, hχ, hχc, hχ1, hχd⟩
  let f : ℝ → ℝ := Subtype.val.extend χ 0
  have hfχ (x : U) : f x = χ x := Subtype.val_injective.extend_apply _ _ _
  have hf0 (t : ℝ) (ht : t ∉ U) : f t = 0 :=
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ ht (hx ▸ x.property)
  have hf : Differentiable ℝ f :=
    (hχ.extend_zero hχc).contDiff.differentiable (by simp)
  -- The mean value theorem on `[0, 1 / 2]` gives a point of `(0, 1)` where the derivative is `2`.
  obtain ⟨c, hc, hfc⟩ := exists_deriv_eq_slope f (a := 0) (b := 1 / 2) (by norm_num)
    hf.continuous.continuousOn hf.differentiableOn
  have hf1 : f (1 / 2) = 1 := (hfχ ⟨1 / 2, _⟩).trans hχ1
  have hx := pow_le_one₀ (n := 2) (norm_nonneg _) (hχd ⟨c, hc.1, hc.2.trans (by norm_num)⟩)
  rw [show χ = fun x : U ↦ f x from funext fun x ↦ (hfχ x).symm,
    sq_norm_mgradient_restrictOpenTangentSpace_real_eq_sq_deriv U f, hfc, hf1,
    hf0 0 fun h ↦ lt_irrefl _ h.1] at hx
  norm_num at hx

end TauCeti.Manifold

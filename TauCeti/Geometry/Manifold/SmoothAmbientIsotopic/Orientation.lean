/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.SmoothAmbientIsotopic.Basic
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Orientation

/-!
# Orientation preservation under smooth ambient isotopy

A smooth self-diffeomorphism ambient isotopic to the identity preserves every orientation of
its manifold.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothAmbientIsotopic

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Fintype ι]

/-- A smooth self-diffeomorphism smoothly ambient isotopic to the identity preserves the
orientation at every point. -/
theorem isOrientationPreservingAt {f : M ≃ₘ⟮I, I⟯ M}
    (hf : SmoothAmbientIsotopic f.toContMDiffMap (Diffeomorph.refl I M ∞).toContMDiffMap)
    (o : Manifold.Orientation I M ι) (x : M) : o.IsOrientationPreservingAt o f x := by
  obtain ⟨Φ, hΦ⟩ := smoothAmbientIsotopic_def.mp hf.symm
  have hfinal : ⇑Φ.final = f := funext fun y ↦ by
    simpa only [ContMDiffMap.comp_apply, Diffeomorph.coe_coe, Diffeomorph.coe_refl, id_eq] using
      DFunLike.congr_fun hΦ y
  rw [← hfinal]
  exact Φ.isOrientationPreservingAt_final (by simp) o x

end TauCeti.SmoothAmbientIsotopic

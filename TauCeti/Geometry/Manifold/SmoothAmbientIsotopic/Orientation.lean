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
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Orientation preservation under smooth ambient isotopy

For `1 ≤ n`, a `C^n` self-map of a `C^n` manifold that is ambient isotopic to the identity
through a `C^n` diffeotopy preserves every orientation of the manifold.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.SmoothAmbientIsotopic

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I n M] [Fintype ι]

/-- A `C^n` self-map ambient isotopic to the identity through a `C^n` diffeotopy preserves the
orientation at every point when `1 ≤ n`. -/
theorem isOrientationPreservingAt {f : C^n⟮I, M; I, M⟯}
    (hf : SmoothAmbientIsotopic f ContMDiffMap.id) (hn : 1 ≤ n)
    (o : Manifold.Orientation I M ι) (x : M) :
    let : IsManifold I 1 M := .of_le hn
    o.IsOrientationPreservingAt o f x := by
  let : IsManifold I 1 M := .of_le hn
  obtain ⟨Φ, hΦ⟩ := smoothAmbientIsotopic_def.mp hf.symm
  have hfinal : ⇑Φ.final = f := by
    simpa only [ContMDiffMap.coe_comp, ContMDiffMap.coe_id, Diffeomorph.coe_coe,
      Function.comp_id] using congrArg DFunLike.coe hΦ
  rw [← hfinal]
  exact Φ.isOrientationPreservingAt_final hn o x

end TauCeti.SmoothAmbientIsotopic

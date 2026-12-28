/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Charts centred at a point

On a `C^n` manifold with boundaryless model, every point `x` has a chart with values in the model
vector space `E` which is `C^n` with `C^n` inverse and sends `x` to the origin
(`TauCeti.exists_openPartialHomeomorph_apply_eq_zero`). It is the extended chart at `x` followed by
a translation.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [I.Boundaryless] (n : ℕ∞ω)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I n M]

/-- **Charts centred at a point.** Every point `x` of a `C^n` manifold with boundaryless model is
sent to the origin by a chart with values in the model vector space, `C^n` with `C^n` inverse. -/
theorem exists_openPartialHomeomorph_apply_eq_zero (x : M) :
    ∃ φ : OpenPartialHomeomorph M E, x ∈ φ.source ∧ φ x = 0 ∧
      ContMDiffOn I 𝓘(𝕜, E) n φ φ.source ∧ ContMDiffOn 𝓘(𝕜, E) I n φ.symm φ.target := by
  set e : OpenPartialHomeomorph M E :=
    (chartAt H x).trans I.toHomeomorph.toOpenPartialHomeomorph with he
  have hsource : e.source = (chartAt H x).source := by simp [he]
  have htarget : e.target = (extChartAt I x).target := by
    rw [extChartAt_target, he]
    ext v
    simp [I.range_eq_univ, ModelWithCorners.toHomeomorph]
  have hsmooth : ContMDiffOn I 𝓘(𝕜, E) n e e.source := hsource ▸ contMDiffOn_extChartAt
  have hsmooth' : ContMDiffOn 𝓘(𝕜, E) I n e.symm e.target := htarget ▸ contMDiffOn_extChartAt_symm x
  refine ⟨e.trans (Homeomorph.addRight (-e x)).toOpenPartialHomeomorph, ?_, ?_, ?_, ?_⟩
  · simp [hsource]
  · simp
  · refine ((contDiff_id.add (contDiff_const (c := -e x))).contMDiff.comp_contMDiffOn hsmooth).mono
      fun y hy ↦ ?_
    simpa using hy
  · refine hsmooth'.comp (contDiff_id.add (contDiff_const (c := - -e x))).contMDiff.contMDiffOn
      fun v hv ↦ ?_
    simpa using hv

end TauCeti

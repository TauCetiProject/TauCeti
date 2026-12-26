/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-!
# Evaluation of differential forms is continuous in the form

For the compact derivative topology `ContMDiffSection.frameTopology` on the smooth `k`-forms of a
manifold modelled on a locally compact space, given by frames whose domains cover the manifold, the
value `φ(v₁, …, v_k)` is jointly continuous in the form `φ` and the tangent vectors
(`TauCeti.SmoothForm.continuous_apply_of_continuous_frameTopology`).

## Main results

* `TauCeti.SmoothForm.continuous_apply_of_continuous_frameTopology`: the values of a continuous
  family of forms on a continuous family of tangent vectors are continuous.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Section 2.1 (the weak, or compact-open, `C^r` topology).
-/

public section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {ι : Type*}
  (e : ι → Trivialization (E [⋀^Fin k]→L[ℝ] F)
    (π (E [⋀^Fin k]→L[ℝ] F) fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] Trivial M F x))
  [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- **The values of a form depend continuously on the form.** Let the forms `φ y` depend
continuously on `y` for the compact derivative topology of a system of frames whose domains cover
the manifold, and let the tangent vectors `v y j` at `f y` depend continuously on `y` in the tangent
bundle. Then `y ↦ φ y (v y)` is continuous. -/
theorem continuous_apply_of_continuous_frameTopology (hcover : ∀ x, ∃ i, x ∈ U i)
    {Y : Type*} [TopologicalSpace Y] {φ : Y → SmoothForm I M F k}
    (hφ : @Continuous _ _ _ (ContMDiffSection.frameTopology e U hU)
      fun y ↦ (φ y).toContMDiffSection)
    {f : Y → M} {v : (y : Y) → Fin k → TangentSpace I (f y)} (hf : Continuous f)
    (hv : ∀ j, Continuous fun y ↦ (⟨f y, v y j⟩ : TangentBundle I M)) :
    Continuous fun y ↦ (φ y).val (f y) (v y) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := ∞) e U hU
  have h := (ContMDiffSection.continuous_totalSpace_eval e U hU hcover).comp (hφ.prodMk hf)
  refine continuous_iff_continuousAt.2 fun y ↦ ?_
  refine tendsto_continuousAlternatingMap_tangentSpace_apply ?_ fun j ↦ (hv j).tendsto y
  simpa only [Function.comp_def, toContMDiffSection_apply] using h.tendsto y

end TauCeti.SmoothForm

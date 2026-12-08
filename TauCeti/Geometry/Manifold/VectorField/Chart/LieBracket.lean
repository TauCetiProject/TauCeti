/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Lie bracket read in a chart away from its centre

Mathlib defines the Lie bracket `mlieBracket I V W y` of two vector fields at `y` by reading them
in the extended chart at `y` itself. To compare objects built at different points of a chart
domain, one wants instead to read everything in a single chart: if `y` lies in the domain of the
extended chart `φ` at `x`, and `Vₓ`, `Wₓ` are the coordinate representatives of `V` and `W` in that
chart (their pullbacks along `φ.symm` within `range I`), then

`dφ_y [V, W]_y = [Vₓ, Wₓ](φ y)`,

the Lie bracket of the representatives within `range I` at `φ y`
(`VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm_eq_mfderiv`). This is Mathlib's
naturality of the bracket under pullback, `VectorField.mpullback_mlieBracketWithin`, applied to
the chart `φ`. At the chart centre it is
`VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm`.

The model may have boundary or corners: all derivatives in the chart are taken within `range I`.
The two facts about representatives used along the way hold at every point of the chart domain:
a vector field differentiable at `y` has a representative differentiable within `range I` at
`φ y`, and near `y` a vector field is the pullback along `φ` of its representative.

## Main results

* `MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem`:
  differentiability of the representative at the chart image of any point of the chart domain.
* `VectorField.eventuallyEq_mpullback_mpullbackWithin_extChartAt_of_mem`: near any point of the
  chart domain, a vector field is the chart pullback of its representative.
* `VectorField.lieBracketWithin_mpullbackWithin_extChartAt_symm_eq_mfderiv`: the Lie bracket of
  the representatives is the chart derivative of the Lie bracket.
-/

public section

open Set VectorField
open scoped Manifold Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V W : (x : M) → TangentSpace I x} {x y : M}

/-- A vector field which is differentiable at a point `y` of the domain of the extended chart at
`x` has a representative in that chart differentiable within `range I` at the chart image of `y`.
Away from the chart centre the representative is the fibre coordinate in the trivialization at `x`
rather than at `y`, so the change of trivialization must be differentiable, which needs a `C²`
manifold. -/
theorem MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem
    [IsManifold I 2 M] (hV : MDiffAt (T% V) y) (hy : y ∈ (extChartAt I x).source) :
    DifferentiableWithinAt 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (range I) (extChartAt I x y) := by
  have hbase : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by simpa using hy
  have hc := ((trivializationAt E (TangentSpace I) x).mdifferentiableAt_section_iff I V hbase).1 hV
  -- The fibre coordinate of `V` in the trivialization at `x`, composed with the inverse chart.
  have hcomp : MDifferentiableWithinAt 𝓘(𝕜, E) 𝓘(𝕜, E)
      ((fun y ↦ (trivializationAt E (TangentSpace I) x (V y)).2) ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x y) := by
    refine MDifferentiableAt.comp_mdifferentiableWithinAt (I' := I) _ ?_
      (mdifferentiableWithinAt_extChartAt_symm ((extChartAt I x).map_source hy))
    rwa [(extChartAt I x).left_inv hy]
  rw [mdifferentiableWithinAt_iff_differentiableWithinAt] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin' hy] with z hz
    rw [Function.comp_apply, ← mpullbackWithin_extChartAt_symm_apply V
      ((extChartAt I x).map_target hz), (extChartAt I x).right_inv hz]
  · rw [mpullbackWithin_extChartAt_symm_apply V hy, Function.comp_apply,
      (extChartAt I x).left_inv hy]

namespace VectorField

/-- Near a point `y` of the domain of the extended chart at `x`, a vector field is the pullback
along that chart of its representative in the chart. At the chart centre this is Mathlib's
`VectorField.eventuallyEq_mpullback_mpullbackWithin_extChartAt`. -/
theorem eventuallyEq_mpullback_mpullbackWithin_extChartAt_of_mem [IsManifold I 1 M]
    (V : (x : M) → TangentSpace I x) (hy : y ∈ (extChartAt I x).source) :
    V =ᶠ[𝓝 y] mpullback I 𝓘(𝕜, E) (extChartAt I x)
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)) := by
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
  rw [mpullback_apply, mpullbackWithin_apply,
    ← (isInvertible_mfderiv_extChartAt hz).inverse_comp_apply_of_right,
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hz, (extChartAt I x).left_inv hz]
  simp only [ContinuousLinearMap.inverse_id, ContinuousLinearMap.coe_id', id_eq]
  -- The tangent spaces at `z` and at its round trip through the chart are the same type, and the
  -- two sides are the same vector.
  rfl

/-- **The Lie bracket in a chart away from its centre.** For a point `y` of the domain of the
extended chart `φ` at `x` and vector fields `V`, `W` differentiable at `y`, the Lie bracket within
`range I` of their representatives in the chart, at `φ y`, is the image of `[V, W]_y` under the
derivative of `φ` at `y`. -/
theorem lieBracketWithin_mpullbackWithin_extChartAt_symm_eq_mfderiv [CompleteSpace E]
    [IsManifold I (minSmoothness 𝕜 2) M] (hy : y ∈ (extChartAt I x).source)
    (hV : MDiffAt (T% V) y) (hW : MDiffAt (T% W) y) :
    lieBracketWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I)) (range I)
      (extChartAt I x y) =
        mfderiv I 𝓘(𝕜, E) (extChartAt I x) y (mlieBracket I V W y) := by
  have : IsManifold I 2 M := .of_le (le_minSmoothness (𝕜 := 𝕜))
  have : IsManifold I 1 M := .of_le (n := 2) (by norm_num)
  have hy' : y ∈ (chartAt H x).source := by simpa using hy
  -- Naturality of the bracket under the chart, which maps all of `M` into `range I`.
  have key := mpullback_mlieBracketWithin (I := I) (I' := 𝓘(𝕜, E)) (f := extChartAt I x)
    (V := mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
    (W := mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm W (range I))
    (x₀ := y) (s := univ) (t := range I)
    (TauCeti.mdifferentiableWithinAt_vectorSpace_iff_differentiableWithinAt.2
      (hV.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem hy))
    (TauCeti.mdifferentiableWithinAt_vectorSpace_iff_differentiableWithinAt.2
      (hW.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem hy))
    uniqueMDiffOn_univ (contMDiffAt_extChartAt' hy') (mem_univ _) le_rfl
    (by
      rw [show extChartAt I x ⁻¹' range I = univ from eq_univ_of_forall fun z ↦ by simp]
      exact Filter.univ_mem)
  rw [mlieBracketWithin_univ,
    ((eventuallyEq_mpullback_mpullbackWithin_extChartAt_of_mem V hy).mlieBracket_vectorField_eq
      (eventuallyEq_mpullback_mpullbackWithin_extChartAt_of_mem W hy)).symm,
    mpullback_apply, mlieBracketWithin_eq_lieBracketWithin] at key
  rw [← key]
  exact ((isInvertible_mfderiv_extChartAt hy).self_apply_inverse _).symm

end VectorField

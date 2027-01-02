/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.VectorField.MappingTorus

/-!
# The maximal flow of the suspension vector field

Let `φ` be a diffeomorphism of a locally compact Hausdorff smooth manifold. On its mapping
torus, both the suspension vector field `T = ∂_t` and its negative are complete. The maximal
flow of `T` translates the real coordinate of a representative by the elapsed time, and that of
`-T` translates it by the opposite amount. If `φ^d x = x`, both flows return `[t, x]` to itself at
time `d`. These descriptions allow manifolds with boundary.

## Main results

* `TauCeti.SmoothMappingTorus.flowOf_timeVectorField`: the flow of `T` is the suspension flow.
* `TauCeti.SmoothMappingTorus.flowOf_neg_timeVectorField`: the flow of `-T` is the suspension flow
  run backwards.
* `TauCeti.SmoothMappingTorus.isCompleteVectorField_timeVectorField` and
  `TauCeti.SmoothMappingTorus.isCompleteVectorField_neg_timeVectorField`: both fields are complete.
* `TauCeti.SmoothMappingTorus.flowOf_timeVectorField_mk_of_isPeriodicPt` and
  `TauCeti.SmoothMappingTorus.flowOf_neg_timeVectorField_mk_of_isPeriodicPt`: periodic points of
  `φ` give returns of both flows.

## References

* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3
  (the suspension of a diffeomorphism).
-/

public section

open Function
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-- The suspension vector field is complete: its orbits are those of the suspension flow, which
is defined for all times. -/
theorem isCompleteVectorField_timeVectorField : IsCompleteVectorField (timeVectorField φ) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun y ↦
    ⟨fun s ↦ flow φ s y, by simp, isMIntegralCurve_flow φ y⟩

/-- Reversing the suspension orbits gives a global integral curve of `-T` through every point. -/
theorem isCompleteVectorField_neg_timeVectorField : IsCompleteVectorField (-timeVectorField φ) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun y ↦
    ⟨fun s ↦ flow φ (-s) y, by simp, (isMIntegralCurve_flow φ y).comp_neg⟩

/-- The maximal flow of the suspension field is defined at every time and point. -/
@[simp high]
theorem mem_flowDomain_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    (s, y) ∈ flowDomain (timeVectorField φ) :=
  (isCompleteVectorField_timeVectorField φ).mem_flowDomain s y

/-- The maximal flow of the negative suspension field is defined at every time and point.
Not `@[simp]`: `simp` proves it by `TauCeti.mem_flowDomain_neg_iff`. -/
theorem mem_flowDomain_neg_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    (s, y) ∈ flowDomain (-timeVectorField φ) :=
  (isCompleteVectorField_neg_timeVectorField φ).mem_flowDomain s y

/-- The maximal flow of `T` is the suspension flow, sending `[t, x]` to `[t + s, x]` at time `s`. -/
@[simp high]
theorem flowOf_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    flowOf (timeVectorField φ) s y = flow φ s y := by
  simpa using (isMIntegralCurve_flow φ y).flowOf_eq
    (fun _ ↦ contMDiff_timeVectorField φ _) s

/-- The maximal flow of `-T` runs the suspension flow backwards, sending `[t, x]` to `[t - s, x]`
at time `s`. -/
@[simp high]
theorem flowOf_neg_timeVectorField (s : ℝ) (y : SmoothMappingTorus φ) :
    flowOf (-timeVectorField φ) s y = flow φ (-s) y := by
  simpa using (isMIntegralCurve_flow φ y).comp_neg.flowOf_eq
    (fun _ ↦ (contMDiff_timeVectorField (n := 1) φ).neg_section _) s

/-- At a periodic point `x` of `φ` of period `d`, the flow of the suspension vector field returns
`[t, x]` to itself at time `d`. -/
theorem flowOf_timeVectorField_mk_of_isPeriodicPt {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x)
    (t : ℝ) : flowOf (timeVectorField φ) d (mk φ t x) = mk φ t x := by
  rw [flowOf_timeVectorField, flow_mk]
  exact periodic_mk hx t

/-- The reversed suspension also returns `[t, x]` to itself at time `d` when `φ^d x = x`. -/
theorem flowOf_neg_timeVectorField_mk_of_isPeriodicPt {d : ℕ} {x : M} (hx : IsPeriodicPt φ d x)
    (t : ℝ) : flowOf (-timeVectorField φ) d (mk φ t x) = mk φ t x := by
  rw [flowOf_neg_timeVectorField, flow_mk]
  exact (periodic_mk hx).neg t

end SmoothMappingTorus

end TauCeti

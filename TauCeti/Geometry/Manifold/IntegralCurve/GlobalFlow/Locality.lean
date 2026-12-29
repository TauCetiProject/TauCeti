/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.Flow.Locality

/-!
# The global flow depends only on the field along the orbits

Let `X` and `Y` be complete `C¹` vector fields on a Hausdorff boundaryless manifold with complete
model space, which agree on an open set `O`. If the orbit of `y` for `X` stays in `O` between the
times `0` and `t`, then the time-`t` maps of the global flows of `X` and `Y` agree at `y`
(`TauCeti.globalFlow_apply_eq_of_eqOn`). This is `ContMDiffOn.flowOf_eq_of_eqOn` for global flows.

Hence whether `y` lies in the stable set of a point `p` depends only on the field along the forward
orbit of `y`, and whether it lies in an unstable set only on the field along the backward orbit.

## Main results

* `TauCeti.globalFlow_apply_eq_of_eqOn`: two complete fields agreeing on an open set have the same
  time-`t` map along an orbit which stays in it.
* `TauCeti.mem_stableSet_globalFlow_iff_of_eqOn`, `TauCeti.mem_unstableSet_globalFlow_iff_of_eqOn`:
  whether a point lies in a stable or unstable set depends only on the field along its orbit.
-/

public section

open Function Set Filter
open scoped Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {X Y : (x : M) → TangentSpace I x} (hX : CMDiff 1 (T% X)) (hY : CMDiff 1 (T% Y))
  (hcX : IsCompleteVectorField X) (hcY : IsCompleteVectorField Y) {O : Set M} {p y : M}

include hX hY hcX hcY

/-- **The global flow depends only on the field along the orbit.** Two complete `C¹` fields which
agree on an open set `O` have the same time-`t` map at `y` if the orbit of `y` for one of them stays
in `O` at the times between `0` and `t`. -/
theorem globalFlow_apply_eq_of_eqOn (hO : IsOpen O) (hXY : EqOn Y X O) {t : ℝ}
    (hy : ∀ s ∈ uIcc 0 t, globalFlow X hX hcX s y ∈ O) :
    globalFlow Y hY hcY t y = globalFlow X hX hcX t y := by
  have h := (hX.contMDiffOn (s := O)).flowOf_eq_of_eqOn hO hXY (hcX.mem_flowDomain t y)
    fun s hs ↦ by
      rw [flowOf_eq_globalFlow hX hcX]
      exact hy s hs
  rw [← flowOf_eq_globalFlow hX hcX, ← flowOf_eq_globalFlow hY hcY]
  exact h.2

/-- **The stable set depends only on the field along the orbits.** If two complete `C¹` fields agree
on an open set containing the forward orbit of `y` for one of them, then `y` lies in the stable set
of a point `p` for both of them or for neither. -/
theorem mem_stableSet_globalFlow_iff_of_eqOn (hO : IsOpen O) (hXY : EqOn Y X O)
    (hy : ∀ t, 0 ≤ t → globalFlow X hX hcX t y ∈ O) :
    y ∈ (globalFlow Y hY hcY).stableSet p ↔ y ∈ (globalFlow X hX hcX).stableSet p := by
  rw [Flow.mem_stableSet, Flow.mem_stableSet]
  exact tendsto_congr' ((eventually_ge_atTop 0).mono fun t ht ↦
    globalFlow_apply_eq_of_eqOn hX hY hcX hcY hO hXY fun s hs ↦ hy s (uIcc_of_le ht ▸ hs).1)

/-- **The unstable set depends only on the field along the orbits.** If two complete `C¹` fields
agree on an open set containing the backward orbit of `y` for one of them, then `y` lies in the
unstable set of a point `p` for both of them or for neither. -/
theorem mem_unstableSet_globalFlow_iff_of_eqOn (hO : IsOpen O) (hXY : EqOn Y X O)
    (hy : ∀ t, t ≤ 0 → globalFlow X hX hcX t y ∈ O) :
    y ∈ (globalFlow Y hY hcY).unstableSet p ↔ y ∈ (globalFlow X hX hcX).unstableSet p := by
  rw [Flow.mem_unstableSet, Flow.mem_unstableSet]
  exact tendsto_congr' ((eventually_le_atBot 0).mono fun t ht ↦
    globalFlow_apply_eq_of_eqOn hX hY hcX hcY hO hXY fun s hs ↦ hy s (uIcc_of_ge ht ▸ hs).2)

end TauCeti

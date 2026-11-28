/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

/-!
# Recharting a topological manifold between finite-dimensional model spaces of equal dimension

Any two finite-dimensional Hausdorff topological vector spaces `E` and `E'` of equal dimension over
a complete nontrivially normed field `𝕜` (in possibly different universes) are related by
`ContinuousLinearEquiv.ofFinrankEq`. Postcomposing charts with that continuous linear equivalence
(`Homeomorph.chartedSpaceComp`) transports a `ChartedSpace E M` structure to `ChartedSpace E' M`
(`ChartedSpace.ofFinrankEq`),
allowing topological-manifold theorems proved with `E` and `M` in a common universe to be
transferred to arbitrary model-space universes.

## Main definitions and results

* `ChartedSpace.ofFinrankEq`: rechart `M` from `E` to `E'` when `finrank 𝕜 E = finrank 𝕜 E'`.
* `ChartedSpace.uliftFin`: rechart `M` to `ULift.{w} (Fin n) → 𝕜` when `finrank 𝕜 E = n`.
* `TauCeti.finrank_ulift_fin_arrow`: `Module.finrank 𝕜 (ULift.{w} (Fin n) → 𝕜) = n`.
* `ChartedSpace.chartAt_ofFinrankEq` and `ChartedSpace.atlas_ofFinrankEq`: the preferred charts and
  atlas of `ChartedSpace.ofFinrankEq` (and their `ChartedSpace.uliftFin` specializations
  `ChartedSpace.uliftFin_def`, `ChartedSpace.chartAt_uliftFin`, `ChartedSpace.atlas_uliftFin`).
-/

public section

noncomputable section

open scoped Manifold

namespace TauCeti

universe w

/-- The `𝕜`-dimension of the universe-lifted coordinate space `ULift.{w} (Fin n) → 𝕜` is `n`. -/
theorem finrank_ulift_fin_arrow (𝕜 : Type*) [Ring 𝕜] [StrongRankCondition 𝕜] (n : ℕ) :
    Module.finrank 𝕜 (ULift.{w} (Fin n) → 𝕜) = n := by
  simp

end TauCeti

namespace ChartedSpace

universe w

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  {E' : Type*} [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E'] [IsTopologicalAddGroup E']
  [ContinuousSMul 𝕜 E'] [T2Space E'] [FiniteDimensional 𝕜 E']

/-- Transport a `ChartedSpace E M` structure to `ChartedSpace E' M` along
`ContinuousLinearEquiv.ofFinrankEq` when `E` and `E'` have the same finite dimension over `𝕜`. -/
@[instance_reducible]
def ofFinrankEq (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 E') : ChartedSpace E' M :=
  (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.chartedSpaceComp M

/-- Transfer a `ChartedSpace E M` structure to `ULift.{w} (Fin n) → 𝕜` when
`Module.finrank 𝕜 E = n`. -/
@[instance_reducible]
def uliftFin (M : Type*) [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) :
    ChartedSpace (ULift.{w} (Fin n) → 𝕜) M :=
  ofFinrankEq (𝕜 := 𝕜) (E := E) M (hn.trans (TauCeti.finrank_ulift_fin_arrow 𝕜 n).symm)

/-- `ChartedSpace.uliftFin` is `ChartedSpace.ofFinrankEq` with target `ULift.{w} (Fin n) → 𝕜`. -/
theorem uliftFin_def (M : Type*) [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) :
    uliftFin.{w} (𝕜 := 𝕜) (E := E) M hn =
      ofFinrankEq (𝕜 := 𝕜) (E := E) M
        (hn.trans (TauCeti.finrank_ulift_fin_arrow.{w} 𝕜 n).symm) := by
  rw [uliftFin]

/-- The preferred chart at `x` in `ChartedSpace.ofFinrankEq M h` is `chartAt E x` postcomposed with
`ContinuousLinearEquiv.ofFinrankEq h`. -/
theorem chartAt_ofFinrankEq {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (x : M) :
    (letI := ofFinrankEq M h; chartAt E' x) =
      chartAt E x ≫ₕ
        (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.toOpenPartialHomeomorph :=
  (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.chartAt_chartedSpaceComp x

/-- The atlas of `ChartedSpace.ofFinrankEq M h` consists of the charts of `M` postcomposed with
`ContinuousLinearEquiv.ofFinrankEq h`. -/
theorem atlas_ofFinrankEq (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    (letI := ofFinrankEq M h; atlas E' M) =
      (· ≫ₕ (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.toOpenPartialHomeomorph) ''
        atlas E M :=
  (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.atlas_chartedSpaceComp M

/-- The preferred chart at `x` in `ChartedSpace.uliftFin M hn` is `chartAt E x` postcomposed with
`ContinuousLinearEquiv.ofFinrankEq`. -/
theorem chartAt_uliftFin {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) (x : M) :
    (letI := uliftFin.{w} (𝕜 := 𝕜) (E := E) M hn
     chartAt (ULift.{w} (Fin n) → 𝕜) x) =
      chartAt E x ≫ₕ
        ((ContinuousLinearEquiv.ofFinrankEq
          (hn.trans (TauCeti.finrank_ulift_fin_arrow.{w} 𝕜 n).symm)).toHomeomorph
          ).toOpenPartialHomeomorph :=
  chartAt_ofFinrankEq (hn.trans (TauCeti.finrank_ulift_fin_arrow.{w} 𝕜 n).symm) x

/-- The atlas of `ChartedSpace.uliftFin M hn` consists of the charts of `M` postcomposed with
`ContinuousLinearEquiv.ofFinrankEq`. -/
theorem atlas_uliftFin {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) :
    (letI := uliftFin.{w} (𝕜 := 𝕜) (E := E) M hn; atlas (ULift.{w} (Fin n) → 𝕜) M) =
      (· ≫ₕ ((ContinuousLinearEquiv.ofFinrankEq
        (hn.trans (TauCeti.finrank_ulift_fin_arrow.{w} 𝕜 n).symm)).toHomeomorph
        ).toOpenPartialHomeomorph) '' atlas E M :=
  atlas_ofFinrankEq M (hn.trans (TauCeti.finrank_ulift_fin_arrow.{w} 𝕜 n).symm)

end ChartedSpace

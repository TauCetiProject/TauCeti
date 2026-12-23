/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
public import TauCeti.Geometry.Manifold.RegularValue.NormSq

/-!
# A closed half-space as a regular domain

Let `E` be a real inner product space of dimension `n + 1` with its flat metric, `e ≠ 0` a vector
of `E` and `a` a real number. The closed half-space `D = {x | ⟪e, x⟫ ≤ a}` is the regular sublevel
of the linear functional `x ↦ ⟪e, x⟫` at `a`, which is a regular value
(`TauCeti.isRegularValue_inner_const_left`). This file gives `D` its atlas
`TauCeti.innerSublevelChartedSpace`, for which it is a smooth manifold with boundary
(`TauCeti.isManifold_innerSublevel`) whose boundary is the hyperplane `{x | ⟪e, x⟫ = a}`
(`TauCeti.mem_boundary_innerSublevel_iff`), and the metric
`TauCeti.innerSublevelRiemannianBundle` pulled back along the inclusion `D → E`, which is smooth
(`TauCeti.isContMDiffRiemannianBundle_innerSublevel`).
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {e : E} (he : e ≠ 0) (a : ℝ) (hn : finrank ℝ E = n + 1)

/-- The half-space atlas of the closed half-space `{⟪e, x⟫ ≤ a}`, for `e ≠ 0`:
`TauCeti.scalarRegularSublevelChartedSpace` for `x ↦ ⟪e, x⟫` at its regular value `a`. -/
abbrev innerSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {x : E | ⟪e, x⟫ ≤ a} :=
  scalarRegularSublevelChartedSpace
    ((contMDiff_inner_const_left (k := ∞) e).of_le ENat.LEInfty.out)
    (isRegularValue_inner_const_left he a) hn

/-- The closed half-space `{⟪e, x⟫ ≤ a}` is a smooth manifold with boundary for
`TauCeti.innerSublevelChartedSpace`. -/
theorem isManifold_innerSublevel :
    letI := innerSublevelChartedSpace he a hn
    IsManifold (𝓡∂ (n + 1)) ∞ {x : E | ⟪e, x⟫ ≤ a} :=
  isManifold_scalarRegularSublevel (isRegularValue_inner_const_left he a) hn ENat.LEInfty.out
    (contMDiff_inner_const_left (k := ∞) e)

/-- The boundary of the closed half-space `{⟪e, x⟫ ≤ a}` is the hyperplane `{⟪e, x⟫ = a}`. -/
theorem mem_boundary_innerSublevel_iff (x : {x : E | ⟪e, x⟫ ≤ a}) :
    letI := innerSublevelChartedSpace he a hn
    x ∈ (𝓡∂ (n + 1)).boundary {x : E | ⟪e, x⟫ ≤ a} ↔ ⟪e, (x : E)⟫ = a := by
  rw [boundary_scalarRegularSublevel (isRegularValue_inner_const_left he a) hn ENat.LEInfty.out
    (contMDiff_inner_const_left (k := ∞) e), mem_ofPred_eq]

/-- The metric of the closed half-space `{⟪e, x⟫ ≤ a}` pulled back along the inclusion
(`TauCeti.scalarRegularSublevelMetric`), as a Riemannian bundle structure. -/
abbrev innerSublevelRiemannianBundle :
    letI := innerSublevelChartedSpace he a hn
    haveI := isManifold_innerSublevel he a hn
    RiemannianBundle (fun x : {x : E | ⟪e, x⟫ ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := innerSublevelChartedSpace he a hn
  haveI := isManifold_innerSublevel he a hn
  ⟨(scalarRegularSublevelMetric (contMDiff_inner_const_left (k := ∞) e)
    (isRegularValue_inner_const_left he a) hn).toRiemannianMetric⟩

/-- The pulled-back metric of the closed half-space `{⟪e, x⟫ ≤ a}` is smooth. -/
theorem isContMDiffRiemannianBundle_innerSublevel :
    letI := innerSublevelChartedSpace he a hn
    haveI := isManifold_innerSublevel he a hn
    letI := innerSublevelRiemannianBundle he a hn
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ⟪e, x⟫ ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  isContMDiffRiemannianBundle_scalarRegularSublevel (contMDiff_inner_const_left (k := ∞) e)
    (isRegularValue_inner_const_left he a) hn

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
public import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Iterate

/-!
# Sections of iterated point twists as meromorphic sections

Let `E` be a vector bundle on a Riemann surface `X` and let `p : X`. A section of the iterated
point twist `E((n + 1) p)` reads as a section of `E` through `TauCeti.iteratedPointTwistDiv`. In
the charts at `p` this reading divides coordinates by the `(n + 1)`-th power of the centred chart
coordinate (`TauCeti.pointTwistCoord_pow_smul_trivializationAt_iteratedPointTwistDiv`), so it
keeps the coordinate at `p` meromorphic, adding a pole of order at most `n + 1`.

## Main results

* `TauCeti.RiemannSurface.meromorphicAt_trivializationAt_iteratedPointTwistDiv`: reading a section
  of `E((n + 1) p)` whose coordinate at `p` is meromorphic as a section of `E` gives a section whose
  coordinate at `p` is meromorphic.

## References

* O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, §16.
-/

public section

open Bundle
open scoped Manifold

namespace TauCeti.RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [∀ z, AddCommGroup (E z)] [∀ z, Module ℂ (E z)]
  [∀ z, TopologicalSpace (E z)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- **Reading a twisted section as a meromorphic section.** If the coordinate of a section `τ` of
`E((n + 1) p)` in its chart at `p` is meromorphic at `p`, then so is the coordinate in the chart of
`E` at `p` of `τ` read as a section of `E`: off `p` it is the former divided by the `(n + 1)`-th
power of the centred chart coordinate. -/
theorem meromorphicAt_trivializationAt_iteratedPointTwistDiv {p : X} {n : ℕ}
    {τ : ∀ z, (iteratedPointTwistCore F E p n).Fiber z}
    (hτ : MeromorphicAt
      (fun z ↦ (trivializationAt F (iteratedPointTwistCore F E p n).Fiber p ⟨z, τ z⟩).2) p) :
    MeromorphicAt
      (fun z ↦ (trivializationAt F E p ⟨z, iteratedPointTwistDiv F E p n z (τ z)⟩).2) p := by
  have hcoord := OpenPartialHomeomorph.meromorphicAt_coordinate_zpow (chartAt ℂ p)
    (IsManifold.chart_mem_maximalAtlas p) (chartAt ℂ p p) (-((n + 1 : ℕ) : ℤ))
    (mem_chart_source ℂ p)
  refine (hcoord.smul hτ).congr ?_
  filter_upwards [nhdsWithin_le_nhds
    ((trivializationAt F (iteratedPointTwistCore F E p n).Fiber p).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F _ p)), self_mem_nhdsWithin] with z hz hzp
  have hc : pointTwistCoord p z ^ (n + 1) ≠ 0 := by
    rw [iteratedPointTwistCore_trivializationAt_baseSet] at hz
    exact pow_ne_zero _ (pointTwistCoord_ne_zero hz.2 hzp)
  have hpow : (chartAt ℂ p z - chartAt ℂ p p) ^ (-((n + 1 : ℕ) : ℤ)) =
      (pointTwistCoord p z ^ (n + 1))⁻¹ := by
    rw [zpow_neg, zpow_natCast, pointTwistCoord_apply]
  exact (congrArg (· • _) hpow).trans ((eq_inv_smul_iff₀ hc).2
    (pointTwistCoord_pow_smul_trivializationAt_iteratedPointTwistDiv hz hzp (τ z))).symm

end TauCeti.RiemannSurface

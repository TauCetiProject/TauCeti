/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
public import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.PoincareHopf
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorField.FixedPointIndex

/-!
# The fixed-point index of the identity of a compact manifold

Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real
space. The fixed-point index `ContinuousMap.globalFixedPointIndex` of the identity of `M` is its
Euler characteristic `TauCeti.eulerChar M`, for the finite CW type of `M` given by
`TauCeti.FiniteCWType.of_isManifold` (`TauCeti.globalFixedPointIndex_id_eq_eulerChar`).

Both sides are the index sum of a vector field with nondegenerate zeros. Every such field has the
fixed-point index of the identity as its index sum
(`TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`). For the gradient of a Morse function, for
a smooth Riemannian metric, the zeros are the critical points and the index of each is `(-1)` to its
Morse index (`TauCeti.IsMorse.zeroSign_mgradient`), so the index sum is the signed count
`∑ᵢ (-1)ⁱ cᵢ` of the critical points by index, which is the Euler characteristic
(`TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar`).

## Main results

* `TauCeti.globalFixedPointIndex_id_eq_eulerChar`: the fixed-point index of the identity of a
  compact manifold is its Euler characteristic.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §6 (the index of the
  identity).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the Poincaré–Hopf theorem).
-/

public section

open Bundle Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

/-! The fixed-point index `ContinuousMap.globalFixedPointIndex` is defined for any space; the
model space below is in `Type` only because of the proof. It moves the identity by homotopy to a
short-time map of a flow with finitely many nondegenerate fixed points
(`TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`), and computes the index of that map by the
chart-local formula `TauCeti.globalFixedPointIndex_eq_sum_fixedPointSign`, which reads local degrees
in charts for a model space in `Type`. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

include I in
/-- **The fixed-point index of the identity is the Euler characteristic.** On a compact Hausdorff
boundaryless smooth manifold `M` modelled on a finite-dimensional space, the fixed-point index
`ContinuousMap.globalFixedPointIndex` of the identity is the Euler characteristic `eulerChar M`,
for the finite CW type of `M` given by `FiniteCWType.of_isManifold`. Both are the index sum of the
gradient of a Morse function for a smooth Riemannian metric. -/
theorem globalFixedPointIndex_id_eq_eulerChar :
    haveI := FiniteCWType.of_isManifold M I
    (ContinuousMap.id M).globalFixedPointIndex = eulerChar M := by
  have := FiniteCWType.of_isManifold M I
  -- A smooth Riemannian metric and a Morse function `f` for it.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  obtain ⟨f, hf⟩ := exists_isMorse (I := I) (M := M)
  -- The gradient of `f` is a smooth field whose zeros, the critical points of `f`, are
  -- nondegenerate.
  have hgrad := Manifold.contMDiff_mgradient_infty hf.contMDiff
  have hzero : {x | Manifold.mgradient I f x = 0} = criticalPoints I f := by
    ext x
    rw [mem_ofPred_eq, mem_criticalPoints, Manifold.mgradient_eq_zero_iff]
  -- Its index sum is the signed count of the critical points, which is the Euler characteristic.
  rw [← finsum_zeroSign_eq_globalFixedPointIndex_id (hgrad.of_le (by simp))
      fun x hx ↦ hf.zeroDet_mgradient_ne_zero hx,
    ← hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar,
    sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum hf.finite_criticalPoints le_rfl, hzero,
    finsum_mem_eq_finite_toFinset_sum _ hf.finite_criticalPoints]
  refine Finset.sum_congr rfl fun x hx ↦ hf.zeroSign_mgradient ?_
  rwa [Finite.mem_toFinset, ← hzero, mem_ofPred_eq] at hx

end TauCeti

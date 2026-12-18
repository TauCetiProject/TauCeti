/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.VectorField.ZeroIndex
import TauCeti.Geometry.Manifold.FixedPointIndex.EulerCharacteristic
import TauCeti.Geometry.Manifold.VectorField.FixedPointIndex

/-!
# The Poincaré–Hopf theorem

Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real
space, and `v` a `C¹` vector field on `M` whose zeros are nondegenerate: at each zero `p` the
linearization `dv_p` has nonzero determinant `TauCeti.zeroDet I v p`. The zeros are then finitely
many, and the **Poincaré–Hopf theorem** says that the sum of their indices
`TauCeti.zeroSign I v p = sgn det dv_p` is the Euler characteristic `TauCeti.eulerChar M`, for the
finite CW type of `M` given by `TauCeti.FiniteCWType.of_isManifold`
(`TauCeti.finsum_zeroSign_eq_eulerChar`). By the Euler–Poincaré formula
`TauCeti.eulerChar_eq_finsum_finrank_singularHomology`, this is the alternating sum
`∑ᵢ (-1)ⁱ dim Hᵢ(M; k)` of the dimensions of the singular homology of `M` over any division ring
`k` in the universe of `M`. Neither an orientation nor connectedness of `M` is assumed.

The proof compares `v` with the identity through the fixed-point index
`ContinuousMap.globalFixedPointIndex` of the compact manifold, a Euclidean neighbourhood retract.
The index sum of `v` is the fixed-point index of the identity
(`TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`, in
`TauCeti.Geometry.Manifold.VectorField.FixedPointIndex`), whatever the field: the time-`t` maps of
the flow of `v` are homotopic to the identity, and for small `t < 0` their fixed points are the
zeros of `v`, with the indices of the zeros as Lefschetz signs. The fixed-point index of the
identity is the Euler characteristic
(`TauCeti.globalFixedPointIndex_id_eq_eulerChar`, in
`TauCeti.Geometry.Manifold.FixedPointIndex.EulerCharacteristic`), since both are the index sum of
the gradient of a Morse function for a smooth Riemannian metric: its zeros are the critical points,
with indices `(-1)` to their Morse indices (`TauCeti.IsMorse.zeroSign_mgradient`), and the signed
count of the critical points is the Euler characteristic
(`TauCeti.IsMorse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar`).

## Main results

* `TauCeti.finsum_zeroSign_eq_eulerChar`: **the Poincaré–Hopf theorem**.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the Poincaré–Hopf theorem).
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5–6 (the fixed-point
  index, its homotopy invariance, and the index of the identity).
* R. F. Brown, *The Lefschetz Fixed Point Theorem*, Scott, Foresman and Co., 1971, Chapter V
  (vector fields, the time-`t` maps of their flows and the fixed-point index).
-/

public section

open scoped ContDiff Manifold

universe u

namespace TauCeti

section Compact

/-! The model space below is in `Type` because the proof goes through
`TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`, which computes the fixed-point index of a
short-time map of the flow, a map with finitely many nondegenerate fixed points, by local degrees
read in charts for a model space in `Type`. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] {v : (x : M) → TangentSpace I x}

/-- **The Poincaré–Hopf theorem.** On a compact Hausdorff boundaryless smooth manifold `M` modelled
on a finite-dimensional space, orientable or not and connected or not, let `v` be a `C¹` vector
field whose zeros are all nondegenerate, `zeroDet I v p ≠ 0`. Then the sum over the zeros of `v` of
their indices `zeroSign I v p = sgn det dv_p` is the Euler characteristic `eulerChar M`, for the
finite CW type of `M` given by `FiniteCWType.of_isManifold`. -/
theorem finsum_zeroSign_eq_eulerChar (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hnd : ∀ p, v p = 0 → zeroDet I v p ≠ 0) :
    haveI := FiniteCWType.of_isManifold M I
    ∑ᶠ p ∈ {p | v p = 0}, zeroSign I v p = eulerChar M :=
  (finsum_zeroSign_eq_globalFixedPointIndex_id hv hnd).trans
    (globalFixedPointIndex_id_eq_eulerChar I)

end Compact

end TauCeti

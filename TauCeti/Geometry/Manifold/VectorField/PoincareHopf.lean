/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.Geometry.Manifold.VectorField.ZeroIndex
import TauCeti.Geometry.Manifold.FixedPointIndex.EulerCharacteristic
import TauCeti.Geometry.Manifold.VectorField.FixedPointIndex

/-!
# The Poincaré–Hopf theorem

Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real
space, and `v` a `C²` vector field on `M` whose zeros are nondegenerate: at each zero `p` the
linearization `dv_p` has nonzero determinant `TauCeti.zeroDet I v p`. The zeros are then finitely
many, and the **Poincaré–Hopf theorem** says that the sum of their indices
`TauCeti.zeroSign I v p = sgn det dv_p` is the Euler characteristic of `M`, the alternating sum
`∑ᵢ (-1)ⁱ dim Hᵢ(M; k)` of the dimensions of its singular homology with coefficients in any
division ring `k`
(`TauCeti.finsum_zeroSign_eq_sum_neg_one_pow_mul_finrank_singularHomology`). Neither an orientation
nor connectedness of `M` is assumed.

The proof compares `v` with the identity through the fixed-point index
`ContinuousMap.globalFixedPointIndex` of the compact manifold, a Euclidean neighbourhood retract.
The index sum of `v` is the fixed-point index of the identity
(`TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`, in
`TauCeti.Geometry.Manifold.VectorField.FixedPointIndex`), whatever the field: the time-`t` maps of
the flow of `v` are homotopic to the identity, and for small `t < 0` their fixed points are the
zeros of `v`, with the indices of the zeros as Lefschetz signs. The fixed-point index of the
identity is the Euler characteristic
(`TauCeti.globalFixedPointIndex_id_eq_sum_neg_one_pow_mul_finrank_singularHomology`, in
`TauCeti.Geometry.Manifold.FixedPointIndex.EulerCharacteristic`), since both are the index sum of
the gradient of a Morse function for a smooth Riemannian metric
(`TauCeti.IsMorse.finsum_sign_det_vectorFieldChartDerivative_mgradient`).

## Main results

* `TauCeti.finsum_zeroSign_eq_sum_neg_one_pow_mul_finrank_singularHomology`: **the Poincaré–Hopf
  theorem**.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the Poincaré–Hopf theorem).
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5–6 (the fixed-point
  index, its homotopy invariance, and the index of the identity).
* R. F. Brown, *The Lefschetz Fixed Point Theorem*, Scott, Foresman and Co., 1971, Chapter V
  (vector fields, the time-`t` maps of their flows and the fixed-point index).
-/

public section

open Module
open scoped ContDiff Manifold

universe u

namespace TauCeti

section Compact

/-! The local fixed-point indices of a self-map of a manifold, which make up its fixed-point index
`ContinuousMap.globalFixedPointIndex`, are local degrees read in charts, for a model space in
`Type`; so the model space below is in `Type`. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] {v : (x : M) → TangentSpace I x}

/-- **The Poincaré–Hopf theorem.** On a compact Hausdorff boundaryless smooth manifold `M` modelled
on a finite-dimensional space, orientable or not and connected or not, let `v` be a `C²` vector
field whose zeros are all nondegenerate, `zeroDet I v p ≠ 0`. Then the sum over the zeros of `v` of
their indices `zeroSign I v p = sgn det dv_p` is the Euler characteristic
`∑ᵢ (-1)ⁱ dim Hᵢ(M; k)` of `M`, for singular homology with coefficients in any division ring
`k`. -/
theorem finsum_zeroSign_eq_sum_neg_one_pow_mul_finrank_singularHomology
    (hv : CMDiff 2 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hnd : ∀ p, v p = 0 → zeroDet I v p ≠ 0) (k : Type u) [DivisionRing k] :
    ∑ᶠ p ∈ {p | v p = 0}, zeroSign I v p =
      ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj
          (ModuleCat.of k k)).obj (TopCat.of M)) :=
  (finsum_zeroSign_eq_globalFixedPointIndex_id hv hnd).trans
    (globalFixedPointIndex_id_eq_sum_neg_one_pow_mul_finrank_singularHomology I k)

end Compact

end TauCeti

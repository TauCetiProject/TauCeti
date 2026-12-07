/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.PoincareHopf
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorField.FixedPointIndex

/-!
# The fixed-point index of the identity of a compact manifold

Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real
space. The fixed-point index `ContinuousMap.globalFixedPointIndex` of the identity of `M` is its
Euler characteristic, the alternating sum `∑ᵢ (-1)ⁱ dim Hᵢ(M; k)` of the dimensions of its singular
homology with coefficients in any division ring `k`
(`TauCeti.globalFixedPointIndex_id_eq_sum_neg_one_pow_mul_finrank_singularHomology`).

Both sides are the index sum of a vector field with nondegenerate zeros. Every such field has the
fixed-point index of the identity as its index sum
(`TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`), and for the gradient of a Morse function,
for a smooth Riemannian metric, the index sum is the Euler characteristic
(`TauCeti.IsMorse.finsum_sign_det_vectorFieldChartDerivative_mgradient`).

## Main results

* `TauCeti.globalFixedPointIndex_id_eq_sum_neg_one_pow_mul_finrank_singularHomology`: the
  fixed-point index of the identity of a compact manifold is its Euler characteristic.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §6 (the index of the
  identity).
* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the Poincaré–Hopf theorem).
-/

public section

open Bundle Module
open scoped ContDiff Manifold

universe u

namespace TauCeti

/-! The local fixed-point indices of a self-map of a manifold, which make up its fixed-point index
`ContinuousMap.globalFixedPointIndex`, are local degrees read in charts, for a model space in
`Type`; so the model space below is in `Type`. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

include I in
/-- **The fixed-point index of the identity is the Euler characteristic.** On a compact Hausdorff
boundaryless smooth manifold modelled on a finite-dimensional space, the fixed-point index
`ContinuousMap.globalFixedPointIndex` of the identity is `∑ᵢ (-1)ⁱ dim Hᵢ(M; k)`, for singular
homology with coefficients in any division ring `k`. Both are the index sum of the gradient of a
Morse function for a smooth Riemannian metric. -/
theorem globalFixedPointIndex_id_eq_sum_neg_one_pow_mul_finrank_singularHomology (k : Type u)
    [DivisionRing k] :
    (ContinuousMap.id M).globalFixedPointIndex =
      ∑ i ∈ Finset.range (finrank ℝ E + 1), (-1 : ℤ) ^ i *
        finrank k (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) i).obj
          (ModuleCat.of k k)).obj (TopCat.of M)) := by
  -- A smooth Riemannian metric and a Morse function `f` for it.
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  obtain ⟨f, hf⟩ := exists_isMorse (I := I) (M := M)
  -- The gradient of `f` is a smooth field whose zeros are nondegenerate.
  have hgrad : CMDiff ∞ (fun x ↦ (⟨x, Manifold.mgradient I f x⟩ : TangentBundle I M)) :=
    fun x ↦ Manifold.contMDiffAt_mgradient (by simpa using hf.contMDiff x)
  rw [← finsum_zeroSign_eq_globalFixedPointIndex_id (hgrad.of_le (by simp))
      fun x hx ↦ hf.zeroDet_mgradient_ne_zero hx,
    ← hf.finsum_sign_det_vectorFieldChartDerivative_mgradient k, ← finsum_set_coe_eq_finsum_mem]
  refine finsum_congr fun x ↦ ?_
  rw [zeroSign_eq_sign (hf.zeroDet_mgradient_ne_zero x.property),
    zeroDet_eq_det_vectorFieldChartDerivative]

end TauCeti

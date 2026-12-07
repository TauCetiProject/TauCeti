/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FixedPointIndex
public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.Morse.PoincareHopf
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.Flow.ShortPeriod
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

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
The time-`t` map `φ_t` of the flow of `v` is homotopic to the identity, so it has the fixed-point
index of the identity. For small `t < 0` its fixed points are exactly the zeros of `v`, since
nonconstant periodic orbits of a `C¹` field on a compact manifold have periods bounded below. At a
zero `p`, `dφ_t(p) = 1 + t dv_p + o(t)`, so `det (1 - dφ_t(p))` has the sign of
`(-t) ^ dim M * det dv_p`, which for `t < 0` is the index of `p`: `p` is a nondegenerate fixed point
of `φ_t` with Lefschetz sign `zeroSign I v p`
(`TauCeti.eventually_fixedPointSign_flowOf_eq_zeroSign`). The fixed-point index of `φ_t` is the sum
of the Lefschetz signs of its fixed points, and so the index sum of `v` is the fixed-point index of
the identity (`TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`), whatever the field. For the
gradient of a Morse function, for a smooth Riemannian metric, the index sum is the Euler
characteristic (`TauCeti.IsMorse.finsum_sign_det_vectorFieldChartDerivative_mgradient`). This
identifies the fixed-point index of the identity with the Euler characteristic
(`TauCeti.globalFixedPointIndex_id_eq_sum_neg_one_pow_mul_finrank_singularHomology`), and so the
index sum of every field with nondegenerate zeros.

## Main results

* `TauCeti.eventually_fixedPointSign_flowOf_eq_zeroSign`: a nondegenerate zero of a `C²` field is,
  for small `t < 0`, a nondegenerate fixed point of the time-`t` map of the flow, whose Lefschetz
  sign is the index of the zero.
* `TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`: on a compact manifold, the sum of the
  indices of the zeros of a `C²` field with nondegenerate zeros is the fixed-point index of the
  identity.
* `TauCeti.globalFixedPointIndex_id_eq_sum_neg_one_pow_mul_finrank_singularHomology`: the
  fixed-point index of the identity of a compact manifold is its Euler characteristic.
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

open Bundle Filter Function Module Set
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {v : (x : M) → TangentSpace I x}

/-- **The Lefschetz sign of a zero for the short-time maps of the flow.** On a boundaryless manifold
modelled on a finite-dimensional space, let `p` be a zero of a `C²` vector field `v` with
`zeroDet I v p ≠ 0`. Then for every `t < 0` close to `0`, `p` is a nondegenerate fixed point of the
time-`t` map of the flow of `v`, and its Lefschetz sign `sgn det (1 - dφ_t(p))` is the index
`zeroSign I v p` of the zero. -/
theorem eventually_fixedPointSign_flowOf_eq_zeroSign [IsManifold I 2 M]
    (hv : CMDiff 2 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {p : M} (hp : v p = 0)
    (hdet : zeroDet I v p ≠ 0) :
    ∀ᶠ t in 𝓝[<] 0, IsNondegenerateFixedPt I (flowOf v t) p ∧
      fixedPointSign I (flowOf v t) p = zeroSign I v p := by
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le one_le_two
  -- `zeroDet I v p` is the determinant of the linearization of `v` in the chart at `p`.
  have hz : zeroDet I v p = (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm
      v (range I)) (extChartAt I p p)).det := by
    rw [zeroDet_def, snd_comp_mfderiv_eq_fderiv_mpullback, I.range_eq_univ,
      VectorField.mpullbackWithin_univ]
    -- `ContinuousLinearMap.det` is the determinant of the underlying linear map.
    rfl
  filter_upwards [nhdsLT_le_nhdsNE 0 (eventually_sign_fixedPointDet_flowOf hv hp (hz ▸ hdet)),
    self_mem_nhdsWithin] with t ht htneg
  -- For `t < 0`, `(-t) ^ dim M` is positive, so `det (1 - dφ_t(p))` has the sign of `zeroDet`.
  rw [sign_mul, sign_pow, sign_pos (neg_pos.2 htneg), one_pow, one_mul, ← hz] at ht
  have hne : fixedPointDet I (flowOf v t) p ≠ 0 := by
    rwa [← sign_ne_zero, ht, sign_ne_zero]
  refine ⟨(fixedPointDet_ne_zero_iff (flowOf_eq_self_of_eq_zero hv1 hp t)
    (mdifferentiableAt_flowOf_of_eq_zero hv1 hp t)).1 hne, ?_⟩
  rw [fixedPointSign_eq_sign hne, zeroSign_eq_sign hdet, ht]

end Local

section Compact

/-! The local fixed-point indices of a self-map of a manifold, which make up its fixed-point index
`ContinuousMap.globalFixedPointIndex`, are local degrees read in charts, for a model space in
`Type`; so the model space below is in `Type`. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] {v : (x : M) → TangentSpace I x}

/-- **The index sum of a vector field is the fixed-point index of the identity.** On a compact
Hausdorff boundaryless smooth manifold modelled on a finite-dimensional space, the sum of the
indices `zeroSign I v p` of the zeros of a `C²` vector field `v` whose zeros are all nondegenerate
is the fixed-point index `ContinuousMap.globalFixedPointIndex` of the identity of `M`. The time-`t`
maps of the flow of `v` are homotopic to the identity, and for small `t < 0` their fixed points are
the zeros of `v`, with the indices of the zeros as Lefschetz signs. -/
theorem finsum_zeroSign_eq_globalFixedPointIndex_id
    (hv : CMDiff 2 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hnd : ∀ p, v p = 0 → zeroDet I v p ≠ 0) :
    ∑ᶠ p ∈ {p | v p = 0}, zeroSign I v p = (ContinuousMap.id M).globalFixedPointIndex := by
  have : IsEuclideanNeighborhoodRetract M := .of_isManifold I
  have hv1 : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) := hv.of_le one_le_two
  have hc := isCompleteVectorField_of_compactSpace hv1
  have hfin : {p | v p = 0}.Finite :=
    finite_setOf_eq_zero_of_zeroDet_ne_zero (hv1.mdifferentiable one_ne_zero) hnd
  -- A time `t < 0` at which the fixed points of `φ_t` are the zeros of `v`, each nondegenerate
  -- with the index of the zero as its Lefschetz sign.
  obtain ⟨T₀, hT₀, hfix⟩ := exists_pos_forall_flowOf_eq_self_iff hv1
  obtain ⟨t, ⟨htT₀, ht0⟩, hzero⟩ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsLT (neg_lt_zero.2 hT₀))).and
    ((eventually_all_finite hfin).2 fun p hp ↦
      eventually_fixedPointSign_flowOf_eq_zeroSign hv hp (hnd p hp))).exists
  have hfix' (x : M) : x ∈ hfin.toFinset ↔ globalFlow v hv1 hc t x = x := by
    rw [Finite.mem_toFinset, ← flowOf_eq_globalFlow hv1 hc,
      hfix t ht0.ne (by rw [abs_of_neg ht0]; linarith), mem_ofPred_eq]
  -- The fixed-point index of `φ_t` is the sum of these signs, and that of the identity.
  have hindex := globalFixedPointIndex_eq_sum_fixedPointSign I
    (f := ⟨globalFlow v hv1 hc t, (globalFlow v hv1 hc).continuous_toFun t⟩) hfix'
    fun p hp ↦ by
      simpa only [ContinuousMap.coe_mk, ← flowOf_eq_globalFlow hv1 hc] using
        (hzero p (hfin.mem_toFinset.1 hp)).1
  rw [ContinuousMap.globalFixedPointIndex_eq_of_homotopic
    ((globalFlow v hv1 hc).homotopic_id t), ContinuousMap.coe_mk,
    ← flowOf_eq_globalFlow hv1 hc] at hindex
  rw [hindex, finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact Finset.sum_congr rfl fun p hp ↦ ((hzero p (hfin.mem_toFinset.1 hp)).2).symm

variable (I) in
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

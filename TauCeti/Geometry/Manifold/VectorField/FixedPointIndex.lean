/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
public import TauCeti.Geometry.Manifold.VectorField.Zero.Index
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Geometry.Manifold.EuclideanNeighborhoodRetract
import TauCeti.Geometry.Manifold.FixedPointIndex.Basic
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Manifold.Flow.ShortPeriod
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

/-!
# The index sum of a vector field is the fixed-point index of the identity

Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a finite-dimensional real
space, and `v` a `C¹` vector field on `M` whose zeros are nondegenerate: at each zero `p` the
linearization `dv_p` has nonzero determinant `TauCeti.zeroDet I v p`. The zeros are then finitely
many, and the sum of their indices `TauCeti.zeroSign I v p = sgn det dv_p` is the fixed-point index
`ContinuousMap.globalFixedPointIndex` of the identity of `M`
(`TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`), whatever the field.

The time-`t` map `φ_t` of the flow of `v` is homotopic to the identity, so it has the fixed-point
index of the identity. For small `t < 0` its fixed points are exactly the zeros of `v`, since
nonconstant periodic orbits of a `C¹` field on a compact manifold have periods bounded below. At a
zero `p`, `dφ_t(p) = 1 + t dv_p + o(t)`, so `det (1 - dφ_t(p))` has the sign of
`(-t) ^ dim M * det dv_p`, which for `t < 0` is the index of `p`: `p` is a nondegenerate fixed point
of `φ_t` with Lefschetz sign `zeroSign I v p`
(`TauCeti.eventually_fixedPointSign_flowOf_eq_zeroSign`). The fixed-point index of `φ_t` is the sum
of the Lefschetz signs of its fixed points.

## Main results

* `TauCeti.finsum_zeroSign_eq_globalFixedPointIndex_id`: on a compact manifold, the sum of the
  indices of the zeros of a `C¹` field with nondegenerate zeros is the fixed-point index of the
  identity.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5–6 (the fixed-point
  index and its homotopy invariance).
* R. F. Brown, *The Lefschetz Fixed Point Theorem*, Scott, Foresman and Co., 1971, Chapter V
  (vector fields, the time-`t` maps of their flows and the fixed-point index).
-/

public section

open Bundle Filter Function Set
open scoped ContDiff Manifold Topology

universe u

namespace TauCeti

section Compact

/-! For a self-map with finitely many fixed points, all nondegenerate, the fixed-point index
`ContinuousMap.globalFixedPointIndex` is the sum of their Lefschetz signs
(`TauCeti.globalFixedPointIndex_eq_sum_fixedPointSign`), local degrees read in charts for a model
space in `Type`. The proof below applies this formula to a short-time map of the flow, whose fixed
points are the zeros of the field, and transfers the resulting index to the identity by homotopy
invariance; so the model space below is in `Type`. -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] {v : (x : M) → TangentSpace I x}

/-- **The index sum of a vector field is the fixed-point index of the identity.** On a compact
Hausdorff boundaryless smooth manifold modelled on a finite-dimensional space, the sum of the
indices `zeroSign I v p` of the zeros of a `C¹` vector field `v` whose zeros are all nondegenerate
is the fixed-point index `ContinuousMap.globalFixedPointIndex` of the identity of `M`. The time-`t`
maps of the flow of `v` are homotopic to the identity, and for small `t < 0` their fixed points are
the zeros of `v`, with the indices of the zeros as Lefschetz signs. -/
theorem finsum_zeroSign_eq_globalFixedPointIndex_id
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hnd : ∀ p, v p = 0 → zeroDet I v p ≠ 0) :
    ∑ᶠ p ∈ {p | v p = 0}, zeroSign I v p = (ContinuousMap.id M).globalFixedPointIndex := by
  have : IsEuclideanNeighborhoodRetract M := .of_isManifold I
  have hc := isCompleteVectorField_of_compactSpace hv
  have hfin : {p | v p = 0}.Finite :=
    finite_setOf_eq_zero_of_zeroDet_ne_zero (hv.mdifferentiable one_ne_zero) hnd
  -- A time `t < 0` at which the fixed points of `φ_t` are the zeros of `v`, each nondegenerate
  -- with the index of the zero as its Lefschetz sign.
  obtain ⟨T₀, hT₀, hfix⟩ := exists_pos_forall_flowOf_eq_self_iff hv
  obtain ⟨t, ⟨htT₀, ht0⟩, hzero⟩ :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsLT (neg_lt_zero.2 hT₀))).and
    ((eventually_all_finite hfin).2 fun p hp ↦
      eventually_fixedPointSign_flowOf_eq_zeroSign hv hp (hnd p hp))).exists
  have hfix' (x : M) : x ∈ hfin.toFinset ↔ globalFlow v hv hc t x = x := by
    rw [Finite.mem_toFinset, ← flowOf_eq_globalFlow hv hc,
      hfix t ht0.ne (by rw [abs_of_neg ht0]; linarith), mem_ofPred_eq]
  -- The fixed-point index of `φ_t` is the sum of these signs, and that of the identity.
  have hindex := globalFixedPointIndex_eq_sum_fixedPointSign I
    (f := ⟨globalFlow v hv hc t, (globalFlow v hv hc).continuous_toFun t⟩) hfix'
    fun p hp ↦ by
      simpa only [ContinuousMap.coe_mk, ← flowOf_eq_globalFlow hv hc] using
        (hzero p (hfin.mem_toFinset.1 hp)).1
  rw [ContinuousMap.globalFixedPointIndex_eq_of_homotopic
    ((globalFlow v hv hc).homotopic_id t), ContinuousMap.coe_mk,
    ← flowOf_eq_globalFlow hv hc] at hindex
  rw [hindex, finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact Finset.sum_congr rfl fun p hp ↦ ((hzero p (hfin.mem_toFinset.1 hp)).2).symm

end Compact

end TauCeti

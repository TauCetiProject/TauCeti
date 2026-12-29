/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.VectorField.Zero.Index
import TauCeti.Geometry.Manifold.FixedPointIndex.EulerCharacteristic
import TauCeti.Geometry.Manifold.Morse.BettiNumber
import TauCeti.Geometry.Manifold.VectorField.FixedPointIndex
import TauCeti.Geometry.Manifold.VectorField.LinearEquiv

/-!
# The Poincaré–Hopf theorem

Let `M` be a compact Hausdorff boundaryless smooth manifold modelled on a real normed space in any
universe, finite-dimensional as soon as `M` is nonempty, and `v` a `C¹` vector field on `M` whose
zeros are nondegenerate: at each zero `p` the linearization `dv_p` has nonzero determinant
`TauCeti.zeroDet I v p`. The zeros are then finitely many, and the **Poincaré–Hopf theorem** says
that the sum of their indices `TauCeti.zeroSign I v p = sgn det dv_p` is the Euler characteristic
`TauCeti.eulerChar M`, for the finite CW type of `M` given by `TauCeti.FiniteCWType.of_isManifold`
(`TauCeti.finsum_zeroSign_eq_eulerChar`). Since the Euler characteristic of a compact manifold of
dimension `m` is `∑ⱼ₌₀ᵐ (-1)ʲ bⱼ(M; k)` for the Betti numbers `TauCeti.bettiNumber k M j` over any
division ring `k` in the universe of `M` (`TauCeti.eulerChar_eq_sum_range_bettiNumber`), the index
sum is this alternating sum of Betti numbers (`TauCeti.finsum_zeroSign_eq_sum_range_bettiNumber`).
For `k = ULift ℚ` these are the rational Betti numbers, which are also the dimensions over `ℚ` of
the singular homology of the pair `(M, ∅)` with coefficients `ULift ℚ`
(`TauCeti.finrank_singularHomology_incl_uLift_eq_bettiNumber_uLift`). Neither an orientation nor
connectedness of `M` is assumed.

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

These two steps compute local degrees in charts and need a model space in `Type`. A model space in
another universe is first replaced by a Euclidean space of the same dimension through a linear
change of model coordinates, which keeps the smooth structure of `M`, the regularity of `v`, its
zeros and their indices (`ContMDiff.transContinuousLinearEquiv_vectorField`,
`TauCeti.zeroSign_transContinuousLinearEquiv`).

## Main results

* `TauCeti.finsum_zeroSign_eq_eulerChar`: **the Poincaré–Hopf theorem**.
* `TauCeti.finsum_zeroSign_eq_sum_range_bettiNumber`: the Poincaré–Hopf theorem with the
  alternating sum of the Betti numbers over any division ring in the universe of `M`.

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] {v : (x : M) → TangentSpace I x}

/-- **The Poincaré–Hopf theorem.** On a compact Hausdorff boundaryless smooth manifold `M` modelled
on a real normed space (necessarily finite-dimensional unless `M` is empty), orientable or not and
connected or not, let `v` be a `C¹` vector field whose zeros are all nondegenerate,
`zeroDet I v p ≠ 0`. Then the sum over the zeros of `v` of their indices
`zeroSign I v p = sgn det dv_p` is the Euler characteristic `eulerChar M`, for the finite CW type
of `M` given by `FiniteCWType.of_isManifold`. -/
theorem finsum_zeroSign_eq_eulerChar (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hnd : ∀ p, v p = 0 → zeroDet I v p ≠ 0) :
    haveI := FiniteCWType.of_isManifold M I
    ∑ᶠ p ∈ {p | v p = 0}, zeroSign I v p = eulerChar M := by
  -- On the empty manifold both sides vanish; otherwise the model space is finite-dimensional.
  rcases isEmpty_or_nonempty M with hM | hM
  · have : DiscreteTopology M := ⟨Subsingleton.elim _ _⟩
    simp [eulerChar_of_discreteTopology, finsum_of_isEmpty]
  have := FiniteDimensional.of_locallyCompact_manifold M I
  -- The fixed-point index argument needs a model space in `Type`. Change the model coordinates
  -- linearly to a Euclidean space of the same dimension, and `v` accordingly; this keeps the
  -- smooth structure, the zeros and their indices.
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let v' : (x : M) → TangentSpace (I.transContinuousLinearEquiv e) x := fun x ↦ e (v x)
  have hzero : {p | v' p = 0} = {p | v p = 0} := Set.ext fun p ↦ e.map_eq_zero_iff
  have hnd' (p : M) (hp : v' p = 0) : zeroDet (I.transContinuousLinearEquiv e) v' p ≠ 0 :=
    (zeroDet_transContinuousLinearEquiv e v p).trans_ne (hnd p (e.map_eq_zero_iff.1 hp))
  have h := (finsum_zeroSign_eq_globalFixedPointIndex_id
    (hv.transContinuousLinearEquiv_vectorField e) hnd').trans
    (globalFixedPointIndex_id_eq_eulerChar (I.transContinuousLinearEquiv e))
  rw [hzero] at h
  exact (finsum_mem_congr rfl fun p _ ↦ (zeroSign_transContinuousLinearEquiv e v p).symm).trans h

/-- **The Poincaré–Hopf theorem with Betti numbers.** On a compact Hausdorff boundaryless smooth
manifold `M` of dimension `m`, orientable or not and connected or not, the sum of the indices
`zeroSign I v p = sgn det dv_p` of the zeros of a `C¹` vector field `v` whose zeros are all
nondegenerate is `∑ⱼ₌₀ᵐ (-1)ʲ bⱼ(M; k)`, the alternating sum of the Betti numbers of `M` over any
division ring `k` in the universe of `M`; for `k = ULift ℚ` these are the rational Betti numbers. -/
theorem finsum_zeroSign_eq_sum_range_bettiNumber (k : Type u) [DivisionRing k]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hnd : ∀ p, v p = 0 → zeroDet I v p ≠ 0) :
    ∑ᶠ p ∈ {p | v p = 0}, zeroSign I v p =
      ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), (-1 : ℤ) ^ j * bettiNumber k M j :=
  (finsum_zeroSign_eq_eulerChar hv hnd).trans (eulerChar_eq_sum_range_bettiNumber M I k)

end Compact

/-! ### The theorem with the rational Betti numbers of the pair `(M, ∅)`

For a smooth vector field with nondegenerate zeros on a compact Hausdorff boundaryless manifold, the
index sum is the alternating sum, over the degrees `0` to `dim M`, of the dimensions over `ℚ` of the
singular homology of the pair `(M, ∅)` with coefficients `ULift ℚ`. -/

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M] (v : (x : M) → TangentSpace I x)
    (hv : ContMDiff I I.tangent ∞ (fun x ↦ (v x : TangentBundle I M)))
    (hnd : ∀ p, v p = 0 → zeroDet I v p ≠ 0) :
    ((∑ᶠ p ∈ {p | v p = 0}, zeroSign I v p : ℤ) : ℚ) =
      ∑ i ∈ Finset.range (Module.finrank ℝ E + 1), (-1 : ℚ) ^ i *
        (Module.finrank ℚ (((TopPair.incl.obj (TopCat.of M)).singularHomology
          (ModuleCat.of ℚ (ULift.{u} ℚ)) i : ModuleCat ℚ)) : ℚ) := by
  rw [finsum_zeroSign_eq_sum_range_bettiNumber (ULift.{u} ℚ) (hv.of_le (by norm_num)) hnd]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finrank_singularHomology_incl_uLift_eq_bettiNumber_uLift]

end TauCeti

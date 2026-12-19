/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.FixedVector
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Holonomy
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

/-!
# Fixed normal parallel fields from holonomy

This file proves the fixed-normal parallel-field step for a closed geodesic: a closed
geodesic whose holonomy isometry fixes its velocity and has determinant `(-1) ^ dim` admits a
nonzero parallel normal field with matching endpoint values.

## Main results

* `TauCeti.Manifold.exists_parallel_normal_field_of_holonomy`:
  given a closed geodesic `γ` (`γ 1 = γ 0`) with nonzero velocity, whose holonomy `hγ.holonomy hγ1`
  fixes the velocity and has determinant `(-1) ^ dim`, there is a smooth parallel normal field `V`
  along `γ` that is nowhere zero and satisfies `hγ1 ▸ V 1 = V 0`.
* `TauCeti.Manifold.exists_parallel_normal_field_of_even_of_tangentOrientationCharacter_eq_one` and
  `TauCeti.Manifold.exists_parallel_normal_field_of_odd_of_tangentOrientationCharacter_eq_neg_one`:
  the concrete closed-geodesic fixed-normal fields in the even-dimensional orientable and
  odd-dimensional orientation-reversing cases, with endpoint velocity matching.

## References

* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, Theorem 7.9 (the fixed-normal-vector
  step in Synge's theorem).
-/

public section

open Bundle CovariantDerivative Filter Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology


noncomputable section

namespace TauCeti.Manifold


/-! ### The parallel field step -/

section ParallelFieldStep

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M}

/-- **A fixed normal parallel field from holonomy.** Let `γ : ℝ → M` be an all-time geodesic with
`γ 1 = γ 0` and nonzero velocity. Let `hγ.holonomy hγ1` fix the velocity `γ'(0)` and have
determinant `(-1) ^ dim`. Then there is a smooth parallel normal field `V` along `γ` with `V t ≠ 0`
for every `t` and `hγ1 ▸ V 1 = V 0`. -/
theorem exists_parallel_normal_field_of_holonomy
    (hγ : IsGeodesicCurve I γ) (hγ1 : γ 1 = γ 0)
    (hvel : hγ.holonomy hγ1 (curveVelocity I γ 0) = curveVelocity I γ 0)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hdet : (hγ.holonomy hγ1).toLinearMap.det =
      (-1) ^ Module.finrank ℝ (TangentSpace I (γ 0))) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hγ1 ▸ V 1) = V 0 := by
  obtain ⟨v, hv0, hvorth, hHv⟩ :=
    LinearIsometryEquiv.exists_ne_zero_inner_eq_zero_apply_eq_self hvelne hvel hdet
  obtain ⟨V, hV0, hVpar⟩ := hγ.exists_parallel 0 v
  have hHV : hγ.holonomy hγ1 v = hγ1 ▸ V 1 := by
    rw [← hV0]
    exact hγ.holonomy_apply_eq_parallel hγ1
      ⟨fun t _ ↦ ((hVpar t).1.mdifferentiableAt (by simp)).mdifferentiableWithinAt,
       fun t ht => by
         rw [alongCurveWithin_eq_alongCurve (leviCivitaConnection I M) γ V
           (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)
           (hγ.contMDiff_infty.mdifferentiable (by simp) t)
           (TauCeti.Manifold.differentiableAt_sectionCoord γ V
             ((hVpar t).1.mdifferentiableAt (by simp))
             (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)))]
         exact (hVpar t).2⟩
  -- `V` is the parallel extension of `v`; its norm and its inner product with the velocity are
  -- constant, and `H v = v` gives the endpoint condition.
  -- The squared norm of `V` is constant and positive, so `V` never vanishes.
  have hself : ∀ t, inner ℝ (V t) (V t) = inner ℝ v v := by
    intro t
    simpa [hV0] using
      inner_eq_of_parallel_of_contMDiffAt (P := V) (Q := V) hVpar hVpar t 0
  have hVne : ∀ t, V t ≠ 0 := by
    intro t ht
    have hpos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv0
    have h := hself t
    rw [ht, inner_zero_left] at h
    linarith
  -- The inner product of `V` with the velocity is constant and vanishes at `t = 0`.
  have hnormal : ∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0 := by
    intro t
    rw [inner_eq_of_parallel_of_contMDiffAt (P := V) (Q := curveVelocity I γ) hVpar
      hγ.contMDiffAt_curveVelocity_and_alongCurve_eq_zero t 0, hV0, hvorth]
  exact ⟨V, hVne, fun t ↦ (hVpar t).1, fun t ↦ (hVpar t).2, hnormal,
    by rw [hHV.symm, hHv, hV0]⟩

end ParallelFieldStep



variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M}

/-! ### Compatibility with the closed second-variation theorem -/

/-- **Fixed normal parallel field from the holonomy determinant.** If the holonomy fixes the initial
velocity and has determinant `(-1) ^ dim`, then there is a smooth parallel normal field with
matching endpoint values. -/
private theorem exists_parallel_normal_field_of_det
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hdet : (hγ.holonomy hper).toLinearMap.det = (-1) ^ Module.finrank ℝ E) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 := by
  refine exists_parallel_normal_field_of_holonomy hγ hper
    (hγ.holonomy_curveVelocity_of_endpoint hper
      (curveVelocity_cast_eq_of_curveVelocityLift_eq hper hvel)) hvelne ?_
  rw [hdet, TauCeti.finrank_tangentSpace]

/-- The holonomy determinant of an even-dimensional loop with trivial orientation character is
`(-1) ^ dim = 1`. -/
private theorem det_holonomy_eq_pow_of_even (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (heven : Even (Module.finrank ℝ E))
    (hchar : TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = 1) :
    (hγ.holonomy hper).toLinearMap.det = (-1) ^ Module.finrank ℝ E := by
  have hE : Module.finrank ℝ (TangentSpace I (γ 0)) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (γ 0)
  have heven' : Even (Module.finrank ℝ (TangentSpace I (γ 0))) := by rwa [hE]
  rw [(hγ.det_holonomy_eq_one_iff_tangentOrientationCharacter_eq_one hper).mpr hchar,
    ← hE, heven'.neg_one_pow]

/-- The holonomy determinant of an odd-dimensional loop with orientation character `-1` is
`(-1) ^ dim = -1`. -/
private theorem det_holonomy_eq_pow_of_odd (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hchar : TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = -1) :
    (hγ.holonomy hper).toLinearMap.det = (-1) ^ Module.finrank ℝ E := by
  have hE : Module.finrank ℝ (TangentSpace I (γ 0)) = Module.finrank ℝ E :=
    TauCeti.finrank_tangentSpace (γ 0)
  have hodd' : Odd (Module.finrank ℝ (TangentSpace I (γ 0))) := by rwa [hE]
  rw [(hγ.det_holonomy_eq_neg_one_iff_tangentOrientationCharacter_eq_neg_one hper).mpr hchar,
    ← hE, hodd'.neg_one_pow]

/-- **Fixed normal parallel field: even-dimensional orientation-preserving case.** If `γ` is
closed, the velocity lifts at the endpoints agree and the initial velocity is nonzero, the
dimension is even, and the tangent orientation character of the loop is `1`, then there is a smooth
parallel normal field with matching endpoint values. -/
theorem exists_parallel_normal_field_of_even_of_tangentOrientationCharacter_eq_one
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (heven : Even (Module.finrank ℝ E))
    (hchar : TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = 1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_det hγ hper hvel hvelne
    (det_holonomy_eq_pow_of_even hγ hper heven hchar)

/-- **Fixed normal parallel field: odd-dimensional orientation-reversing case.** If `γ` is closed,
the velocity lifts at the endpoints agree and the initial velocity is nonzero, the dimension is
odd, and the tangent orientation character of the loop is `-1`, then there is a smooth parallel
normal field with matching endpoint values. -/
theorem exists_parallel_normal_field_of_odd_of_tangentOrientationCharacter_eq_neg_one
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hchar : TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = -1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_det hγ hper hvel hvelne
    (det_holonomy_eq_pow_of_odd hγ hper hodd hchar)

end TauCeti.Manifold

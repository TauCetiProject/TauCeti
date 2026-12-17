/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.FixedVector
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Holonomy
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

/-!
# Fixed normal parallel fields from holonomy

This file proves the fixed-normal parallel-field step for a closed geodesic: a closed
geodesic whose holonomy isometry fixes its velocity and has determinant `(-1) ^ dim` admits a
nonzero parallel normal field with matching endpoint values.

## Main results

* `TauCeti.Manifold.exists_parallel_normal_field_of_holonomy`:
  given a geodesic loop `γ` (`γ 1 = γ 0`) with nonzero velocity, and a holonomy isometry `H` of
  `TangentSpace I (γ 0)` which fixes the velocity, has determinant `(-1) ^ dim`, and is parallel
  transport from `0` to `1`, there is a smooth, parallel, nowhere-vanishing normal field `V` along
  `γ` with `hγ1 ▸ V 1 = V 0`.
* `TauCeti.Manifold.exists_parallel_normal_field_of_holonomy_even` and
  `TauCeti.Manifold.exists_parallel_normal_field_of_holonomy_odd`: the even-dimensional
  orientation-preserving case (`det H > 0`) and the odd-dimensional orientation-reversing case
  (`det H < 0`), stated using only the sign of the determinant.
* `TauCeti.Manifold.curveVelocityLift_eq_of_periodic` and
  `TauCeti.Manifold.curveVelocity_cast_eq_of_curveVelocityLift_eq` (in `MFDeriv/Curve/Lift.lean`):
  periodic velocity gives equality of the velocity lifts at `0` and `1`, and endpoint matching of
  the lifts gives endpoint matching of the velocities.
* `TauCeti.Manifold.IsGeodesicCurve.exists_parallel_holonomy_apply_eq`: the parallel-transport
  universal property of the holonomy isometry.
* `TauCeti.Manifold.exists_parallel_normal_field_of_orientable_of_even` and
  `TauCeti.Manifold.exists_parallel_normal_field_of_odd_of_orientationCharacter_eq_neg_one`:
  the concrete closed-geodesic fixed-normal fields in the even-dimensional orientable and
  odd-dimensional orientation-reversing cases, with endpoint velocity matching; periodic velocity
  input is converted by `curveVelocityLift_eq_of_periodic`.

The determinant-sign arguments use `Unitary.det_eq_one_or_eq_neg_one` and
`Unitary.det_coe_symm_linearIsometryEquiv` from
`TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal`.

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

private theorem linearIsometryEquiv_det_eq_one_or_neg_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (H : F ≃ₗᵢ[ℝ] F) :
    H.toLinearMap.det = 1 ∨ H.toLinearMap.det = -1 := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have h := Unitary.det_eq_one_or_eq_neg_one (Unitary.linearIsometryEquiv.symm H)
  rw [Unitary.det_coe_symm_linearIsometryEquiv] at h
  rw [LinearEquiv.coe_det] at h
  exact h

omit [I.Boundaryless] [T2Space M] in
/-- **A fixed normal parallel field from holonomy.** Let `γ : ℝ → M` be an all-time geodesic with
`γ 1 = γ 0` and nonzero velocity. Let `H` be a linear isometry of `TangentSpace I (γ 0)` which
fixes the velocity `γ'(0)`, has determinant `(-1) ^ dim`, and is the parallel transport from `0`
to `1` (in the sense that every initial vector extends to a smooth parallel field `P` with
`H w = hγ1 ▸ P 1`). Then there is a smooth parallel normal field `V` along `γ` with `V t ≠ 0` for
every `t` and `hγ1 ▸ V 1 = V 0`.

The field `V` is the parallel extension of the fixed normal vector `v` at `t = 0`; it is parallel,
so its norm and its inner product with the velocity are constant, and the endpoint condition
follows from `H v = v`. -/
theorem exists_parallel_normal_field_of_holonomy
    (hγ : IsGeodesicCurve I γ) (hγ1 : γ 1 = γ 0)
    (H : TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I (γ 0))
    (hHvel : H (curveVelocity I γ 0) = curveVelocity I γ 0)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hHdet : H.toLinearMap.det = (-1) ^ Module.finrank ℝ (TangentSpace I (γ 0)))
    (hHpar : ∀ w : TangentSpace I (γ 0), ∃ P : ∀ t, TangentSpace I (γ t),
      P 0 = w ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t ∧
        alongCurve (leviCivitaConnection I M) γ P t = 0) ∧
      H w = hγ1 ▸ P 1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hγ1 ▸ V 1) = V 0 := by
  obtain ⟨v, hv0, hvorth, hHv⟩ :=
    LinearIsometryEquiv.exists_ne_zero_inner_eq_zero_apply_eq_self hvelne hHvel hHdet
  obtain ⟨V, hV0, hVpar, hHV⟩ := hHpar v
  -- The squared norm of `V` is constant and positive, so `V` never vanishes.
  have hself : ∀ t, inner ℝ (V t) (V t) = inner ℝ v v := by
    intro t
    simpa [hV0] using
      hγ.inner_eq_of_parallel (P := V) (Q := V)
        (fun u ↦ (hVpar u).1) (fun u ↦ (hVpar u).1)
        (fun u ↦ (hVpar u).2) (fun u ↦ (hVpar u).2) t
  have hVne : ∀ t, V t ≠ 0 := by
    intro t ht
    have hpos : 0 < inner ℝ v v := real_inner_self_pos.mpr hv0
    have h := hself t
    rw [ht, inner_zero_left] at h
    linarith
  -- The inner product of `V` with the velocity is constant and vanishes at `t = 0`.
  have hnormal : ∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0 := by
    intro t
    rw [hγ.inner_eq_of_parallel (P := V) (Q := curveVelocity I γ)
      (fun u ↦ (hVpar u).1) (fun u ↦ (hγ.curveVelocity_smooth_parallel u).1)
      (fun u ↦ (hVpar u).2) (fun u ↦ (hγ.curveVelocity_smooth_parallel u).2) t, hV0, hvorth]
  have hV1 : V 0 ≠ 0 := by rw [hV0]; exact hv0
  exact ⟨V, hV1, hVne, fun t ↦ (hVpar t).1, fun t ↦ (hVpar t).2, hnormal,
    by rw [hHV.symm, hHv, hV0]⟩

omit [I.Boundaryless] [T2Space M] in
/-- **Fixed normal parallel field: even-dimensional orientation-preserving case.** If the
dimension is even and the holonomy isometry `H` has positive determinant, then the hypotheses of
`exists_parallel_normal_field_of_holonomy` hold. -/
theorem exists_parallel_normal_field_of_holonomy_even
    (hγ : IsGeodesicCurve I γ) (hγ1 : γ 1 = γ 0)
    (H : TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I (γ 0))
    (hHvel : H (curveVelocity I γ 0) = curveVelocity I γ 0)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (heven : Even (Module.finrank ℝ E))
    (hHdet : 0 < H.toLinearMap.det)
    (hHpar : ∀ w : TangentSpace I (γ 0), ∃ P : ∀ t, TangentSpace I (γ t),
      P 0 = w ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t ∧
        alongCurve (leviCivitaConnection I M) γ P t = 0) ∧
      H w = hγ1 ▸ P 1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hγ1 ▸ V 1) = V 0 := by
  have heven' : Even (Module.finrank ℝ (TangentSpace I (γ 0))) := by
    rwa [TauCeti.finrank_tangentSpace]
  refine exists_parallel_normal_field_of_holonomy hγ hγ1 H hHvel hvelne ?_ hHpar
  have hdet : H.toLinearMap.det = 1 := by
    rcases linearIsometryEquiv_det_eq_one_or_neg_one H with h | h
    · exact h
    · linarith
  rw [hdet, heven'.neg_one_pow]

omit [I.Boundaryless] [T2Space M] in
/-- **Fixed normal parallel field: odd-dimensional orientation-reversing case.** If the dimension
is odd and the holonomy isometry `H` has negative determinant, then the hypotheses of
`exists_parallel_normal_field_of_holonomy` hold. -/
theorem exists_parallel_normal_field_of_holonomy_odd
    (hγ : IsGeodesicCurve I γ) (hγ1 : γ 1 = γ 0)
    (H : TangentSpace I (γ 0) ≃ₗᵢ[ℝ] TangentSpace I (γ 0))
    (hHvel : H (curveVelocity I γ 0) = curveVelocity I γ 0)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hHdet : H.toLinearMap.det < 0)
    (hHpar : ∀ w : TangentSpace I (γ 0), ∃ P : ∀ t, TangentSpace I (γ t),
      P 0 = w ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t ∧
        alongCurve (leviCivitaConnection I M) γ P t = 0) ∧
      H w = hγ1 ▸ P 1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hγ1 ▸ V 1) = V 0 := by
  have hodd' : Odd (Module.finrank ℝ (TangentSpace I (γ 0))) := by
    rwa [TauCeti.finrank_tangentSpace]
  refine exists_parallel_normal_field_of_holonomy hγ hγ1 H hHvel hvelne ?_ hHpar
  have hdet : H.toLinearMap.det = -1 := by
    rcases linearIsometryEquiv_det_eq_one_or_neg_one H with h | h
    · linarith
    · exact h
  rw [hdet, hodd'.neg_one_pow]

end ParallelFieldStep



variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M}

/-! ### Compatibility with the closed second-variation theorem -/

/-- The parallel-transport universal property of `hγ.holonomy hper`, packaged in the exact form
consumed by `exists_parallel_normal_field_of_holonomy`: every initial tangent vector extends to a
smooth parallel field `P` with `hγ.holonomy hper w = hper ▸ P 1`. -/
theorem IsGeodesicCurve.exists_parallel_holonomy_apply_eq (hγ : IsGeodesicCurve I γ)
    (hper : γ 1 = γ 0) :
    ∀ w : TangentSpace I (γ 0), ∃ P : ∀ t, TangentSpace I (γ t),
      P 0 = w ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t ∧
        alongCurve (leviCivitaConnection I M) γ P t = 0) ∧
      hγ.holonomy hper w = hper ▸ P 1 := by
  intro w
  obtain ⟨P, hP0, hP⟩ := hγ.exists_parallel 0 w
  refine ⟨P, hP0, hP, ?_⟩
  rw [← hP0]
  exact hγ.holonomy_apply_eq_parallel hper hP

/-- **Fixed normal parallel field: even-dimensional orientable case.** If `M` is orientable, `γ`
is closed, the velocity lifts at the endpoints agree and the initial velocity is nonzero, and the
dimension is even, then there is a smooth parallel normal field with matching endpoint values. -/
theorem exists_parallel_normal_field_of_orientable_of_even
    [TauCeti.Orientable I M]
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (heven : Even (Module.finrank ℝ E)) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_even hγ hper (hγ.holonomy hper)
    (hγ.holonomy_curveVelocity_of_endpoint hper
      (curveVelocity_cast_eq_of_curveVelocityLift_eq hper hvel))
    hvelne heven (hγ.holonomy_det_pos hper) (hγ.exists_parallel_holonomy_apply_eq hper)

/-- **Fixed normal parallel field: odd-dimensional orientation-reversing case.** If `γ` is closed,
the velocity lifts at the endpoints agree and the initial velocity is nonzero, the dimension is
odd, and the tangent orientation character of the loop is `-1`, then there is a smooth parallel
normal field with matching endpoint values. -/
theorem exists_parallel_normal_field_of_odd_of_orientationCharacter_eq_neg_one
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hchar : TauCeti.Manifold.OrientationCover.tangentOrientationCharacter I (γ 0)
        (FundamentalGroup.fromPath (.mk (hγ.loopPath hper))) = -1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_odd hγ hper (hγ.holonomy hper)
    (hγ.holonomy_curveVelocity_of_endpoint hper
      (curveVelocity_cast_eq_of_curveVelocityLift_eq hper hvel))
    hvelne hodd
    ((hγ.holonomy_det_neg_iff_orientationCharacter_eq_neg_one hper).mpr hchar)
    (hγ.exists_parallel_holonomy_apply_eq hper)

end TauCeti.Manifold

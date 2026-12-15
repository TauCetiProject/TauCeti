/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.FixedVector
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Holonomy
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Determinant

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
* `TauCeti.Manifold.curveVelocityLift_eq_of_periodic`:
  periodic velocity gives equality of the velocity lifts at `0` and `1`, the matching-velocity
  hypothesis of the closed second-variation theorem.
* `TauCeti.Manifold.tangentSpace_cast_eq_of_heq`,
  `TauCeti.Manifold.tangentSpace_cast_eq_of_val_eq`,
  `TauCeti.Manifold.tangentSpace_cast_smul` and
  `TauCeti.Manifold.totalSpace_mk'_eq_of_eq`: transport lemmas for tangent vectors and
  tangent-bundle points along equalities of base points.
* `TauCeti.Manifold.holonomy_exists_parallel_field`: the parallel-transport universal property of
  the holonomy isometry.
* `TauCeti.Manifold.exists_parallel_normal_field_even_of_orientable` and
  `TauCeti.Manifold.exists_parallel_normal_field_odd_of_orientationReversing`: the concrete
  closed-geodesic fixed-normal fields in the even-dimensional orientable and odd-dimensional
  orientation-reversing cases, together with the velocity-compatibility lemmas.

The determinant helpers used in the even- and odd-dimensional statements live in
`TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Determinant`
(`LinearIsometryEquiv.abs_det_eq_one`, `det_eq_one_of_pos_det`,
`det_eq_neg_one_of_neg_det`).

The closed-exponential-variation helper `exponentialVariation_apply_eq_of_endpoint` is provided by
`TauCeti/Geometry/Manifold/Riemannian/SecondVariation/ClosedGeodesic.lean`; it is not duplicated
here to keep the modules composable.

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A field along `γ` whose tangent-bundle lift is smooth is differentiable in the canonical
trivialization at every parameter. -/
private theorem differentiableAt_sectionCoord_of_contMDiffAt {W : ∀ t, TangentSpace I (γ t)}
    (hW : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (W t)) t) (t : ℝ) :
    DifferentiableAt ℝ (TauCeti.Manifold.sectionCoord ℝ (F := E) γ W (γ t)) t :=
  TauCeti.Manifold.differentiableAt_sectionCoord γ W ((hW t).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

omit [I.Boundaryless] [T2Space M] in
/-- The velocity lift of an all-time geodesic is smooth. -/
theorem contMDiffAt_curveVelocityLift (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) t := by
  have h := TauCeti.Manifold.IsGeodesicCurveOn.contMDiffOn_curveVelocityLiftWithin_infty
    (TauCeti.Manifold.isGeodesicCurveOn_univ.mpr hγ)
  have ht := h t (mem_univ t)
  have hfun : curveVelocityLiftWithin I γ univ =
      fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t) := by
    funext s
    rw [TauCeti.Manifold.curveVelocityLiftWithin_apply (I := I),
      TauCeti.Manifold.curveVelocityWithin_univ]
  rwa [hfun] at ht

omit [I.Boundaryless] [T2Space M] in
/-- The velocity field of a geodesic is parallel along it. -/
theorem alongCurve_curveVelocity (hγ : IsGeodesicCurve I γ) (t : ℝ) :
    alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 := by
  rw [← acceleration_def]
  exact hγ.acceleration_eq_zero t

omit [I.Boundaryless] [T2Space M] in
/-- The velocity field of an all-time geodesic is smooth and parallel along it. -/
theorem curveVelocity_smooth_parallel (hγ : IsGeodesicCurve I γ) :
    ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) t ∧
      alongCurve (leviCivitaConnection I M) γ (curveVelocity I γ) t = 0 :=
  fun t ↦ ⟨contMDiffAt_curveVelocityLift hγ t, alongCurve_curveVelocity hγ t⟩

omit [I.Boundaryless] [T2Space M] in
/-- The inner product of two smooth parallel fields along `γ` is constant in the parameter. -/
private theorem inner_eq_of_parallel_fields (hγ : IsGeodesicCurve I γ)
    {P Q : ∀ t, TangentSpace I (γ t)}
    (hPsmooth : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t)
    (hQsmooth : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (γ t) (Q t)) t)
    (hPpar : ∀ t, alongCurve (leviCivitaConnection I M) γ P t = 0)
    (hQpar : ∀ t, alongCurve (leviCivitaConnection I M) γ Q t = 0)
    (t : ℝ) :
    inner ℝ (P t) (Q t) = inner ℝ (P 0) (Q 0) := by
  have hγd : ∀ s ∈ (univ : Set ℝ), MDifferentiableAt 𝓘(ℝ) I γ s :=
    fun s _ ↦ hγ.contMDiff_infty.mdifferentiable (by simp) s
  have hPcoord : ∀ s, DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) γ P (γ s)) s :=
    differentiableAt_sectionCoord_of_contMDiffAt hPsmooth
  have hQcoord : ∀ s, DifferentiableAt ℝ
      (TauCeti.Manifold.sectionCoord ℝ (F := E) γ Q (γ s)) s :=
    differentiableAt_sectionCoord_of_contMDiffAt hQsmooth
  exact (isMetricCompatible_leviCivitaConnection I).inner_eq_of_alongCurve_eq_zero
    (s := univ) isPreconnected_univ hγd
    (fun s _ ↦ hPcoord s) (fun s _ ↦ hQcoord s)
    (fun s _ ↦ hPpar s) (fun s _ ↦ hQpar s) (mem_univ t) (mem_univ 0)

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
      inner_eq_of_parallel_fields (P := V) (Q := V) hγ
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
    rw [inner_eq_of_parallel_fields (P := V) (Q := curveVelocity I γ) hγ
      (fun u ↦ (hVpar u).1) (contMDiffAt_curveVelocityLift hγ) (fun u ↦ (hVpar u).2)
      (alongCurve_curveVelocity hγ) t, hV0, hvorth]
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
  rw [LinearIsometryEquiv.det_eq_one_of_pos_det H hHdet, heven'.neg_one_pow]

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
  rw [LinearIsometryEquiv.det_eq_neg_one_of_neg_det H hHdet, hodd'.neg_one_pow]

/-! ### Compatibility with the closed second-variation theorem -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transporting a tangent vector along an equality of base points does not change the vector. -/
theorem tangentSpace_cast_eq_of_heq {x y : M} (h : x = y) {u : TangentSpace I x}
    {v : TangentSpace I y} (huv : u ≍ v) : (h ▸ u : TangentSpace I y) = v := by
  cases h
  exact eq_of_heq huv

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transporting a tangent vector along an equality of base points does not change the vector. -/
theorem tangentSpace_cast_eq_of_eq {x y : M} (h : x = y) {u : TangentSpace I x}
    {v : TangentSpace I y} (huv : u = v) : (h ▸ u : TangentSpace I y) = v :=
  tangentSpace_cast_eq_of_heq h (heq_of_eq huv)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transporting a tangent vector along an equality of base points does not change its
model-space value. -/
theorem tangentSpace_cast_eq_of_val_eq {x y : M} (h : x = y) {u : TangentSpace I x}
    {v : TangentSpace I y} (huv : (u : E) = (v : E)) : (h ▸ u : TangentSpace I y) = v := by
  cases h
  exact huv

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Transporting a scalar multiple of a tangent vector along an equality of base points. -/
theorem tangentSpace_cast_smul {x y : M} (h : x = y) (c : ℝ) (v : TangentSpace I x) :
    h ▸ (c • v) = c • (h ▸ v) := by
  cases h; rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Equality of tangent-bundle points from an equality of base points and a transported fibre
equality. -/
theorem totalSpace_mk'_eq_of_eq {x y : M} (h : x = y) {v : TangentSpace I x}
    {w : TangentSpace I y} (hv : h ▸ v = w) :
    (TotalSpace.mk' E x v : TangentBundle I M) = TotalSpace.mk' E y w := by
  apply TotalSpace.ext h
  exact (eqRec_heq h v).symm.trans (heq_of_eq hv)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- A periodic velocity lift at the endpoints, for a geodesic loop with periodic velocity. -/
theorem curveVelocityLift_eq_of_periodic (hγ1 : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1) :
    curveVelocityLift I γ 0 = curveVelocityLift I γ 1 := by
  rw [TauCeti.Manifold.curveVelocityLift_apply, TauCeti.Manifold.curveVelocityLift_apply]
  have hc : curveVelocity I γ 1 = curveVelocity I γ 0 := by
    have h0 := hvel 0
    rw [zero_add] at h0
    exact h0
  apply TotalSpace.ext hγ1.symm
  exact (heq_of_eq hc).symm

end ParallelFieldStep



variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M}

/-- The parallel-transport universal property of `holonomy`, packaged in the exact form consumed
by `exists_parallel_normal_field_of_holonomy`: every initial tangent vector extends to a smooth
parallel field `P` with `holonomy hγ hper w = hper ▸ P 1`. -/
theorem holonomy_exists_parallel_field (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0) :
    ∀ w : TangentSpace I (γ 0), ∃ P : ∀ t, TangentSpace I (γ t),
      P 0 = w ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (P t)) t ∧
        alongCurve (leviCivitaConnection I M) γ P t = 0) ∧
      holonomy hγ hper w = hper ▸ P 1 := by
  intro w
  obtain ⟨P, hP0, hP⟩ := hγ.exists_parallel 0 w
  refine ⟨P, hP0, hP, ?_⟩
  rw [← hP0]
  exact holonomy_apply_eq_parallel hγ hper hP

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Endpoint velocity matching from equality of the velocity lifts at `0` and `1`. -/
theorem curveVelocity_cast_eq_of_lift_eq (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1) :
    hper ▸ curveVelocity I γ 1 = curveVelocity I γ 0 := by
  have h : (TotalSpace.mk' E (γ 0) (curveVelocity I γ 0) : TangentBundle I M) =
      TotalSpace.mk' E (γ 1) (curveVelocity I γ 1) := by
    rw [← TauCeti.Manifold.curveVelocityLift_apply (I := I) γ 0,
      ← TauCeti.Manifold.curveVelocityLift_apply (I := I) γ 1]
    exact hvel
  exact tangentSpace_cast_eq_of_heq hper (TotalSpace.ext_iff.mp h).2.symm

/-- **The holonomy fixes the velocity in endpoint form.** Only the matching of the velocity lifts
at the endpoints is needed, not global periodicity of the velocity. -/
theorem holonomy_curveVelocity_of_endpoint (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : hper ▸ curveVelocity I γ 1 = curveVelocity I γ 0) :
    holonomy hγ hper (curveVelocity I γ 0) = curveVelocity I γ 0 := by
  have h := holonomy_apply_eq_parallel hγ hper (curveVelocity_smooth_parallel hγ)
  rw [h, hvel]

/-- **Fixed normal parallel field from holonomy: even-dimensional orientable case.** Let `M` be an
orientable Riemannian manifold of even dimension and `γ` a closed geodesic (`γ 1 = γ 0`) with
periodic velocity and nonzero velocity at `0`. Then there is a smooth parallel normal field `V`
along `γ`, nowhere vanishing, with matching endpoint values `(γ 1 = γ 0) ▸ V 1 = V 0`.

This is the field `V` needed for the closed second-variation argument. -/
theorem exists_parallel_normal_field_even_of_orientable [TauCeti.Orientable I M]
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (heven : Even (Module.finrank ℝ E)) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_even hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity hγ hper hvel) hvelne heven
    (holonomy_det_pos hγ hper) (holonomy_exists_parallel_field hγ hper)

/-- **Fixed normal parallel field: even-dimensional orientable case, endpoint velocity matching.**
The same conclusion as `exists_parallel_normal_field_even_of_orientable`, replacing the periodic
velocity hypothesis by the endpoint matching `curveVelocityLift I γ 0 = curveVelocityLift I γ 1`
(the form used by the closed second-variation theorem). -/
theorem exists_parallel_normal_field_even_of_orientable_of_curveVelocityLift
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
  exists_parallel_normal_field_of_holonomy_even hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity_of_endpoint hγ hper (curveVelocity_cast_eq_of_lift_eq hper hvel))
    hvelne heven (holonomy_det_pos hγ hper) (holonomy_exists_parallel_field hγ hper)

/-- **Fixed normal parallel field from holonomy: odd-dimensional orientation-reversing case.** Let
`γ` be a closed geodesic in odd dimension whose loop has orientation character `-1`, so that its
holonomy reverses orientation. Then there is a smooth parallel normal field `V` along `γ`, nowhere
vanishing, with matching endpoint values `(γ 1 = γ 0) ▸ V 1 = V 0`. -/
theorem exists_parallel_normal_field_odd_of_orientationReversing
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hchar : TauCeti.VectorBundleOrientationCover.orientationCharacter E
        (fun x : M ↦ TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_odd hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity hγ hper hvel) hvelne hodd
    (holonomy_det_neg_of_orientationCharacter_eq_neg_one hγ hper hchar)
    (holonomy_exists_parallel_field hγ hper)

/-- **Fixed normal parallel field: odd-dimensional orientation-reversing case, endpoint velocity
matching.** The same conclusion as `exists_parallel_normal_field_odd_of_orientationReversing`,
replacing the periodic velocity hypothesis by the endpoint matching
`curveVelocityLift I γ 0 = curveVelocityLift I γ 1`. -/
theorem exists_parallel_normal_field_odd_of_orientationReversing_of_curveVelocityLift
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : curveVelocityLift I γ 0 = curveVelocityLift I γ 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hchar : TauCeti.VectorBundleOrientationCover.orientationCharacter E
        (fun x : M ↦ TangentSpace I x) (Fintype.card_fin (Module.finrank ℝ E)) (γ 0)
        (FundamentalGroup.fromPath (.mk (loopPath hγ hper))) = -1) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_odd hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity_of_endpoint hγ hper (curveVelocity_cast_eq_of_lift_eq hper hvel))
    hvelne hodd
    (holonomy_det_neg_of_orientationCharacter_eq_neg_one hγ hper hchar)
    (holonomy_exists_parallel_field hγ hper)

/-- **Fixed normal parallel field: odd-dimensional case with negative holonomy determinant.** A
variant of `exists_parallel_normal_field_odd_of_orientationReversing` taking the negative
determinant of the holonomy directly. -/
theorem exists_parallel_normal_field_odd_of_holonomy_det_neg
    (hγ : IsGeodesicCurve I γ) (hper : γ 1 = γ 0)
    (hvel : Function.Periodic (curveVelocity I γ) 1)
    (hvelne : curveVelocity I γ 0 ≠ 0)
    (hodd : Odd (Module.finrank ℝ E))
    (hneg : LinearMap.det
        ((holonomy hγ hper).toLinearEquiv :
          TangentSpace I (γ 0) →ₗ[ℝ] TangentSpace I (γ 0)) < 0) :
    ∃ V : ∀ t, TangentSpace I (γ t),
      V 0 ≠ 0 ∧
      (∀ t, V t ≠ 0) ∧
      (∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (V t)) t) ∧
      (∀ t, alongCurve (leviCivitaConnection I M) γ V t = 0) ∧
      (∀ t, inner ℝ (V t) (curveVelocity I γ t) = 0) ∧
      (hper ▸ V 1) = V 0 :=
  exists_parallel_normal_field_of_holonomy_odd hγ hper (holonomy hγ hper)
    (holonomy_curveVelocity hγ hper hvel) hvelne hodd hneg
    (holonomy_exists_parallel_field hγ hper)

end TauCeti.Manifold

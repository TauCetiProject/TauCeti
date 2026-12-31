/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothApprox.Noncontractible
public import TauCeti.Geometry.Manifold.Riemannian.Synge.LocalReplacement.Basic
public import TauCeti.Geometry.Manifold.Orientation.Cover.TangentCharacter
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Holonomy
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FixedNormal
public import TauCeti.Geometry.Manifold.Riemannian.SecondVariation.ClosedGeodesic
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Topology.MappingSpace.FreeLoop.Basic

/-!
# Metric-space core of the Synge contradiction

This file proves the two metric-space contradictions underlying Synge's theorem: a compact
connected orientable even-dimensional Riemannian manifold of positive sectional curvature is
simply connected, and a compact connected odd-dimensional Riemannian manifold of positive
sectional curvature is orientable.

The geometric inputs come from `TauCeti.Geometry.Manifold.Geodesic.FreeLoop.Minimizer`,
`TauCeti.Geometry.Manifold.Geodesic.FixedNormal` and
`TauCeti.Geometry.Manifold.SecondVariation.ClosedGeodesic`:

* `TauCeti.Manifold.exists_smooth_closed_geodesic_of_noncontractible` (in
  `LocalReplacement.Basic`) produces a shortest closed geodesic representative of a free-loop
  class.
* `TauCeti.Manifold.exists_parallel_normal_field_of_even_of_tangentOrientationCharacter_eq_one`
  and `exists_parallel_normal_field_of_odd_of_tangentOrientationCharacter_eq_neg_one` supply a
  nowhere-zero parallel normal field with matching endpoints, according to the orientation
  character of the loop.
* `TauCeti.Manifold.false_of_freeLoop_length_min` turns such a field along a minimal closed
  geodesic into a contradiction through the second variation of length.

The private lemma `false_of_loopLift_of_parallel_normal_field` packages this last step once for
both parities; `false_of_not_simplyConnected_of_even` and `false_of_not_orientable_of_odd` supply
the orientation character and the fixed-normal field in the even and odd cases.

## References

* R. L. Bishop, *Riemannian Geometry*, arXiv:1303.5390v2, Theorem 7.9 (even dimension) and
  Problem 7.11 (odd-dimensional orientability).
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser 1992, Ch. 9, §3, Corollary 3.10.
-/

public section

open Bundle CovariantDerivative Filter Set TauCeti.Manifold
open TauCeti.Manifold.OrientationCover
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.Synge

section NonorientableLoop

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On a connected non-orientable manifold there is a free loop with orientation character `-1`
which is not freely homotopic to any constant loop. -/
private lemma exists_freeLoop_orientationCharacter_eq_neg_one_and_not_joined_const
    [ConnectedSpace M] (h : ¬ TauCeti.Orientable I M) (x : M) :
    ∃ f : C(Circle, M),
      TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
        (fun x : M => TangentSpace I x)
        (Fintype.card_fin (Module.finrank ℝ E)) f = -1 ∧
      ∀ y : M, ¬ Joined f (ContinuousMap.const Circle y) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨g, hg⟩ :=
    (not_orientable_iff_exists_tangentOrientationCharacter_eq_neg_one
      (I := I) (M := M) x).mp h
  let γ : Path x x := Quotient.out (FundamentalGroup.toPath g)
  have hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g :=
    FundamentalGroup.fromPath_mk_out g
  have hfchar : TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter E
      (fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) γ.toCircle = -1 := by
    rw [TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_toCircle
      (F := E) (E := fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) γ]
    rw [hγ]
    exact hg
  refine ⟨γ.toCircle, hfchar, fun y hjoin ↦ ?_⟩
  have h := TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_eq_of_joined
    (F := E) (E := fun x : M => TangentSpace I x)
    (Fintype.card_fin (Module.finrank ℝ E)) hjoin
  rw [hfchar, TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_const] at h
  exact neg_units_ne_self (1 : ℤˣ) h

end NonorientableLoop

section Contradiction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- **The closed second-variation contradiction for a minimal closed geodesic.** Given a free loop
`γ` whose periodic lift `loopLift γ` is a geodesic with nowhere-zero velocity at `0`,
minimal in the free homotopy class, and a nowhere-zero parallel normal field `V` along
`loopLift γ` that closes up at the endpoints, the hypotheses of
`TauCeti.Manifold.false_of_freeLoop_length_min` hold, so positive sectional curvature gives a
contradiction. -/
private lemma false_of_loopLift_of_parallel_normal_field
    {γ : C(Circle, M)} (hgeod : IsGeodesicCurve I (loopLift γ))
    (hvelne0 : TauCeti.Manifold.curveVelocity I (loopLift γ) 0 ≠ 0)
    (hmin : ∀ ℓ : C(Circle, M), Joined γ ℓ →
      Manifold.pathELength I (loopLift γ) 0 1 ≤
        eVariationOn (fun t : unitInterval ↦ ℓ (TauCeti.unitToCircle t)) univ)
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v v) u)
    {V : ∀ t, TangentSpace I (loopLift γ t)}
    (hVne : ∀ t, V t ≠ 0)
    (hVsmAt : ∀ t, ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (loopLift γ t) (V t)) t)
    (hVpar : ∀ t, alongCurve (leviCivitaConnection I M) (loopLift γ) V t = 0)
    (hVnormal : ∀ t, inner ℝ (V t) (TauCeti.Manifold.curveVelocity I (loopLift γ) t) = 0)
    (hVend : ((loopLift_zero_eq_one γ).symm ▸ V 1) = V 0) : False := by
  let Γ : ℝ → M := loopLift γ
  have hΓ1 : Γ 1 = Γ 0 := (loopLift_zero_eq_one γ).symm
  have hVsmooth : ContMDiff 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (Γ t) (V t)) :=
    (show ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun t ↦ TotalSpace.mk' E (Γ t) (V t)) from hVsmAt).of_le (by norm_num)
  have hVsmoothOn : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent 3
      (fun t ↦ TotalSpace.mk' E (Γ t) (V t)) (Icc (0 : ℝ) 1) :=
    hVsmooth.contMDiffOn
  have hΓcont : ContinuousOn Γ (Icc (0 : ℝ) 1) := (continuous_loopLift γ).continuousOn
  have hvelne : ∀ t, TauCeti.Manifold.curveVelocity I Γ t ≠ 0 :=
    fun t => hgeod.curveVelocity_ne_zero (a := 0) (b := t) hvelne0
  have hminB : ∀ ⦃ℓ : C(Circle, M)⦄,
      Joined (loopOfClosedCurve Γ hΓcont hΓ1) ℓ →
      Manifold.pathELength I Γ 0 1 ≤
        eVariationOn (fun t : unitInterval ↦ ℓ (TauCeti.unitToCircle t)) univ := by
    intro ℓ hℓ
    rw [loopOfClosedCurve_loopLift_eq γ] at hℓ
    exact hmin ℓ hℓ
  exact false_of_freeLoop_length_min (I := I) (M := M) (γ := Γ) (V := V)
    ((isGeodesicCurveOn_univ.mpr hgeod).mono (uniqueDiffOn_Ioo (0 : ℝ) 1) (subset_univ _))
    hΓ1 (fun t _ ↦ hvelne t) hVsmoothOn
    (fun t _ ↦ hVpar t) (fun t _ ↦ hVnormal t) (fun t _ ↦ hVne t)
    hVend (fun t _ u v h ↦ hK (Γ t) u v h) hminB

/-- **Even-dimensional contradiction.** A compact connected orientable even-dimensional Riemannian
manifold of positive sectional curvature cannot fail to be simply connected. -/
theorem false_of_not_simplyConnected_of_even [ConnectedSpace M] [CompactSpace M]
    [TauCeti.Orientable I M]
    (heven : Even (Module.finrank ℝ E))
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v v) u)
    (hns : ¬ SimplyConnectedSpace M) : False := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨γ₀, -, hnc⟩ :=
    exists_smooth_noncontractible_loop_of_not_simplyConnectedSpace
      (I := I) (M := M) hns
  obtain ⟨γ, -, _L, -, -, hgeod, -, hvelne0, -, hminJ, -⟩ :=
    exists_smooth_closed_geodesic_of_noncontractible (I := I) (M := M) γ₀ hnc
  let Γ : ℝ → M := loopLift γ
  have hΓ1 : Γ 1 = Γ 0 := (loopLift_zero_eq_one γ).symm
  have hchar : tangentOrientationCharacter I (Γ 0)
      (FundamentalGroup.fromPath (.mk (hgeod.loopPath hΓ1))) = 1 :=
    tangentOrientationCharacter_eq_one_of_orientable (I := I) (M := M)
      (inferInstance : TauCeti.Orientable I M) (Γ 0)
      (FundamentalGroup.fromPath (.mk (hgeod.loopPath hΓ1)))
  have hV :=
    TauCeti.Manifold.exists_parallel_normal_field_of_even_of_tangentOrientationCharacter_eq_one
      (I := I) (M := M) (γ := Γ) hgeod hΓ1
      (TauCeti.Manifold.curveVelocityLift_loopLift_zero_eq_one (I := I) (M := M) (γ := γ))
      hvelne0 heven hchar
  obtain ⟨V, hVne, hVsmAt, hVpar, hVnormal, hVend⟩ := hV
  exact false_of_loopLift_of_parallel_normal_field (I := I) (M := M) (γ := γ)
    hgeod hvelne0 hminJ hK hVne hVsmAt hVpar hVnormal hVend

/-- **Odd-dimensional contradiction.** A compact connected odd-dimensional Riemannian manifold of
positive sectional curvature cannot fail to be orientable. -/
theorem false_of_not_orientable_of_odd [ConnectedSpace M] [CompactSpace M]
    (hodd : Odd (Module.finrank ℝ E))
    (hK : ∀ x (u v : TangentSpace I x), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ
        ((CovariantDerivative.leviCivitaConnection I M).curvatureTensor x u v v) u)
    (hnotO : ¬ TauCeti.Orientable I M) : False := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let x : M := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨f, hfchar, hfnotjoin⟩ :=
    exists_freeLoop_orientationCharacter_eq_neg_one_and_not_joined_const (I := I) (M := M) hnotO x
  have hnc : f ∉ TauCeti.contractibleLoops M := by
    intro hmem
    obtain ⟨y, hy⟩ := TauCeti.mem_contractibleLoops_iff.mp hmem
    exact hfnotjoin y hy
  obtain ⟨γ, hγmem, _L, -, -, hgeod, -, hvelne0, -, hminJ, -⟩ :=
    exists_smooth_closed_geodesic_of_noncontractible (I := I) (M := M) f hnc
  let Γ : ℝ → M := loopLift γ
  have hΓ1 : Γ 1 = Γ 0 := (loopLift_zero_eq_one γ).symm
  have hchar : tangentOrientationCharacter I (Γ 0)
      (FundamentalGroup.fromPath (.mk (hgeod.loopPath hΓ1))) = -1 := by
    rw [← TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_toCircle
      (F := E) (E := fun x : M => TangentSpace I x)
      (hι := Fintype.card_fin (Module.finrank ℝ E)) (hgeod.loopPath hΓ1)]
    have hloopMapEq : (hgeod.loopPath hΓ1).toCircle = γ := by
      apply ContinuousMap.ext_unitToCircle
      intro t
      rw [Path.toCircle_unitToCircle, hgeod.loopPath_apply]
      exact loopLift_apply_unitInterval γ t
    rw [hloopMapEq]
    have hjoin : Joined f γ := mem_pathComponent_iff.mp hγmem
    have h := TauCeti.VectorBundleOrientationCover.freeLoopOrientationCharacter_eq_of_joined
      (F := E) (E := fun x : M => TangentSpace I x)
      (Fintype.card_fin (Module.finrank ℝ E)) hjoin
    rw [hfchar] at h
    exact h.symm
  have hV :=
    TauCeti.Manifold.exists_parallel_normal_field_of_odd_of_tangentOrientationCharacter_eq_neg_one
      (I := I) (M := M) (γ := Γ) hgeod hΓ1
      (TauCeti.Manifold.curveVelocityLift_loopLift_zero_eq_one (I := I) (M := M) (γ := γ))
      hvelne0 hodd hchar
  obtain ⟨V, hVne, hVsmAt, hVpar, hVnormal, hVend⟩ := hV
  exact false_of_loopLift_of_parallel_normal_field (I := I) (M := M) (γ := γ)
    hgeod hvelne0 hminJ hK hVne hVsmAt hVpar hVnormal hVend

end Contradiction

end TauCeti.Manifold.Synge

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Gauss.Scalar
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.LevelSet
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Distance
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci.Bounds

/-!
# Hypersurfaces in small geodesic spheres

Let `p` be a point of a Riemannian manifold `N` of dimension `n`, and `d = d(p, ·)`. A hypersurface
`f : M → N` lying in the geodesic sphere `{d = t}` of a small radius `t` has all its principal
curvatures equal to `-1 / t + O(1)`, and hence scalar curvature at least
`(n - 1) (n - 2) / t² - O(1 / t) - O(1)`, with constants depending only on `N`, `p` and the
manifold `M`, not on the metric of `M`, on `f` or on `t`. These are
the tube estimates about a point in the Gromov–Lawson surgery construction. The scalar curvature
bound is the lower bound `(q - 1) (q - 2) / s² - C / s - C ≤ Scal(g s)` on the metrics `g s` of the
distance tubes which the bending of a metric consumes
(`TauCeti.exists_hasPositiveScalarCurvature_compTime`), here with the codimension `q = n` of a
point.

The shape operator of an immersion into a level set of a function `ρ` with `|grad ρ| = 1` is
read off from the Hessian of `ρ`, `⟪S_ν v, w⟫ = -Hess ρ(df v, df w)` for `ν = grad ρ`
(`TauCeti.inner_immersionShapeOperatorAt_normalize_mgradient`). So if the Hessian of `ρ` is within
`C` of `c` times the metric on the orthogonal complement of `grad ρ`, then the shape operator of an
isometric immersion into a level set is within `C` of `-c` times the identity
(`TauCeti.norm_immersionShapeOperatorAt_normalize_mgradient_add_smul_le`, which holds for any
gradient after dividing `c` and `C` by `|grad ρ|`). For the distance
`ρ = d` near `p` this holds with `c = 1 / d`
(`TauCeti.Manifold.exists_abs_hessian_dist_sub_inner_div_le`), which gives the principal curvature
estimate for hypersurfaces in small geodesic spheres
(`TauCeti.Manifold.exists_norm_immersionShapeOperatorAt_add_inv_smul_le`). The scalar Gauss
equation for a hypersurface whose shape operator is close to a multiple of the identity
(`TauCeti.le_scalarCurvature_of_norm_immersionShapeOperatorAt_sub_smul_starProjection_le`), with
bounds on the ambient scalar and Ricci curvatures near `p`, turns this into the scalar curvature
estimate (`TauCeti.Manifold.exists_le_scalarCurvature_of_dist_eq`).

Both estimates hold with constants independent of the metric of `M`, of `f` and of the radius `t`.
The scalar curvature estimate is stated for an arbitrary smooth metric `g` on `M` which `f` pulls
back to, so that it applies at once to a whole family of metrics on a fixed manifold, such as the
metrics induced on the geodesic spheres of all small radii about `p`, read on one sphere in polar
coordinates. On the degenerate sphere of radius `0` an isometric immersion only exists from a
manifold of dimension `0`, and both estimates hold trivially there.

## Main results

* `TauCeti.Manifold.exists_norm_immersionShapeOperatorAt_add_inv_smul_le`: the principal
  curvatures of a hypersurface in a geodesic sphere of small radius `t` are `-1 / t + O(1)`.
* `TauCeti.Manifold.exists_le_scalarCurvature_of_dist_eq`: the scalar curvature of a hypersurface
  in a geodesic sphere of small radius `t` in an `n`-manifold is at least
  `(n - 1) (n - 2) / t² - C / t - C`.

## References

* M. Gromov, H. B. Lawson, *The classification of simply connected manifolds of positive scalar
  curvature*, Ann. of Math. 111 (1980), 423–434, proof of Theorem A (the principal curvatures and
  scalar curvature of small distance tubes).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapters 8
  and 11.
-/

public section

open Bundle CovariantDerivative Filter Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

open Manifold TauCeti.Manifold

namespace TauCeti

section GeodesicSphere

variable
  {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless] [MetricSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  [IsRiemannianManifold J N]

namespace Manifold

/-- **The principal curvatures of a hypersurface in a small geodesic sphere.** For a point `p` of
`N` there are `r > 0` and `C ≥ 0` with the following property. Let `f : M → N` be `C²` at `x`, with
differential preserving inner products at `x`, and take values in the geodesic sphere `{d = t}`
about `p` near `x`, where `d = d(p, ·)` and `t < r`. Then the shape operator of `f` at `x` in the
outward unit normal direction `grad d` is within `C` of `-1 / t` times the identity:
`|S v + v / t| ≤ C |v|`. The constants do not depend on the metric of `M`. -/
theorem exists_norm_immersionShapeOperatorAt_add_inv_smul_le [IsManifold I 2 M] (p : N) :
    ∃ r > 0, ∃ C ≥ 0, ∀ [RiemannianBundle (fun y : M ↦ TangentSpace I y)] ⦃f : M → N⦄ ⦃x : M⦄
      ⦃t : ℝ⦄, t < r → ContMDiffAt I J 2 f x →
      (∀ v w : TangentSpace I x, ⟪v, w⟫_ℝ = ⟪mfderiv I J f x v, mfderiv I J f x w⟫_ℝ) →
      (∀ᶠ y in 𝓝 x, dist p (f y) = t) → ∀ v : TangentSpace I x,
        ‖immersionShapeOperatorAt (I := I) (leviCivitaConnection J N) f x
            (NormedSpace.normalize (mgradient J (fun y ↦ dist p y) (f x))) v + t⁻¹ • v‖ ≤
          C * ‖v‖ := by
  obtain ⟨r₀, hr₀, hn⟩ := exists_isNormalDomain_ball (I := J) p
  obtain ⟨r₁, hr₁, C, hC0, hC⟩ := exists_abs_hessian_dist_sub_inner_div_le (I := J) p
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, C, hC0, @fun _ f x t htr hf hg hlevel v ↦ ?_⟩
  have hdist : dist p (f x) = t := hlevel.self_of_nhds
  rcases (hdist ▸ dist_nonneg : 0 ≤ t).eq_or_lt with rfl | ht
  · -- On the degenerate sphere of radius `0` the tangent space of `M` at `x` is trivial.
    have := subsingleton_tangentSpace_of_inner_mfderiv_of_eventuallyEq_const
      (fun v ↦ (hg v v).symm) (hlevel.mono fun _ hy ↦ (dist_eq_zero.1 hy).symm)
    simp [Subsingleton.elim v 0]
  have hne : f x ≠ p := fun h ↦ ht.ne' (by rw [← hdist, h, dist_self])
  have hq : f x ∈ ball p r₀ := by
    rw [mem_ball, dist_comm, hdist]
    exact htr.trans_le (min_le_left _ _)
  have hH (u w : TangentSpace J (f x)) (hu : ⟪mgradient J (fun y ↦ dist p y) (f x), u⟫_ℝ = 0) :
      |hessian J (fun y ↦ dist p y) (f x) u w - t⁻¹ * ⟪u, w⟫_ℝ| ≤ C * ‖u‖ * ‖w‖ := by
    have h := hC (f x) hne (hdist.trans_lt (htr.trans_le (min_le_right _ _))) u w hu
    rwa [hdist, div_eq_inv_mul] at h
  have h := norm_immersionShapeOperatorAt_normalize_mgradient_add_smul_le hf hg
    ((hn.contMDiffAt_dist subset_rfl hq hne).of_le (by simp))
    (hlevel.mono fun y hy ↦ hy.trans hdist.symm) (fun u w hu _ ↦ hH u w hu) v
  rwa [hn.norm_mgradient_dist subset_rfl hq hne, div_one, div_one] at h

/-- Near `p` and away from it, the unit radial vector `ν = grad d / |grad d|`, `d = d(p, ·)`, is a
unit vector, and the ambient term `Scal(q) - 2 Ric(ν, ν)` of the scalar Gauss equation for a
hypersurface with unit normal `ν` at `q` is bounded below. -/
private theorem exists_neg_le_scalarCurvature_sub_two_mul_ricciTensor (p : N) :
    ∃ ε > 0, ∃ A, ∀ q, q ≠ p → dist p q < ε →
      ‖NormedSpace.normalize (mgradient J (fun y ↦ dist p y) q)‖ = 1 ∧
      -A ≤ (leviCivitaConnection J N).scalarCurvature q -
        2 * (leviCivitaConnection J N).ricciTensor q
          (NormedSpace.normalize (mgradient J (fun y ↦ dist p y) q))
          (NormedSpace.normalize (mgradient J (fun y ↦ dist p y) q)) := by
  have : LocallyCompactSpace N := Manifold.locallyCompact_of_finiteDimensional J
  have : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := J) (n := ∞)
  obtain ⟨r₀, hr₀, hn⟩ := exists_isNormalDomain_ball (I := J) p
  obtain ⟨K, hK, hKp⟩ := exists_compact_mem_nhds p
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 hKp
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (leviCivitaConnection J N).continuous_scalarCurvature.continuousOn
  obtain ⟨B, -, hB⟩ :=
    (leviCivitaConnection J N).exists_bound_abs_ricciTensor_unit_of_isCompact hK
  refine ⟨min ε r₀, lt_min hε hr₀, A + 2 * B, fun q hne hq ↦ ?_⟩
  have hqK : q ∈ K := hεK (by rw [mem_ball, dist_comm]; exact hq.trans_le (min_le_left _ _))
  have hν : ‖NormedSpace.normalize (mgradient J (fun y ↦ dist p y) q)‖ = 1 :=
    NormedSpace.norm_normalize_eq_one_iff.2 (hn.mgradient_dist_ne_zero subset_rfl
      (by rw [mem_ball, dist_comm]; exact hq.trans_le (min_le_right _ _)) hne)
  have hAq := (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hA q hqK))).1
  have hBq := (abs_le.1 (hB q hqK _ hν)).2
  exact ⟨hν, by linarith⟩

variable [T2Space M] [IsManifold I ∞ M]

/-- **The scalar curvature of a hypersurface in a small geodesic sphere.** Let `N` have dimension
`n` and `M` dimension `n - 1`. For a point `p` of `N` there are `r > 0` and `C ≥ 0` with the
following property. Let `g` be a smooth metric on `M` and `f : M → N` a `C³` map on an open set
`U ∋ x` which pulls back the metric of `N` to `g` and takes values in the geodesic sphere
`{d(p, ·) = t}` with `t < r`. Then the scalar curvature of `g` at `x` is at least
`(n - 1) (n - 2) / t² - C / t - C`. The constants do not depend on `g`, `f` or `t`. -/
theorem exists_le_scalarCurvature_of_dist_eq (hdim : finrank ℝ F = finrank ℝ E + 1) (p : N) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (g : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y))
      ⦃f : M → N⦄ ⦃U : Set M⦄ ⦃x : M⦄ ⦃t : ℝ⦄, t < r → IsOpen U → x ∈ U →
      ContMDiffOn I J 3 f U →
      (∀ y ∈ U, ∀ v w : TangentSpace I y,
        g.inner y v w = ⟪mfderiv I J f y v, mfderiv I J f y w⟫_ℝ) →
      (∀ y ∈ U, dist p (f y) = t) →
      ((finrank ℝ F : ℝ) - 1) * ((finrank ℝ F : ℝ) - 2) / t ^ 2 - C / t - C ≤
        g.scalarCurvature x := by
  obtain ⟨r₁, hr₁, C₁, -, hS⟩ := exists_norm_immersionShapeOperatorAt_add_inv_smul_le
    (I := I) (M := M) (J := J) p
  obtain ⟨ε, hε, A, hA⟩ := exists_neg_le_scalarCurvature_sub_two_mul_ricciTensor (J := J) p
  set m : ℝ := (finrank ℝ E : ℝ) with hm
  set C := max (2 * (m + 1) * m * C₁) (|A| + m * C₁ ^ 2)
  have hC0 : 0 ≤ C := le_max_of_le_right (by positivity)
  refine ⟨min r₁ ε, lt_min hr₁ hε, C, hC0, @fun g f U x t htr hU hxU hf hg hd ↦ ?_⟩
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have hg' (y : M) (hy : y ∈ U) (v w : TangentSpace I y) :
      ⟪v, w⟫_ℝ = ⟪mfderiv I J f y v, mfderiv I J f y w⟫_ℝ :=
    (g.inner_riemannianBundle y v w).trans (hg y hy v w)
  rw [g.scalarCurvature_eq_scalarCurvature_leviCivitaConnection rfl]
  have hlevel : ∀ᶠ y in 𝓝 x, dist p (f y) = t := eventually_of_mem (hU.mem_nhds hxU) hd
  have hdist : dist p (f x) = t := hd x hxU
  rcases (hdist ▸ dist_nonneg : 0 ≤ t).eq_or_lt with rfl | ht
  · -- On the degenerate sphere of radius `0` the tangent space of `M` at `x` is trivial, so the
    -- scalar curvature vanishes and the bound reads `-C ≤ 0`.
    have := subsingleton_tangentSpace_of_inner_mfderiv_of_eventuallyEq_const
      (fun v ↦ (hg' x hxU v v).symm) (hlevel.mono fun _ hy ↦ (dist_eq_zero.1 hy).symm)
    rw [(leviCivitaConnection I M).scalarCurvature_eq_zero_of_ricciTensor_eq_zero x
      (Subsingleton.elim _ _)]
    simpa using hC0
  -- The outward unit normal `ν = grad d` at `f x`, and the scalar Gauss equation.
  have hne : f x ≠ p := fun h ↦ ht.ne' (by rw [← hdist, h, dist_self])
  obtain ⟨hν1, hAx⟩ := hA (f x) hne (hdist.trans_lt (htr.trans_le (min_le_right _ _)))
  set ν := NormedSpace.normalize (mgradient J (fun y ↦ dist p y) (f x))
  have hν : ν ∈ orthogonalNormalSpace I J f x :=
    Submodule.smul_mem _ _ (eventually_mgradient_mem_orthogonalNormalSpace
      (hlevel.mono fun y hy ↦ hy.trans hdist.symm)).self_of_nhds
  have hSx := hS (htr.trans_le (min_le_left _ _))
    ((hf.contMDiffAt (hU.mem_nhds hxU)).of_le (by norm_num)) (hg' x hxU) hlevel
  have hgauss := le_scalarCurvature_of_norm_immersionShapeOperatorAt_sub_smul_starProjection_le
    (isLeviCivitaConnection_leviCivitaConnection I (M := M))
    (isMetricCompatible_leviCivitaConnection J (M := N))
    ((isTorsionFree_iff_torsion_eq_zero _).2
      (isLeviCivitaConnection_leviCivitaConnection J (M := N)).torsion)
    hU hxU hf hg' hdim hν hν1 ⊤ (c := -t⁻¹) (C := C₁)
    (fun v ↦ by simpa [Submodule.starProjection_top] using hSx v)
  rw [finrank_top, finrank_tangentSpace, abs_neg, abs_of_pos (inv_pos.2 ht), neg_sq, ← hm]
    at hgauss
  -- Compare the constants, using the ambient bound at `f x`.
  have hF : (finrank ℝ F : ℝ) = m + 1 := by rw [hdim, hm]; push_cast; rfl
  have h₁ : 2 * (m + 1) * m * C₁ * t⁻¹ ≤ C * t⁻¹ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.2 ht.le)
  have h₂ : |A| + m * C₁ ^ 2 ≤ C := le_max_right _ _
  have h₃ := le_abs_self A
  rw [hF, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  linarith

end Manifold

end GeodesicSphere

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Hessian
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ExitTime
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic

/-!
# Geodesics at a strictly convex boundary

Let `M` be a Riemannian manifold with boundary modelled on the half-space `𝓡∂ (n + 1)`. Its
geodesics are those of `M` itself, with the Levi-Civita connection at boundary points. This file
shows that a strictly convex boundary repels the geodesics tangent to it.

Let `ρ` be a boundary defining function near `q ∈ ∂M`, for instance the normal coordinate `x⁰` of
a chart at `q`, and let `γ` be a geodesic of `M` with `γ(0) = q` and `γ'(0) = v` tangent to `∂M`.
Then `(ρ ∘ γ)(0) = 0`, `(ρ ∘ γ)'(0) = dρ(v) = 0` and `(ρ ∘ γ)''(0) = Hess ρ(v, v)`, the
derivatives being one-sided when `γ` only runs for nonnegative times. When `∂M` is strictly convex
at `q` and `v ≠ 0`, this Hessian is negative, so `ρ ∘ γ < 0` just after `0`, and `γ` cannot stay in
`M`. The results are:

* `TauCeti.not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt`: **tangent geodesics leave a
  strictly convex boundary.** If `∂M` is strictly convex at `q` and `0 ≠ v ∈ T_q∂M`, no geodesic
  of `M` starting at `q` with velocity `v` is defined on a neighbourhood of `0` in `[0, ∞)`, such
  as `[0, ε)` with `ε > 0`.
* `TauCeti.Manifold.exitTime_eq_zero_of_isStrictlyConvexAt`: hence such a vector has exit time `0`.
* `TauCeti.mem_interior_of_isGeodesicCurveOn`: **no interior tangency.** If `∂M` is strictly
  convex, a nonconstant geodesic of `M` on `[a, b]` lies in the interior of `M` at every time
  strictly between `a` and `b`: at such a time where it met `∂M` its velocity would be nonzero
  (a geodesic has constant speed) and tangent to `∂M`, and the geodesic would leave `M` just after
  that time.
* `TauCeti.mem_interior_of_isGeodesicCurveOnFrom`: in particular a geodesic of `M` on `[0, T]` with
  nonzero initial velocity, for instance one starting at a boundary point in an inward direction,
  lies in the interior of `M` except possibly at its endpoints.

No Hausdorff or countability hypothesis on `M` is needed.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Section 3.1, Lemmas 3.1.12 and 3.1.13.
-/

public section

noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- **Tangent geodesics leave a strictly convex boundary.** If the boundary of `M` is strictly
convex at `q`, then for every nonzero `v ∈ T_q∂M` there is no geodesic of `M`, starting at `q`
with velocity `v`, on a parameter set `s` which is a neighbourhood of `0` within `[0, ∞)`, such as
`[0, ε)` or `[0, ε]` with `ε > 0`. -/
theorem not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt
    {q : (𝓡∂ (n + 1)).boundary M} (hq : IsStrictlyConvexAt q)
    {v : TangentSpace (𝓡∂ (n + 1)) (q : M)} (hv : v ∈ boundaryTangentSpace q) (hv0 : v ≠ 0)
    {s : Set ℝ} (hs : s ∈ 𝓝[≥] 0) :
    ¬ ∃ γ : ℝ → M, Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s q v := by
  rintro ⟨γ, hγ⟩
  obtain ⟨p, hp⟩ := q
  -- The normal coordinate `ρ` of the chart at `p` is a boundary defining function near `p`.
  set e := chartAt (EuclideanHalfSpace (n + 1)) p
  set ρ : M → ℝ := fun y ↦ (e y).val 0
  have hρ : IsBoundaryDefiningFunctionOn n ρ e.source :=
    isBoundaryDefiningFunctionOn_normal
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ (n + 1)) (n := ∞) p)
  have hpe : p ∈ e.source := mem_chart_source _ p
  -- Strict convexity: `Hess ρ (v, v) < 0`.
  have hneg : Manifold.hessian (𝓡∂ (n + 1)) ρ p v v < 0 := by
    rw [boundaryTangentSpace_def] at hv
    obtain ⟨w, rfl⟩ := hv
    exact (hρ.isStrictlyConvexAt_iff_forall_hessian_neg hpe).1 hq w
      (by rintro rfl; exact hv0 (map_zero _))
  -- Since also `dρ(v) = 0`, `ρ ∘ γ < ρ p = 0` just after `0`.
  have hlt := hγ.eventually_nhdsGT_lt_of_hessian_neg hs
    (((hρ.contMDiffOn p hpe).contMDiffAt (hρ.isOpen.mem_nhds hpe)).of_le (by simp))
    ((hρ.mvfderiv_eq_zero_iff (q := ⟨p, hp⟩) hpe v).2 hv).le hneg
  -- But `γ` stays in the chart just after `0`, where `ρ ≥ 0`.
  have hnear : ∀ᶠ r in 𝓝[>] 0, γ r ∈ e.source :=
    nhdsWithin_mono 0 Ioi_subset_Ici_self (nhdsWithin_le_of_mem hs
      ((hγ.isGeodesicCurveOn.continuousOn 0 hγ.zero_mem).preimage_mem_nhdsWithin
        (hρ.isOpen.mem_nhds (hγ.base_eq ▸ hpe))))
  obtain ⟨r, hr, hrU⟩ := (hlt.and hnear).exists
  exact (hρ.nonneg hrU).not_gt (hr.trans_eq (hρ.eq_zero p hpe hp))

/-- A nonzero vector tangent to a strictly convex boundary has **exit time** `0`: no geodesic of
`M` with this initial velocity is defined on any `[0, T]`, `T > 0`. -/
theorem Manifold.exitTime_eq_zero_of_isStrictlyConvexAt {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : TangentSpace (𝓡∂ (n + 1)) (q : M)}
    (hv : v ∈ boundaryTangentSpace q) (hv0 : v ≠ 0) :
    exitTime (𝓡∂ (n + 1)) (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) (q : M) v) = 0 :=
  exitTime_eq_zero_iff.2 fun _ hT γ hγ ↦
    not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt hq hv hv0 (Icc_mem_nhdsGE hT) ⟨γ, hγ⟩

/-- **No interior tangency.** If the boundary of `M` is strictly convex, a nonconstant geodesic of
`M` on `[a, b]` lies in the interior of `M` at every time strictly between `a` and `b`. -/
theorem mem_interior_of_isGeodesicCurveOn (hconv : IsStrictlyConvexBoundary n M) {γ : ℝ → M}
    {a b : ℝ} (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Icc a b))
    (hnc : ∃ s ∈ Icc a b, γ s ≠ γ a) {t : ℝ} (ht : t ∈ Ioo a b) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint (γ t) with hi | hb
  · exact hi
  exfalso
  have hab : a < b := ht.1.trans ht.2
  have hγo : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ioo a b) :=
    hγ.mono (uniqueDiffOn_Ioo a b) Ioo_subset_Icc_self
  -- The velocity at `t` is nonzero: otherwise `γ` is constant on `(a, b)`, hence on `[a, b]`.
  have hv0 : Manifold.curveVelocity (𝓡∂ (n + 1)) γ t ≠ 0 := by
    intro h0
    have hconst := hγo.eqOn_const_of_curveVelocity_eq_zero isOpen_Ioo isPreconnected_Ioo ht h0
    have := (𝓡∂ (n + 1)).t1Space M
    have hsub : Icc a b ⊆ γ ⁻¹' {γ t} := by
      have hIoo : Ioo a b ⊆ Icc a b ∩ γ ⁻¹' {γ t} :=
        fun r hr ↦ ⟨Ioo_subset_Icc_self hr, hconst hr⟩
      rw [← closure_Ioo hab.ne]
      exact (closure_minimal hIoo (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton)).trans inter_subset_right
    obtain ⟨s, hs, hne⟩ := hnc
    exact hne ((hsub hs).trans (hsub (left_mem_Icc.2 hab.le)).symm)
  -- The velocity at `t` is tangent to the boundary, and the geodesic from `γ t` runs on a
  -- neighbourhood of `0`.
  exact not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt
    (isStrictlyConvexBoundary_iff.1 hconv ⟨γ t, hb⟩)
    (curveVelocity_mem_boundaryTangentSpace γ hb) hv0
    (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (sub_neg.2 ht.1) (sub_pos.2 ht.2)))
    ⟨_, hγo.isGeodesicCurveOnFrom_comp_add_const ht⟩

/-- If the boundary of `M` is strictly convex, a geodesic of `M` on `[0, T]` with nonzero initial
velocity lies in the interior of `M` at every time strictly between `0` and `T`. This applies to a
geodesic which starts at a boundary point in an inward direction. -/
theorem mem_interior_of_isGeodesicCurveOnFrom (hconv : IsStrictlyConvexBoundary n M) {γ : ℝ → M}
    {T : ℝ} {p : M} {v : TangentSpace (𝓡∂ (n + 1)) p}
    (hγ : Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ (Icc 0 T) p v) (hv : v ≠ 0) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : γ t ∈ (𝓡∂ (n + 1)).interior M := by
  refine mem_interior_of_isGeodesicCurveOn hconv hγ.isGeodesicCurveOn ?_ ht
  by_contra! hconst
  have hp : γ 0 = p := hγ.base_eq
  subst hp
  have hvel : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Icc 0 T) 0 = v :=
    eq_of_heq hγ.velocity_heq
  subst hvel
  -- A constant curve has the derivative `0`.
  have h0 := (hasMFDerivWithinAt_const (I := 𝓘(ℝ)) (I' := 𝓡∂ (n + 1)) (γ 0) (Icc 0 T) 0).congr_mono
    hconst rfl subset_rfl
  have h := (hγ.isGeodesicCurveOn.uniqueDiffOn 0 hγ.zero_mem).uniqueMDiffWithinAt.eq
    (Manifold.hasMFDerivWithinAt_curveVelocityWithin
      (hγ.isGeodesicCurveOn.mdifferentiableOn 0 hγ.zero_mem)) h0
  exact hv ((one_smul ℝ _).symm.trans (DFunLike.congr_fun h (1 : ℝ)))

end TauCeti

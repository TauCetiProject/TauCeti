/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Boundary.Convexity.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Geodesic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule

/-!
# Second-order contact of geodesics with the boundary

Let `M` be a Riemannian manifold with boundary modelled on the half-space `𝓡∂ (n + 1)` and let
`q ∈ ∂M`. Along a curve `γ` of `(M, g)` through `q = γ(t₀)` and a boundary defining function `ρ`
near `q`:

* `(ρ ∘ γ)'(t₀) = |dρ_q| ⟨ν_in(q), γ'(t₀)⟩`
  (`TauCeti.IsBoundaryDefiningFunctionOn.derivWithin_comp_curve_eq`), which vanishes when
  `γ'(t₀) ∈ T_q∂M`;
* if `γ` is a geodesic of `(M, g)`, then `(ρ ∘ γ)''(t₀) = Hess ρ(γ'(t₀), γ'(t₀))`; in particular,
  if `γ'(t₀) = dι u ∈ T_q∂M`, then `(ρ ∘ γ)''(t₀) = -|dρ_q| II_q(u, u)`
  (`TauCeti.IsBoundaryDefiningFunctionOn.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom`).

Applied to the normal coordinate `x⁰ ≥ 0` of a half-space chart around `q`, this yields the
intrinsic boundary theorems for every `(M, g)` of class `C²` with a `C¹` metric, without any
Hausdorff or countability hypotheses:

* **Tangent geodesics leave:** if `∂M` is strictly convex at `q` and `0 ≠ v ∈ T_q∂M`, no geodesic
  of `(M, g)` on `[0, ε)` starts at `q` with velocity `v`
  (`TauCeti.not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt`);
* **No interior tangency:** if `∂M` is strictly convex, every nonconstant geodesic `γ : [a, b] → M`
  has `γ(t) ∈ int M` for all `t ∈ (a, b)` (`TauCeti.mem_interior_of_isGeodesicCurveOn`).

Ambient geodesic contact theorems for local Riemannian isometries and regular sublevels are in
`TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Geodesic`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemmas 3.1.12 and 3.1.13.
-/

public section

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

/-! ### 1D calculus helper -/

/-- If `g : ℝ → ℝ` vanishes at `t₀`, is differentiable on `[t₀, t₀ + ε)` near `t₀`, has
right derivative `0` at `t₀`, and its right derivative has negative right derivative at `t₀`, then
`g` is strictly negative on `(t₀, t₀ + δ]` for some `0 < δ < ε`. -/
private theorem eventually_Ioc_neg_of_hasDerivWithinAt {g : ℝ → ℝ} {t₀ ε d'' : ℝ} (hε : 0 < ε)
    (hg0 : g t₀ = 0)
    (hgdiff : ∀ᶠ t in 𝓝[Ico t₀ (t₀ + ε)] t₀, DifferentiableWithinAt ℝ g (Ico t₀ (t₀ + ε)) t)
    (hg'0 : derivWithin g (Ico t₀ (t₀ + ε)) t₀ = 0)
    (hg'' : HasDerivWithinAt (derivWithin g (Ico t₀ (t₀ + ε))) d'' (Ico t₀ (t₀ + ε)) t₀)
    (hd'' : d'' < 0) :
    ∃ δ ∈ Ioo 0 ε, ∀ t ∈ Ioc t₀ (t₀ + δ), g t < 0 := by
  let s : Set ℝ := Ico t₀ (t₀ + ε)
  have hslope : ∀ᶠ t in 𝓝[s \ {t₀}] t₀, slope (derivWithin g s) t₀ t < 0 :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hg'').eventually (Iio_mem_nhds hd'')
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp hgdiff
  let δ : ℝ := min (ε / 2) (min (r₁ / 2) (r₂ / 2))
  have hδpos : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hr₁) (half_pos hr₂))
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδr₁ : δ < r₁ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₁))
  have hδr₂ : δ < r₂ := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₂))
  have hs_sub : Icc t₀ (t₀ + δ) ⊆ s := Icc_subset_Ico_right (by linarith)
  have hcont : ContinuousOn g (Icc t₀ (t₀ + δ)) := fun t ht ↦ by
    have hdist : dist t t₀ < r₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_iff_le_add'.mpr ht.2).trans_lt hδr₂
    exact (hball₂ ⟨hdist, hs_sub ht⟩).continuousWithinAt.mono hs_sub
  have hderiv : ∀ t ∈ interior (Icc t₀ (t₀ + δ)),
      HasDerivWithinAt g (derivWithin g s t) (interior (Icc t₀ (t₀ + δ))) t := fun t ht ↦ by
    rw [interior_Icc] at ht ⊢
    have hdist : dist t t₀ < r₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      exact (sub_lt_iff_lt_add'.mpr ht.2).trans hδr₂
    exact ((hball₂ ⟨hdist, hs_sub (Ioo_subset_Icc_self ht)⟩).hasDerivWithinAt).mono
      (Ioo_subset_Icc_self.trans hs_sub)
  have hneg : ∀ t ∈ interior (Icc t₀ (t₀ + δ)), derivWithin g s t < 0 := fun t ht ↦ by
    rw [interior_Icc] at ht
    have hdist : dist t t₀ < r₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
      exact (sub_lt_iff_lt_add'.mpr ht.2).trans hδr₁
    have hsl : slope (derivWithin g s) t₀ t < 0 :=
      hball₁ ⟨hdist, hs_sub (Ioo_subset_Icc_self ht), ne_of_gt ht.1⟩
    rw [slope_def_field, hg'0, sub_zero] at hsl
    exact (div_neg_iff.mp hsl).resolve_left (fun h ↦ by linarith [ht.1, h.2]) |>.1
  have hanti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t₀ (t₀ + δ)) hcont hderiv hneg
  exact ⟨δ, ⟨hδpos, hδε⟩, fun t ht ↦
    hg0 ▸ hanti (left_mem_Icc.mpr (le_add_of_nonneg_right hδpos.le)) (Ioc_subset_Icc_self ht) ht.1⟩

/-! ### Boundary defining functions along curves and geodesics in `M` -/

namespace IsBoundaryDefiningFunctionOn

section FirstOrder

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : M → ℝ} {U : Set M}

/-- **First-order contact of a curve with the boundary.** Along a curve `γ` differentiable within
`s` at `t₀` and passing through `q = γ t₀ ∈ U ∩ ∂M`,
`(ρ ∘ γ)'(t₀) = |dρ_q| ⟨ν_in(q), γ'(t₀)⟩`. -/
theorem derivWithin_comp_curve_eq (hρ : IsBoundaryDefiningFunctionOn n ρ U)
    {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U) {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ s t₀) (hq : γ t₀ = q) :
    derivWithin (ρ ∘ γ) s t₀ =
      ‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ *
        ⟪inwardUnitNormal q, hq ▸ Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀⟫_ℝ := by
  have hρd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) ρ (γ t₀) := hq ▸ hρ.mdifferentiableAt hqU
  have hd := Manifold.hasDerivWithinAt_comp_curve hρd
    (Manifold.hasMFDerivWithinAt_curveVelocityWithin hγ)
  rw [hd.derivWithin hs, ← Manifold.inner_mgradient]
  have hinner : ⟪Manifold.mgradient (𝓡∂ (n + 1)) ρ (γ t₀),
        Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀⟫_ℝ =
      ⟪Manifold.mgradient (𝓡∂ (n + 1)) ρ q,
        hq ▸ Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀⟫_ℝ := by
    have H : ∀ {x y : M} (hxy : x = y) (w : TangentSpace (𝓡∂ (n + 1)) x),
        ⟪Manifold.mgradient (𝓡∂ (n + 1)) ρ x, w⟫_ℝ =
          ⟪Manifold.mgradient (𝓡∂ (n + 1)) ρ y, hxy ▸ w⟫_ℝ := by
      intro x y hxy w
      subst hxy
      rfl
    exact H hq _
  rw [hinner, hρ.mgradient_eq_norm_smul_inwardUnitNormal hqU, real_inner_smul_left]

/-- All-time / open-domain version of `derivWithin_comp_curve_eq`. -/
theorem deriv_comp_curve_eq (hρ : IsBoundaryDefiningFunctionOn n ρ U)
    {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U) {γ : ℝ → M} {t₀ : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ t₀) (hq : γ t₀ = q) :
    deriv (ρ ∘ γ) t₀ =
      ‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ *
        ⟪inwardUnitNormal q, hq ▸ Manifold.curveVelocity (𝓡∂ (n + 1)) γ t₀⟫_ℝ := by
  simpa only [derivWithin_univ, Manifold.curveVelocityWithin_univ] using
    hρ.derivWithin_comp_curve_eq hqU uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt hq

/-- If a curve `γ` passes through `q = γ t₀ ∈ U ∩ ∂M` with within-set velocity tangent to `∂M`,
then `(ρ ∘ γ)'(t₀) = 0`. -/
theorem derivWithin_comp_curve_eq_zero (hρ : IsBoundaryDefiningFunctionOn n ρ U)
    {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U) {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ s t₀) (hq : γ t₀ = q)
    (hv : (hq ▸ Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀) ∈ boundaryTangentSpace q) :
    derivWithin (ρ ∘ γ) s t₀ = 0 := by
  rw [hρ.derivWithin_comp_curve_eq hqU hs hγ hq,
    inner_inwardUnitNormal_of_mem_boundaryTangentSpace hv, mul_zero]

end FirstOrder

section SecondOrder

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  {ρ : M → ℝ} {U : Set M}

/-- Along a geodesic of `(M, g)` through a point of `U`, the first within-derivative of `ρ ∘ γ`
has within-derivative `Hess ρ(γ', γ')`. -/
theorem hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s) (ht₀ : t₀ ∈ s) (hqU : γ t₀ ∈ U) :
    HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
      (Manifold.hessian (𝓡∂ (n + 1)) ρ (γ t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀)) s t₀ :=
  hγ.hasDerivWithinAt_derivWithin_comp ht₀
    (((hρ.contMDiffOn _ hqU).contMDiffAt (hρ.isOpen.mem_nhds hqU)).of_le (by simp))

/-- Along a geodesic of `(M, g)` through `q = γ t₀ ∈ U ∩ ∂M` with velocity `dι u ∈ T_q∂M`,
`(ρ ∘ γ)''(t₀) = -|dρ_q| II_q(u, u)`. -/
theorem hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn_of_tangent
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s) (ht₀ : t₀ ∈ s) (hq : γ t₀ = q)
    (hv : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀ =
      hq ▸ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u) :
    HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
      (-‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ * boundarySecondFundamentalForm q u u) s t₀ := by
  have hd := hρ.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn hγ ht₀ (hq ▸ hqU)
  have hHess_eq : Manifold.hessian (𝓡∂ (n + 1)) ρ (γ t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀) =
      Manifold.hessian (𝓡∂ (n + 1)) ρ q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u) := by
    rw [hv]
    have H : ∀ {x y : M} (hxy : x = y) (w : TangentSpace (𝓡∂ (n + 1)) y),
        Manifold.hessian (𝓡∂ (n + 1)) ρ x (hxy ▸ w) (hxy ▸ w) =
          Manifold.hessian (𝓡∂ (n + 1)) ρ y w w := by
      intro x y hxy w
      subst hxy
      rfl
    exact H hq _
  rw [hHess_eq] at hd
  have hnorm : ‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ ≠ 0 := (hρ.norm_mvfderiv_pos hqU q.property).ne'
  have hII := hρ.boundarySecondFundamentalForm_apply hqU u u
  have hHess : Manifold.hessian (𝓡∂ (n + 1)) ρ q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u) =
      -‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ * boundarySecondFundamentalForm q u u := by
    rw [hII]
    field_simp
  rwa [hHess] at hd

/-- Along a geodesic of `(M, g)` starting at `q ∈ U ∩ ∂M` with initial velocity `dι u ∈ T_q∂M`,
`(ρ ∘ γ)''(0) = -|dρ_q| II_q(u, u)`. -/
theorem hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → M} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) :
    HasDerivWithinAt (derivWithin (ρ ∘ γ) s)
      (-‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ * boundarySecondFundamentalForm q u u) s 0 := by
  have hγ0 : γ 0 = q := hγ.base_eq
  have hvel : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s 0 =
      hγ0 ▸ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u := by
    apply eq_of_heq
    refine hγ.velocity_heq.trans ?_
    generalize (q : M) = p at hγ0 ⊢
    cases hγ0
    exact HEq.rfl
  exact hρ.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOn_of_tangent hqU hγ.isGeodesicCurveOn
    hγ.zero_mem hγ0 hvel

/-- Second-derivative form of
`IsBoundaryDefiningFunctionOn.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom`. -/
theorem derivWithin_derivWithin_comp_isGeodesicCurveOnFrom
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} {γ : ℝ → M} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s q
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) :
    derivWithin (derivWithin (ρ ∘ γ) s) s 0 =
      -‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ * boundarySecondFundamentalForm q u u :=
  (hρ.hasDerivWithinAt_derivWithin_comp_isGeodesicCurveOnFrom hqU hγ).derivWithin
    (hγ.isGeodesicCurveOn.uniqueDiffOn 0 hγ.zero_mem)

end SecondOrder

end IsBoundaryDefiningFunctionOn

/-! ### Tangent geodesics leave and no interior tangency in `M` -/

/-- Extends constancy of a continuous curve from `interior s` to `s` when `s` is convex with
nonempty interior, using chart injectivity rather than `T2Space M`. -/
private theorem eq_of_eqOn_interior_isConvex {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [ChartedSpace H M] {γ : ℝ → M} {s : Set ℝ} (hconv_s : Convex ℝ s)
    (hcont : ContinuousOn γ s) {t : ℝ} (ht : t ∈ interior s)
    (hconst_int : ∀ r ∈ interior s, γ r = γ t) {z : ℝ} (hz : z ∈ s) :
    γ z = γ t := by
  have hclos : s ⊆ closure (interior s) := by
    rw [hconv_s.closure_interior_eq_closure_of_nonempty_interior ⟨t, ht⟩]
    exact subset_closure
  let e := extChartAt I (γ z)
  have he_open : IsOpen e.source := isOpen_extChartAt_source (γ z)
  have hz_nebot : (𝓝[interior s] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclos hz)
  have hsub_nhds : 𝓝[interior s] z ≤ 𝓝[s] z := nhdsWithin_mono z interior_subset
  have hcont_z : ContinuousWithinAt γ s z := hcont z hz
  have hpre_e : γ ⁻¹' e.source ∈ 𝓝[interior s] z :=
    hsub_nhds (hcont_z.preimage_mem_nhdsWithin (he_open.mem_nhds (mem_extChartAt_source _)))
  have hev_eq : ∀ᶠ r in 𝓝[interior s] z, γ r = γ t := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hconst_int r hr
  obtain ⟨w, hw_e, hw_eq⟩ := (Filter.Eventually.and hpre_e hev_eq).exists
  have hγt_e : γ t ∈ e.source := hw_eq ▸ hw_e
  have htend : Tendsto (e ∘ γ) (𝓝[interior s] z) (𝓝 (e (γ z))) :=
    ((continuousAt_extChartAt (γ z)).tendsto.comp hcont_z).mono_left hsub_nhds
  have htend_const : Tendsto (fun _ : ℝ ↦ e (γ t)) (𝓝[interior s] z) (𝓝 (e (γ z))) :=
    htend.congr' (hev_eq.mono fun r hr ↦ by simp [hr])
  exact (e.injOn hγt_e (mem_extChartAt_source (γ z))
    (tendsto_nhds_unique tendsto_const_nhds htend_const)).symm

section Intrinsic

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- First-order vanishing of the normal chart coordinate along a curve tangent to `∂M`. -/
private theorem derivWithin_normal_chartAt_eq_zero {q : (𝓡∂ (n + 1)).boundary M}
    {v : boundaryTangentSpace q} {γ : ℝ → M} {s : Set ℝ} {t₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t₀)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ s t₀) (hγ0 : γ t₀ = q)
    (hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀ =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M)))
    (hcd : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ)
      (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) (γ t₀)) :
    derivWithin ((fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) ∘ γ) s t₀ =
      0 := by
  let f : M → ℝ := fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0
  have hcomp := Manifold.hasDerivWithinAt_comp_curve hcd
    (Manifold.hasMFDerivWithinAt_curveVelocityWithin hγ)
  rw [hcomp.derivWithin hs]
  have hmvf : mvfderiv (𝓡∂ (n + 1)) f (γ t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀) =
      mvfderiv (𝓡∂ (n + 1)) f q (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
    rw [hv0]
    have H : ∀ {x y : M} (hxy : x = y) (w : TangentSpace (𝓡∂ (n + 1)) y),
        mvfderiv (𝓡∂ (n + 1)) f x (hxy ▸ w) = mvfderiv (𝓡∂ (n + 1)) f y w := by
      intro x y hxy w
      subst hxy
      rfl
    exact H hγ0 _
  rw [hmvf]
  have hqU : (q : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).source :=
    mem_chart_source _ _
  have hneg := mvfderiv_neg_chartAt_normal_apply hqU (v : TangentSpace (𝓡∂ (n + 1)) (q : M))
  have hmem := (mem_boundaryTangentSpace_iff_tangentCoordChange
    (by rwa [extChartAt_source]) _).mp v.property
  rw [hmem, neg_zero] at hneg
  have hfeq : f = -(fun z ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) z).val 0) := by
    ext y; simp [f]
  have hm1 := congrArg (fun L ↦ L (v : TangentSpace (𝓡∂ (n + 1)) (q : M)))
    (mvfderiv_neg (I := 𝓡∂ (n + 1))
      (g := fun z ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) z).val 0) (x := (q : M)))
  simp only [neg_apply, hneg, neg_zero] at hm1
  simpa [← hfeq] using hm1

/-- Negativity of the Hessian of the normal chart coordinate at a strictly convex boundary point in
a nonzero tangent direction. -/
private theorem hessian_normal_chartAt_lt_zero {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : boundaryTangentSpace q} (hv : v ≠ 0) {γ : ℝ → M} {s : Set ℝ}
    {t₀ : ℝ} (hγ0 : γ t₀ = q)
    (hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀ =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M))) :
    Manifold.hessian (𝓡∂ (n + 1))
      (fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) (γ t₀)
      (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀)
      (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀) < 0 := by
  let f : M → ℝ := fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0
  let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q := (boundaryTangentEquiv q).symm v
  have hu : u ≠ 0 := fun hu0 ↦ hv <| by
    have := congrArg (boundaryTangentEquiv q) hu0
    simpa [u] using this
  have huv : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u =
      (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
    rw [← coe_boundaryTangentEquiv_apply]
    exact congrArg Subtype.val ((boundaryTangentEquiv q).apply_symm_apply v)
  have hH : Manifold.hessian (𝓡∂ (n + 1)) f (γ t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀)
        (Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀) =
      Manifold.hessian (𝓡∂ (n + 1)) f q
        (v : TangentSpace (𝓡∂ (n + 1)) (q : M))
        (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
    rw [hv0]
    have H : ∀ {x y : M} (hxy : x = y) (w : TangentSpace (𝓡∂ (n + 1)) y),
        Manifold.hessian (𝓡∂ (n + 1)) f x (hxy ▸ w) (hxy ▸ w) =
          Manifold.hessian (𝓡∂ (n + 1)) f y w w := by
      intro x y hxy w
      subst hxy
      rfl
    exact H hγ0 _
  have hqU : (q : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).source :=
    mem_chart_source _ _
  have hsub := Manifold.hessian_const_sub (I := 𝓡∂ (n + 1)) 0
    (contMDiffAt_neg_chartAt_normal hqU) (v : TangentSpace (𝓡∂ (n + 1)) (q : M))
    (v : TangentSpace (𝓡∂ (n + 1)) (q : M))
  rw [hH, show Manifold.hessian (𝓡∂ (n + 1)) f q
      (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) =
      -Manifold.hessian (𝓡∂ (n + 1))
        (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u) by
      rw [huv]; simpa [f] using hsub,
    neg_lt_zero]
  have hII := boundarySecondFundamentalForm_apply q u u
  have hII_pos : 0 < boundarySecondFundamentalForm q u u := (isStrictlyConvexAt_iff.1 hq) u hu
  have hgrad_pos : 0 < ‖Manifold.mgradient (𝓡∂ (n + 1))
      (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) q‖ :=
    norm_pos_iff.mpr (mgradient_neg_chartAt_normal_ne_zero q.property hqU)
  rw [hII] at hII_pos
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hgrad_pos)).mp hII_pos

omit [IsManifold (𝓡∂ (n + 1)) 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- A curve with empty parameter set has zero velocity, contradicting nonzero boundary speed. -/
private theorem false_of_curveVelocityWithin_empty {q : (𝓡∂ (n + 1)).boundary M}
    {v : boundaryTangentSpace q} (hv : v ≠ 0) {γ : ℝ → M} {t₀ : ℝ} (hγ0 : γ t₀ = q)
    (hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ ∅ t₀ =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M))) : False := by
  have hzero : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ ∅ t₀ = 0 := by
    rw [Manifold.curveVelocityWithin_apply]
    have hmf : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ ∅ t₀ = 0 := by
      rw [mfderivWithin]
      split_ifs
      · simp only [preimage_empty, empty_inter]
        rw [fderivWithin_zero_of_notMem_closure (by simp)]
        rfl
      · rfl
    rw [hmf]
    rfl
  rw [hzero] at hv0
  apply hv
  apply Subtype.ext
  have H : ∀ {x y : M} (hxy : x = y) (w : TangentSpace (𝓡∂ (n + 1)) y),
      (0 : TangentSpace (𝓡∂ (n + 1)) x) = hxy ▸ w → w = 0 := by
    intro x y hxy w hw; subst hxy; exact hw.symm
  exact H hγ0 _ hv0

/-- Core normal-coordinate obstruction: no geodesic of `(M, g)` on `[t₀, t₀ + ε)` passes through
a strictly convex boundary point `q` at `t₀` with nonzero tangent velocity `v`. Holds without
`T2Space` or `SecondCountableTopology`. -/
theorem not_isGeodesicCurveOn_Ico_of_isStrictlyConvexAt {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : boundaryTangentSpace q} (hv : v ≠ 0) {t₀ ε : ℝ}
    {γ : ℝ → M} (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε)))
    (hγ0 : γ t₀ = q)
    (hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε)) t₀ =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M))) :
    False := by
  rcases le_or_gt ε 0 with hε | hε
  · have hemp : Ico t₀ (t₀ + ε) = ∅ := Ico_eq_empty_of_le (by linarith)
    exact false_of_curveVelocityWithin_empty hv hγ0 (hemp ▸ hv0)
  · let U := (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).source
    have hUopen : IsOpen U := (chartAt (EuclideanHalfSpace (n + 1)) (q : M)).open_source
    have hqU : (q : M) ∈ U := mem_chart_source _ _
    have ht₀ : t₀ ∈ Ico t₀ (t₀ + ε) := left_mem_Ico.mpr (lt_add_of_pos_right t₀ hε)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hγ.continuousOn t₀ ht₀).preimage_mem_nhdsWithin (hUopen.mem_nhds (hγ0.symm ▸ hqU)))
    let ε' : ℝ := min ε r
    have hε'pos : 0 < ε' := lt_min hε hr
    have hIco_sub : Ico t₀ (t₀ + ε') ⊆ Ico t₀ (t₀ + ε) :=
      Ico_subset_Ico_right (add_le_add_right (min_le_left ε r) t₀)
    have hγ' : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε')) :=
      hγ.mono (uniqueDiffOn_Ico (a := t₀) (t₀ + ε')) hIco_sub
    have ht₀' : t₀ ∈ Ico t₀ (t₀ + ε') := left_mem_Ico.mpr (lt_add_of_pos_right t₀ hε'pos)
    have hmaps : MapsTo γ (Ico t₀ (t₀ + ε')) U := fun t ht ↦ hball ⟨Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_lt_iff_lt_add'.mpr ht.2).trans_le (min_le_right ε r), hIco_sub ht⟩
    have hv0' : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ico t₀ (t₀ + ε')) t₀ =
        hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
      rw [Manifold.curveVelocityWithin_subset hIco_sub
        (uniqueDiffOn_Ico (a := t₀) (t₀ + ε') t₀ ht₀') (hγ.mdifferentiableOn t₀ ht₀)]
      exact hv0
    let f : M → ℝ := fun y ↦ (chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0
    have hf_at : ∀ y ∈ U, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f y := fun y hy ↦
      contMDiffAt_normal (IsManifold.chart_mem_maximalAtlas (q : M)) hy
    have hf0 : f (γ t₀) = 0 := by
      rw [hγ0]
      exact (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (mem_chart_source _ _)).1
        q.property
    have hgdiff : ∀ᶠ t in 𝓝[Ico t₀ (t₀ + ε')] t₀,
        DifferentiableWithinAt ℝ (f ∘ γ) (Ico t₀ (t₀ + ε')) t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hf_at (γ t) (hmaps ht)).mdifferentiableAt two_ne_zero
        |>.comp_mdifferentiableWithinAt t (hγ'.mdifferentiableOn t ht)).differentiableWithinAt
    have hg'0 := derivWithin_normal_chartAt_eq_zero
      (uniqueDiffOn_Ico (a := t₀) (t₀ + ε') t₀ ht₀') (hγ'.mdifferentiableOn t₀ ht₀') hγ0 hv0'
      ((hf_at (γ t₀) (hmaps ht₀')).mdifferentiableAt two_ne_zero)
    have hg'' := hγ'.hasDerivWithinAt_derivWithin_comp ht₀' (hf_at (γ t₀) (hmaps ht₀'))
    obtain ⟨δ, hδ, hneg⟩ := eventually_Ioc_neg_of_hasDerivWithinAt hε'pos hf0 hgdiff hg'0 hg''
      (hessian_normal_chartAt_lt_zero hq hv hγ0 hv0')
    have hnonneg : 0 ≤ f (γ (t₀ + δ)) :=
      (chartAt (EuclideanHalfSpace (n + 1)) (q : M) (γ (t₀ + δ))).property
    exact hnonneg.not_gt (hneg (t₀ + δ) ⟨lt_add_of_pos_right t₀ hδ.1, le_rfl⟩)

/-- **Tangent geodesics leave a strictly convex boundary.** If `∂M` is strictly convex at `q`, no
geodesic of `(M, g)` on `[0, ε)` starts at `q` with a nonzero velocity tangent to `∂M`. Holds
without Hausdorff or countability hypotheses. -/
theorem not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : boundaryTangentSpace q} (hv : v ≠ 0) {ε : ℝ} :
    ¬ ∃ γ : ℝ → M,
      Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ (Ico 0 ε) q
        (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
  rintro ⟨γ, hγ⟩
  have hγ0 : γ 0 = q := hγ.base_eq
  have hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ico 0 ε) 0 =
      hγ0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
    apply eq_of_heq
    refine hγ.velocity_heq.trans ?_
    generalize (q : M) = p at hγ0 ⊢
    cases hγ0
    exact HEq.rfl
  exact not_isGeodesicCurveOn_Ico_of_isStrictlyConvexAt hq hv
    (by simpa only [zero_add] using hγ.isGeodesicCurveOn) hγ0 (by simpa only [zero_add] using hv0)

/-- Backward-in-time version of `not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt`: no
geodesic of `(M, g)` on `(-ε, 0]` ends at `q` with a nonzero velocity tangent to `∂M`. -/
theorem not_exists_isGeodesicCurveOn_Ioc_of_isStrictlyConvexAt {q : (𝓡∂ (n + 1)).boundary M}
    (hq : IsStrictlyConvexAt q) {v : boundaryTangentSpace q} (hv : v ≠ 0) {ε : ℝ} :
    ¬ ∃ γ : ℝ → M, Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ioc (-ε) 0) ∧
      ∃ h0 : γ 0 = q,
        Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ioc (-ε) 0) 0 =
          h0 ▸ (v : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
  rintro ⟨γ, hγ, h0, hv0⟩
  rcases le_or_gt ε 0 with hε | hε
  · have hemp : Ioc (-ε) 0 = ∅ := Ioc_eq_empty_of_le (by linarith)
    exact false_of_curveVelocityWithin_empty hv h0 (hemp ▸ hv0)
  · have hmaps : MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + 0) (Ico 0 ε) (Ioc (-ε) 0) := fun t ht ↦ by
      refine ⟨?_, ?_⟩ <;> linarith [ht.1, ht.2]
    have hγrev := hγ.comp_affine (-1) 0 (uniqueDiffOn_Ico (a := 0) ε) hmaps
    have h0rev : (γ ∘ fun t : ℝ ↦ (-1 : ℝ) * t + 0) 0 = q := by simpa using h0
    have hvrev : Manifold.curveVelocityWithin (𝓡∂ (n + 1))
        (γ ∘ fun t : ℝ ↦ (-1 : ℝ) * t + 0) (Ico 0 ε) 0 =
        h0rev ▸ ((-v : boundaryTangentSpace q) : TangentSpace (𝓡∂ (n + 1)) (q : M)) := by
      have hd : HasDerivWithinAt (fun t : ℝ ↦ (-1 : ℝ) * t + 0) (-1) (Ico 0 ε) 0 :=
        ((hasDerivAt_const_mul (-1 : ℝ)).add_const 0).hasDerivWithinAt
      have hcv := Manifold.curveVelocityWithin_comp hd hmaps
        (hγ.mdifferentiableOn _ (by simpa using right_mem_Ioc.mpr (neg_lt_zero.mpr hε)))
        (uniqueDiffOn_Ico (a := 0) ε 0 (left_mem_Ico.mpr hε))
      apply eq_of_heq
      have h1 : HEq (Manifold.curveVelocityWithin (𝓡∂ (n + 1))
            (γ ∘ fun t : ℝ ↦ (-1 : ℝ) * t + 0) (Ico 0 ε) 0)
          (-(Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ioc (-ε) 0) 0)) := by
        rw [hcv, neg_one_smul]
        have H1 : ∀ a b : ℝ, a = b →
            HEq (-(Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ioc (-ε) 0) a))
              (-(Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ (Ioc (-ε) 0) b)) := by
          intro a b hab
          subst hab
          exact HEq.rfl
        exact H1 _ _ (by norm_num)
      refine h1.trans ?_
      rw [hv0]
      have H2 : ∀ {x₁ x₂ y : M} (h₁ : x₁ = y) (h₂ : x₂ = y) (w : TangentSpace (𝓡∂ (n + 1)) y),
          HEq (-(h₁ ▸ w)) (h₂ ▸ (-w)) := by
        intro x₁ x₂ y h₁ h₂ w
        subst h₁
        subst h₂
        exact HEq.rfl
      exact H2 h0 h0rev _
    exact not_isGeodesicCurveOn_Ico_of_isStrictlyConvexAt hq (neg_ne_zero.mpr hv)
      (by simpa only [zero_add] using hγrev) h0rev (by simpa only [zero_add] using hvrev)

/-- At an interior time where a geodesic meets a strictly convex boundary, its velocity must vanish
(otherwise its forward piece would leave `M`). -/
private theorem curveVelocity_eq_zero_of_mem_boundary_of_isStrictlyConvexAt
    {γ : ℝ → M} {s : Set ℝ} (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s)
    {t : ℝ} (ht : t ∈ interior s) (htb : γ t ∈ (𝓡∂ (n + 1)).boundary M)
    (hq : IsStrictlyConvexAt ⟨γ t, htb⟩) :
    Manifold.curveVelocity (𝓡∂ (n + 1)) γ t = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht)
  have hIoo_sub : Ioo (t - ε) (t + ε) ⊆ s := fun r hr ↦
    hball (Metric.mem_ball.mpr (abs_sub_lt_iff.mpr ⟨by linarith [hr.2], by linarith [hr.1]⟩))
  have hγ_Ioo : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Ioo (t - ε) (t + ε)) :=
    hγ.mono (uniqueDiffOn_Ioo _ _) hIoo_sub
  have ht_Ioo : t ∈ Ioo (t - ε) (t + ε) := ⟨sub_lt_self t hε, lt_add_of_pos_right t hε⟩
  have hfrom := hγ_Ioo.isGeodesicCurveOnFrom_comp_add_const ht_Ioo
  have hIco_sub : Ico 0 ε ⊆ Ioo (t - ε - t) (t + ε - t) := fun r hr ↦ by
    refine ⟨?_, ?_⟩ <;> linarith [hr.1, hr.2]
  have hfrom_Ico := hfrom.mono (uniqueDiffOn_Ico (a := 0) ε) hIco_sub (left_mem_Ico.mpr hε)
  by_contra hvne
  let q : (𝓡∂ (n + 1)).boundary M := ⟨γ t, htb⟩
  have hvmem : Manifold.curveVelocity (𝓡∂ (n + 1)) γ t ∈ boundaryTangentSpace q :=
    curveVelocity_mem_boundaryTangentSpace γ htb
  let v : boundaryTangentSpace q := ⟨Manifold.curveVelocity (𝓡∂ (n + 1)) γ t, hvmem⟩
  have hv_ne : v ≠ 0 := fun h ↦ hvne (congrArg Subtype.val h)
  exact not_exists_isGeodesicCurveOnFrom_of_isStrictlyConvexAt hq hv_ne ⟨_, hfrom_Ico⟩

/-- **No interior tangency (nonzero-speed form).** If `∂M` is strictly convex, a geodesic on a
preconnected parameter set `s` with nonzero velocity at some point of `s` lies in `int M` at every
point of `interior s`. Holds without Hausdorff or countability hypotheses. -/
theorem IsStrictlyConvexBoundary.mem_interior_of_curveVelocityWithin_ne_zero
    (hconv : IsStrictlyConvexBoundary n M) {γ : ℝ → M} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s) (hs : IsPreconnected s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (hv : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀ ≠ 0)
    (ht : t ∈ interior s) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint (γ t) with hi | hb
  · exact hi
  · exfalso
    have hvel0 : Manifold.curveVelocity (𝓡∂ (n + 1)) γ t = 0 :=
      curveVelocity_eq_zero_of_mem_boundary_of_isStrictlyConvexAt hγ ht hb
        (isStrictlyConvexBoundary_iff.1 hconv ⟨γ t, hb⟩)
    have hvelw0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t = 0 := by
      rw [Manifold.curveVelocityWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)]
      exact hvel0
    have hnorm : ‖Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s t₀‖ = 0 := by
      rw [hγ.norm_curveVelocityWithin_eq hs ht₀ (interior_subset ht), hvelw0, norm_zero]
    exact hv (norm_eq_zero.mp hnorm)

/-- **No interior tangency (preconnected form).** If `∂M` is strictly convex, a nonconstant
geodesic of `(M, g)` on a preconnected parameter set `s` lies in `int M` at every time in
`interior s`. Holds without Hausdorff or countability hypotheses. -/
theorem IsStrictlyConvexBoundary.mem_interior_of_isGeodesicCurveOn
    (hconv : IsStrictlyConvexBoundary n M) {γ : ℝ → M} {s : Set ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ s) (hs : IsPreconnected s)
    (hnc : ∃ r₁ ∈ s, ∃ r₂ ∈ s, γ r₁ ≠ γ r₂) {t : ℝ} (ht : t ∈ interior s) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  rcases (𝓡∂ (n + 1)).isInteriorPoint_or_isBoundaryPoint (γ t) with hi | hb
  · exact hi
  · exfalso
    have hvel0 : ∀ r ∈ s, Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s r = 0 := by
      intro r hr
      by_contra hne
      have hint := hconv.mem_interior_of_curveVelocityWithin_ne_zero hγ hs hr hne ht
      exact (𝓡∂ (n + 1)).disjoint_interior_boundary.notMem_of_mem_left hint hb
    have hmf0 : ∀ r ∈ interior s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (n + 1)) γ r = 0 := fun r hr ↦ by
      have hvw := hvel0 r (interior_subset hr)
      rw [Manifold.curveVelocityWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hr),
        Manifold.curveVelocity_apply] at hvw
      exact ContinuousLinearMap.ext_ring hvw
    have hconst_int : ∀ r ∈ interior s, γ r = γ t := fun r hr ↦
      (hγ.mdifferentiableOn.mono interior_subset).apply_eq_of_mfderiv_eq_zero
        isOpen_interior hs.convex.interior.isPreconnected hmf0 hr ht
    obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := hnc
    exact hne
      ((eq_of_eqOn_interior_isConvex (𝓡∂ (n + 1)) hs.convex hγ.continuousOn ht hconst_int hr₁).trans
        (eq_of_eqOn_interior_isConvex (𝓡∂ (n + 1)) hs.convex hγ.continuousOn ht hconst_int
          hr₂).symm)

/-- **No interior tangency.** If `∂M` is strictly convex, a nonconstant geodesic of `(M, g)` on
`[a, b]` lies in the interior of `M` at every time strictly between `a` and `b`. Holds without
Hausdorff or countability hypotheses. -/
theorem mem_interior_of_isGeodesicCurveOn (hconv : IsStrictlyConvexBoundary n M)
    {γ : ℝ → M} {a b : ℝ}
    (hγ : Manifold.IsGeodesicCurveOn (𝓡∂ (n + 1)) γ (Icc a b))
    (hnc : ∃ s ∈ Icc a b, γ s ≠ γ a) {t : ℝ} (ht : t ∈ Ioo a b) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  obtain ⟨r, hr, hne⟩ := hnc
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.le.trans ht.2.le)
  exact hconv.mem_interior_of_isGeodesicCurveOn hγ isPreconnected_Icc ⟨r, hr, a, ha, hne⟩
    (interior_Icc (a := a) (b := b) ▸ ht)

/-- **No interior tangency for geodesics starting at the boundary with nonzero velocity.** If `∂M`
is strictly convex, a geodesic of `(M, g)` on a preconnected parameter set `s` starting at `p`
with nonzero initial velocity lies in `int M` at every time in `interior s`. -/
theorem IsStrictlyConvexBoundary.mem_interior_of_isGeodesicCurveOnFrom
    (hconv : IsStrictlyConvexBoundary n M) {γ : ℝ → M} {s : Set ℝ}
    {p : M} {v : TangentSpace (𝓡∂ (n + 1)) p}
    (hγ : Manifold.IsGeodesicCurveOnFrom (𝓡∂ (n + 1)) γ s p v)
    (hs : IsPreconnected s) (hv : v ≠ 0) {t : ℝ} (ht : t ∈ interior s) :
    γ t ∈ (𝓡∂ (n + 1)).interior M := by
  have hv0 : Manifold.curveVelocityWithin (𝓡∂ (n + 1)) γ s 0 ≠ 0 := by
    intro h0
    apply hv
    exact hγ.velocity_eq.symm.trans (by rw [h0]; rfl)
  exact hconv.mem_interior_of_curveVelocityWithin_ne_zero hγ.isGeodesicCurveOn hs hγ.zero_mem
    hv0 ht

end Intrinsic

end TauCeti

end

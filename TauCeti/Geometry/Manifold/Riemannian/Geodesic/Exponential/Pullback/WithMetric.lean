/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Pullback.Extension
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic

/-!
# Normal coordinates on the copy with the exponential pullback metric

Where a smooth Riemannian metric agrees with the exponential pullback, the original
exponential is a local isometry. The center of the copied domain has an exponential
map given by the radial identification, furnishing a normal ball.

## Main results

* `isLocalRiemannianIsometry_exp_withMetric`: the original exponential on the metric copy.
* `mem_expDomain_and_riemannianExp_withMetric_eq`: the copy's exponential at zero is radial.
* `isNormalDomain_exp_withMetric_ball` and `mem_withMetric_ball_iff`: the agreeing ball is a
  normal domain, and the copy's intrinsic ball agrees with the original tangent ball.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Filter Function Manifold Metric Set TopologicalSpace TauCeti.WithMetric
open scoped ContDiff Manifold TauCeti Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable {p : M} {G : ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞
  (TangentSpace I p) (fun x : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) x)}

local notation "J" => 𝓘(ℝ, TangentSpace I p)
local notation "X" => WithMetric G

/-- On an open set where the metric agrees with the exponential pullback, the original
exponential is a local Riemannian isometry from the metric copy. -/
theorem isLocalRiemannianIsometry_exp_withMetric {U : Opens X}
    (hG : ∀ x ∈ U, G.inner (ofWithMetric x) = riemannianExpPullbackMetric I M p (ofWithMetric x)) :
    IsLocalRiemannianIsometry J I
      ((riemannianExp I M p ∘ ofWithMetric) ∘ (Subtype.val : U → X)) := by
  have hdom : ofWithMetric '' (U : Set X) ⊆ expDomain I M p :=
    subset_expDomain_of_eqOn_expPullback p (by rintro _ ⟨x, hx, rfl⟩; exact hG x hx)
  have hsm : ContMDiffOn J I ∞ (riemannianExp I M p ∘ (ofWithMetric : X → TangentSpace I p)) U :=
    ((contMDiffOn_riemannianExp p).of_le (by simp)).comp contMDiff_ofWithMetric.contMDiffOn
      (fun x hx ↦ hdom ⟨x, hx, rfl⟩)
  have hInner (x : X) (hx : x ∈ U) (v w : TangentSpace J x) :
      (WithMetric.metric G).inner x v w =
        inner ℝ (mfderiv J I (riemannianExp I M p ∘ ofWithMetric) x v)
          (mfderiv J I (riemannianExp I M p ∘ ofWithMetric) x w) := by
    rw [WithMetric.metric_inner, hG x hx, mfderiv_comp_ofWithMetric]
    exact riemannianExpPullbackMetric_apply p x.ofWithMetric _ _
  have hIso := (WithMetric.metric G).isLocalRiemannianIsometry_restrict_of_inner_mfderiv_eq U
    (tangentSpaceCastModel I p).toLinearEquiv.finrank_eq hsm hInner
  exact ((WithMetric.metric G).riemannianBundle_restrictOpenTangentSpace_eq U).symm ▸ hIso

private theorem mfderiv_exp_comp_ofWithMetric_zero (v : TangentSpace I p) :
    (mfderiv J I (riemannianExp I M p ∘ ofWithMetric) (toWithMetric G 0) v : E) = v := by
  rw [mfderiv_comp_ofWithMetric]
  -- The copy's tangent model is `TangentSpace I p`; the differential of `ofWithMetric`
  -- sends the underlying vector to that model before the exponential differential acts on it.
  exact (congrArg (mfderiv J I (riemannianExp I M p) 0)
    (mfderiv_ofWithMetric_apply (toWithMetric G 0) v)).trans
    (mfderiv_riemannianExp_apply_zero p v)

private theorem isGeodesicCurveOnFrom_proj_radial {s : Set ℝ} {v : TangentSpace I p}
    {U : Opens X} {γ : ℝ → U}
    (hγ : EqOn ((Subtype.val : U → X) ∘ γ) (fun t : ℝ ↦ toWithMetric G (t • v)) s)
    (hs : s ⊆ geodesicInterval I M p v) (hdiff : UniqueDiffOn ℝ s) (h0 : (0 : ℝ) ∈ s) :
    IsGeodesicCurveOnFrom I
      (((riemannianExp I M p ∘ ofWithMetric) ∘ (Subtype.val : U → X)) ∘ γ) s p v := by
  apply ((isGeodesicCurveOnFrom_maximalGeodesic p v).mono hdiff hs h0).congr
  intro t ht
  exact (congrArg (riemannianExp I M p)
    ((congrArg (ofWithMetric : X → TangentSpace I p) (hγ ht)).trans
      (ofWithMetric_toWithMetric G (t • v)))).trans (riemannianExp_smul p v t)

-- The tangent fiber of the metric copy has a different norm, but its vectors are model vectors.
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem cast_withMetric_zero (w : TangentSpace J (toWithMetric G 0)) :
    tangentSpaceCastModel J (toWithMetric G 0) w = (w : TangentSpace I p) := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem cast_withMetric_zero_symm (v : TangentSpace I p) :
    (tangentSpaceCastModel J (toWithMetric G 0)).symm v =
      (v : TangentSpace J (toWithMetric G 0)) := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem exists_radial_interval {ρ : ℝ} {v : TangentSpace I p} (hv : ‖v‖ < ρ) :
    ∃ b : ℝ, 1 < b ∧ MapsTo (fun t : ℝ ↦ t • v) (Ioo (-b) b) (ball 0 ρ) := by
  obtain ⟨c, hc, hcv⟩ := exists_pos_mul_lt (sub_pos.mpr hv) ‖v‖
  refine ⟨1 + c, lt_add_of_pos_right _ hc, fun t ht ↦ ?_⟩
  have hbr : (1 + c) * ‖v‖ < ρ := by
    simpa [add_mul, mul_comm c] using (by linarith : ‖v‖ + ‖v‖ * c < ρ)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (norm_nonneg _)).trans_lt hbr

/-- Inside the agreeing ball, a vector lies in the exponential domain of the metric copy
at zero and its exponential is the copied vector itself. -/
theorem mem_expDomain_and_riemannianExp_withMetric_eq {ρ : ℝ}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (ball 0 ρ))
    (v : TangentSpace I p) (hv : ‖v‖ < ρ) :
    v ∈ expDomain J X (toWithMetric G 0) ∧
      riemannianExp J X (toWithMetric G 0) v = toWithMetric G v := by
  classical
  let U : Opens X := ⟨ofWithMetric ⁻¹' ball 0 ρ, isOpen_ball.preimage continuous_ofWithMetric⟩
  -- Read membership in the open preimage in the original tangent space.
  have hU (x : X) : x ∈ U ↔ x.ofWithMetric ∈ ball 0 ρ := Iff.rfl
  let o : U := ⟨toWithMetric G 0, (hU _).mpr (by
    rw [ofWithMetric_toWithMetric]; exact mem_ball_self ((norm_nonneg v).trans_lt hv))⟩
  let proj : U → M := (riemannianExp I M p ∘ ofWithMetric) ∘ Subtype.val
  have hπ : IsLocalRiemannianIsometry J I proj :=
    isLocalRiemannianIsometry_exp_withMetric fun x hx ↦ hG ((hU x).mp hx)
  obtain ⟨b, hb, hs⟩ := exists_radial_interval hv
  let s := Ioo (-b) b
  have h0 : (0 : ℝ) ∈ s := ⟨by linarith, by linarith⟩
  have h1 : (1 : ℝ) ∈ s := ⟨by linarith, hb⟩
  have hcurve : ContMDiffOn 𝓘(ℝ) J 2 (fun t : ℝ ↦ toWithMetric G (t • v)) s :=
    (contMDiff_toWithMetric.comp (contMDiff_iff_contDiff.mpr (by fun_prop))).contMDiffOn
  obtain ⟨γ, hγ, hsm⟩ := exists_contMDiffOn_subtypeVal_comp_eqOn U ⟨0, h0⟩ hcurve
    (fun t ht ↦ (hU _).mpr (by
      rw [ofWithMetric_toWithMetric]; exact hs ht))
  have hbase : γ 0 = o := Subtype.ext (by simpa only [comp_apply, o, zero_smul] using hγ h0)
  have hdom := subset_expDomain_of_eqOn_expPullback p hG
  let w := (tangentSpaceCastModel J o).symm v
  have hπo : proj o = p := by simp only [proj, comp_apply, o, riemannianExp_zero]
  have hπw : (mfderiv J I proj o w : E) = (v : TangentSpace I p) := by
    dsimp only [proj]
    rw [mfderiv_comp_subtype_val_apply]
    -- The cast and the differential of the open inclusion preserve the underlying vector.
    exact mfderiv_exp_comp_ofWithMetric_zero (G := G) v
  have hproj : IsGeodesicCurveOnFrom I (proj ∘ γ) s (proj o) (mfderiv J I proj o w) := by
    have hgs : s ⊆ geodesicInterval I M p v := fun t ht ↦
      mem_geodesicInterval_iff_smul_mem_expDomain.2 (hdom (hs ht))
    have hge := isGeodesicCurveOnFrom_proj_radial hγ hgs (uniqueDiffOn_Ioo _ _) h0
    -- Both fibers have underlying type `E`, so the model equality gives a heterogeneous one.
    have hfiber : HEq v (mfderiv J I proj o w) := heq_of_eq hπw.symm
    exact ⟨hge.isGeodesicCurveOn, h0, hge.initial_eq.trans (TotalSpace.ext hπo.symm hfiber)⟩
  have hgeo := (hπ.isGeodesicCurveOnFrom_comp_iff hsm hbase).mp hproj
  have hgeo' := (IsLocalRiemannianIsometry.subtype_val (I := J) U).isGeodesicCurveOnFrom_comp hgeo
  have hv' : mfderiv J J (Subtype.val : U → X) o w = v :=
    (mfderiv_subtype_val_apply o w).trans (cast_withMetric_zero_symm v)
  rw [hv'] at hgeo'
  refine ⟨mem_expDomain_iff.mpr (mem_geodesicInterval_iff.mpr ⟨_, -b, b, hgeo', h1⟩), ?_⟩
  refine (riemannianExp_def (I := J) (M := X) (toWithMetric G 0) v).trans ?_
  exact (hgeo'.eqOn_maximalGeodesic h1).trans ((hγ h1).trans (by
    -- Evaluate the lifted radial curve at time one so `one_smul` applies to its vector.
    change toWithMetric G ((1 : ℝ) • v) = toWithMetric G v
    rw [one_smul]))

private theorem mem_expDomain_and_riemannianExp_withMetric_eq_cast {ρ : ℝ}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (ball 0 ρ))
    (w : TangentSpace J (toWithMetric G 0))
    (hw : ‖tangentSpaceCastModel J (toWithMetric G 0) w‖ < ρ) :
    w ∈ expDomain J X (toWithMetric G 0) ∧
      riemannianExp J X (toWithMetric G 0) w =
        toWithMetric G (tangentSpaceCastModel J (toWithMetric G 0) w) := by
  rw [cast_withMetric_zero] at hw ⊢
  -- The cast law identifies `w` with the same underlying model vector; the radial
  -- formula uses this vector in the copy's fiber on the left and in the model on the right.
  exact mem_expDomain_and_riemannianExp_withMetric_eq hG w hw

/-- At zero, the copied metric induces the original tangent norm. -/
theorem norm_tangent_withMetric_zero (hG : G.inner 0 = riemannianExpPullbackMetric I M p 0)
    (v : TangentSpace J (toWithMetric G 0)) :
    ‖v‖ = ‖tangentSpaceCastModel J (toWithMetric G 0) v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, WithMetric.inner_toWithMetric, hG,
    riemannianExpPullbackMetric_zero]
  let w : TangentSpace I p := tangentSpaceCastModel J (toWithMetric G 0) v
  have hw : w = (v : TangentSpace I p) := cast_withMetric_zero v
  have h := (innerSL_apply_apply ℝ w w).trans (real_inner_self_eq_norm_sq (F := TangentSpace I p) w)
  rw [hw] at h
  rw [cast_withMetric_zero]
  exact h

/-- The tangent ball on which the metric agrees with the exponential pullback is a normal
domain for the metric copy at zero. -/
theorem isNormalDomain_exp_withMetric_ball {ρ : ℝ} (hρ : 0 < ρ)
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (ball 0 ρ)) :
    IsNormalDomain J X (toWithMetric G 0) (ball 0 ρ) := by
  let o := toWithMetric G 0
  let F := (tangentSpaceCastModel J o).toDiffeomorph.trans (diffeomorph G ∞).symm
  have hexp (v : TangentSpace J o) (hv : v ∈ ball 0 ρ) :
      v ∈ expDomain J X o ∧ riemannianExp J X o v = F v := by
    have hnorm := norm_tangent_withMetric_zero (hG (mem_ball_self hρ)) v
    have hv' : ‖tangentSpaceCastModel J o v‖ < ρ := hnorm ▸ mem_ball_zero_iff.mp hv
    have h := mem_expDomain_and_riemannianExp_withMetric_eq_cast hG v hv'
    simpa only [F, Diffeomorph.coe_trans, comp_apply, coe_diffeomorph_symm,
      ContinuousLinearEquiv.coe_toDiffeomorph] using h
  refine ⟨isOpen_ball, mem_ball_self hρ, (convex_ball 0 ρ).starConvex (mem_ball_self hρ),
    fun v hv ↦ (hexp v hv).1, ?_, ?_⟩
  · intro v hv w hw heq
    exact F.injective ((hexp v hv).2.symm.trans (heq.trans (hexp w hw).2))
  · intro v
    have heq : (F : TangentSpace J o → X) =ᶠ[𝓝 (v : TangentSpace J o)] riemannianExp J X o :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds v.property) fun w hw ↦ (hexp w hw).2.symm
    exact (F.isLocalDiffeomorph v).congr_of_eventuallyEq heq.symm

section Distance

/-- The intrinsic distance on the tangent space equipped with the extended pullback metric. -/
noncomputable local instance : MetricSpace X := TauCeti.MetricSpace.ofRiemannianMetric J X

/-- The intrinsic distance from the copied zero to a point inside the agreeing ball is
the norm of its original tangent vector. -/
theorem dist_toWithMetric_zero {ρ : ℝ}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (ball 0 ρ))
    (v : TangentSpace I p) (hv : ‖v‖ < ρ) : dist (toWithMetric G 0) (toWithMetric G v) = ‖v‖ := by
  have hρ := (norm_nonneg v).trans_lt hv
  let o := toWithMetric G 0
  let w := (tangentSpaceCastModel J o).symm v
  have hn : ‖w‖ = ‖v‖ := by
    rw [norm_tangent_withMetric_zero (hG (mem_ball_self hρ)) w,
      ContinuousLinearEquiv.apply_symm_apply]
  have hw : w ∈ ball 0 ρ := mem_ball_zero_iff.mpr (hn ▸ hv)
  have hd := (isNormalDomain_exp_withMetric_ball hρ hG).dist_riemannianExp_eq_of_mem_ball
    Subset.rfl hw
  have hcast : tangentSpaceCastModel J (toWithMetric G 0) w = v :=
    (tangentSpaceCastModel J o).apply_symm_apply v
  have he := (mem_expDomain_and_riemannianExp_withMetric_eq_cast hG w (by rwa [hcast])).2
  rw [hcast] at he
  rw [hn, he] at hd
  exact hd

/-- The intrinsic open ball at the copied zero agrees with the original tangent ball. -/
theorem mem_withMetric_ball_iff {ρ : ℝ}
    (hG : EqOn G.inner (riemannianExpPullbackMetric I M p) (ball 0 ρ)) (x : X) :
    x ∈ ball (toWithMetric G 0) ρ ↔ x.ofWithMetric ∈ ball 0 ρ := by
  constructor
  · intro hx
    have hρ := dist_nonneg.trans_lt (mem_ball.mp hx)
    have himage := (isNormalDomain_exp_withMetric_ball hρ hG).image_riemannianExp_ball Subset.rfl
    rw [Metric.eball_ofReal] at himage
    obtain ⟨w, hw, rfl⟩ := himage.symm ▸ hx
    let v := tangentSpaceCastModel J (toWithMetric G 0) w
    have hn : ‖w‖ = ‖v‖ := norm_tangent_withMetric_zero (hG (mem_ball_self hρ)) w
    have hv : ‖v‖ < ρ := hn ▸ mem_ball_zero_iff.mp hw
    have heq : riemannianExp J X (toWithMetric G 0) w = toWithMetric G v :=
      (mem_expDomain_and_riemannianExp_withMetric_eq_cast hG w hv).2
    rw [heq, ofWithMetric_toWithMetric]
    exact mem_ball_zero_iff.mpr hv
  · intro hx
    have hv := mem_ball_zero_iff.mp hx
    rw [← toWithMetric_ofWithMetric G x, mem_ball', dist_toWithMetric_zero hG _ hv]
    exact hv

end Distance

end TauCeti.Manifold

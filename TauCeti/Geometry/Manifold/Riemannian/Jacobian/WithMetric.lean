/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Orientation
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.VolumeForm

/-!
# The Jacobian under a change of metrics

Let `f : M → N` be a map between oriented manifolds of dimension `n`, let `Df` be a family of linear
maps `T_xM → T_{f x}N`, and let `g`, `g'` be metrics on `M` and `h`, `h'` metrics on `N`. The map
`f` read between the copies of `M` and `N` carrying `g` and `h` has the family

    x ↦ d(toWithMetric h) ∘ Df x ∘ d(ofWithMetric),

whose differentials of `ofWithMetric` and `toWithMetric h` are the identities of the model spaces.
Let `J` and `J'` be its Jacobians for `(g, h)` and for `(g', h')`. Then

    J' = (ρ_N / ρ_M) J,

where `ρ_M` at `x` and `ρ_N` at `f x` are the relative volume densities, `vol_{g'} = ρ_M vol_g` and
`vol_{h'} = ρ_N vol_h` (`TauCeti.orientedJacobianAlong_withMetric`).

The Jacobian of the identity from the copy of `M` carrying `g` to the copy carrying `g'` is `ρ_M`
(`TauCeti.orientedJacobianAlong_diffeomorphWithMetric`).

If `g' = a² g` on `T_xM` and `h' = b² h` on `T_{f x}N` for `a, b > 0`, then the Jacobian is
multiplied by `(b / a)ⁿ` (`TauCeti.orientedJacobianAlong_withMetric_of_inner_eq_sq_smul`). With
`a = e^{u x}` and `b = e^{w (f x)}` this is the factor `e^{n (w (f x) - u x)}` of a conformal change
`g' = e^{2u} g`, `h' = e^{2w} h`.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

open WithMetric Bundle.ContMDiffRiemannianMetric

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {n : ℕ} {k k' l l' : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x))
  (g' : ContMDiffRiemannianMetric I k' E (fun x : M ↦ TangentSpace I x))
  (h : ContMDiffRiemannianMetric J l F (fun y : N ↦ TangentSpace J y))
  (h' : ContMDiffRiemannianMetric J l' F (fun y : N ↦ TangentSpace J y))
  (oM : Manifold.Orientation I M (Fin n)) (oN : Manifold.Orientation J N (Fin n))
  {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

/-- The volume form of the copy of `M` carrying `g'`, pulled back along the identity from the copy
carrying `g`, is the volume density of `g'` relative to `g` times the volume form of that copy. -/
private theorem volumeForm_withMetric_compLinearMap (x : M) :
    letI := (oM.withMetric g).fact_finrank_tangentSpace (toWithMetric g x)
    letI := (oM.withMetric g').fact_finrank_tangentSpace (toWithMetric g' x)
    ((oM.withMetric g').orientationAt (toWithMetric g' x)).volumeForm.compLinearMap
        ((mfderiv I I (toWithMetric g') x).comp
          (mfderiv I I ofWithMetric (toWithMetric g x))).toLinearMap =
      relativeVolumeDensity g g' x •
        ((oM.withMetric g).orientationAt (toWithMetric g x)).volumeForm := by
  let := (oM.withMetric g).fact_finrank_tangentSpace (toWithMetric g x)
  let := (oM.withMetric g').fact_finrank_tangentSpace (toWithMetric g' x)
  ext v
  have h := riemannianVolumeForm_withMetric_mfderiv_toWithMetric g g' oM x
    fun i ↦ mfderiv I I ofWithMetric (toWithMetric g x) (v i)
  have hv : (fun i ↦ mfderiv I I (toWithMetric g) x
      (mfderiv I I ofWithMetric (toWithMetric g x) (v i))) = v :=
    funext fun i ↦ mfderiv_toWithMetric_mfderiv_ofWithMetric (toWithMetric g x) (v i)
  rw [hv, riemannianVolumeForm_apply, riemannianVolumeForm_apply] at h
  exact h

/-- The Jacobian of the identity from the copy of `M` carrying `g` to the copy carrying `g'` is the
volume density of `g'` relative to `g`. -/
theorem orientedJacobianAlong_diffeomorphWithMetric (x : WithMetric g) :
    orientedJacobianAlong (oM.withMetric g) (oM.withMetric g') (diffeomorphWithMetric g g' 1)
        (fun x ↦ mfderiv I I (diffeomorphWithMetric g g' 1) x) x =
      relativeVolumeDensity g g' x.ofWithMetric := by
  obtain ⟨x, rfl⟩ : ∃ y, toWithMetric g y = x := ⟨x.ofWithMetric, rfl⟩
  have hΦ : ⇑(diffeomorphWithMetric g g' 1) = toWithMetric g' ∘ ofWithMetric :=
    funext (diffeomorphWithMetric_apply g' 1)
  have hD : mfderiv I I (toWithMetric g' ∘ (ofWithMetric : WithMetric g → M)) (toWithMetric g x) =
      (mfderiv I I (toWithMetric g') x).comp (mfderiv I I ofWithMetric (toWithMetric g x)) :=
    mfderiv_comp _ (hasMFDerivAt_toWithMetric x).mdifferentiableAt
      (hasMFDerivAt_ofWithMetric _).mdifferentiableAt
  rw [hΦ, orientedJacobianAlong_apply, hD]
  let := (oM.withMetric g).fact_finrank_tangentSpace (toWithMetric g x)
  let := (oM.withMetric g').fact_finrank_tangentSpace (toWithMetric g' x)
  exact (Orientation.eq_orientedJacobian_of_volumeForm_compLinearMap _ _ _
    (volumeForm_withMetric_compLinearMap g g' oM x)).symm

/-- **Change of metrics for the Jacobian.** The Jacobian of `Df` for the metrics `g'` and `h'` is
`ρ_N / ρ_M` times its Jacobian for `g` and `h`, where `ρ_M` is the volume density of `g'` relative
to `g` at `x` and `ρ_N` that of `h'` relative to `h` at `f x`. -/
theorem orientedJacobianAlong_withMetric (x : M) :
    orientedJacobianAlong (oM.withMetric g') (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M))
        (fun x ↦ (mfderiv J J (toWithMetric h') (f x.ofWithMetric)).comp
          ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) (toWithMetric g' x) =
      relativeVolumeDensity h h' (f x) / relativeVolumeDensity g g' x *
        orientedJacobianAlong (oM.withMetric g) (oN.withMetric h)
          (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M))
          (fun x ↦ (mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
            ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) (toWithMetric g x) := by
  let := (oM.withMetric g).fact_finrank_tangentSpace (toWithMetric g x)
  let := (oM.withMetric g').fact_finrank_tangentSpace (toWithMetric g' x)
  let := (oN.withMetric h).fact_finrank_tangentSpace (toWithMetric h (f x))
  let := (oN.withMetric h').fact_finrank_tangentSpace (toWithMetric h' (f x))
  have hV := congrArg (relativeVolumeDensity g g' x • ·)
    (volumeForm_withMetric_compLinearMap g' g oM x)
  simp only [smul_smul, ← inv_relativeVolumeDensity g g' x,
    mul_inv_cancel₀ (relativeVolumeDensity_ne_zero g g' x), one_smul] at hV
  rw [orientedJacobianAlong_apply, orientedJacobianAlong_apply]
  refine Eq.trans (congrArg _ (LinearMap.ext fun v ↦ ?_))
    (Orientation.orientedJacobian_comp_eq_div_mul_of_volumeForm_compLinearMap _ _ _ _ _ _ hV.symm
      (volumeForm_withMetric_compLinearMap h h' oN (f x)) _)
  -- Passing to the copies carrying `g` and `h` and back does not change a tangent vector.
  exact congrArg (mfderiv J J (toWithMetric h') (f x))
    ((mfderiv_ofWithMetric_mfderiv_toWithMetric (f x) _).trans
      (congrArg (Df x) (mfderiv_ofWithMetric_mfderiv_toWithMetric x _))).symm

/-- If `g' = a² g` on `T_xM` and `h' = b² h` on `T_{f x}N`, then the Jacobian of `Df` for the
metrics `g'` and `h'` is `(b / a)ⁿ` times its Jacobian for `g` and `h`. -/
theorem orientedJacobianAlong_withMetric_of_inner_eq_sq_smul {x : M} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hg : g'.inner x = a ^ 2 • g.inner x)
    (hh : h'.inner (f x) = b ^ 2 • h.inner (f x)) :
    orientedJacobianAlong (oM.withMetric g') (oN.withMetric h')
        (toWithMetric h' ∘ f ∘ (ofWithMetric : WithMetric g' → M))
        (fun x ↦ (mfderiv J J (toWithMetric h') (f x.ofWithMetric)).comp
          ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) (toWithMetric g' x) =
      (b / a) ^ n * orientedJacobianAlong (oM.withMetric g) (oN.withMetric h)
          (toWithMetric h ∘ f ∘ (ofWithMetric : WithMetric g → M))
          (fun x ↦ (mfderiv J J (toWithMetric h) (f x.ofWithMetric)).comp
            ((Df x.ofWithMetric).comp (mfderiv I I ofWithMetric x))) (toWithMetric g x) := by
  have hE : Module.finrank ℝ E = n := (oM.fact_finrank_tangentSpace x).out
  have hF : Module.finrank ℝ F = n := (oN.fact_finrank_tangentSpace (f x)).out
  rw [orientedJacobianAlong_withMetric g g' h h',
    relativeVolumeDensity_eq_pow_of_inner_eq_sq_smul g g' ha hg,
    relativeVolumeDensity_eq_pow_of_inner_eq_sq_smul h h' hb hh, hE, hF, div_pow]

end TauCeti

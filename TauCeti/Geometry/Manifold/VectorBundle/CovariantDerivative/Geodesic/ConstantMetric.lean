/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Geodesic.Gauss
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

/-!
# Geodesics of a constant nondegenerate metric

Let `B` be a symmetric nondegenerate bilinear form, of any signature, on a finite-dimensional real
vector space `E`, regarded as a constant metric on `E`. The Christoffel symbols of its Levi-Civita
connection vanish, so its geodesics are the affine lines, its exponential map is
`exp_p v = p + v`, defined everywhere, and all of `T_p E` is a normal domain at `p`. In particular
the normal quadratic function of `B` at `p` is `x ↦ B (x - p) (x - p)`, and the position vector
field is `x ↦ x - p`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`, for a Levi-Civita connection of
the constant metric `B`:

* `IsLeviCivitaConnection.exp_const`: `exp_p v = p + v`.
* `IsLeviCivitaConnection.isNormalDomain_univ_const`: the whole tangent space is a normal domain.
* `IsLeviCivitaConnection.normalQuadratic_const`: the normal quadratic function.
* `IsLeviCivitaConnection.positionField_const`: the position vector field.
* `IsLeviCivitaConnection.mvfderiv_normalQuadratic_const`: the Gauss lemma, read on `E`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3.
-/

public section

open Bundle CovariantDerivative Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B : E →L[ℝ] E →L[ℝ] ℝ} {hsymm : B.toBilinForm.IsSymm} {hnd : B.toBilinForm.Nondegenerate}
  {cov : CovariantDerivative 𝓘(ℝ, E) E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)}

/-- The Christoffel map of a Levi-Civita connection of a constant metric vanishes. -/
theorem IsLeviCivitaConnection.christoffelMap_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (x v u : E) :
    christoffelMap b (cov.isCovariantDerivativeOn
      (s := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet)) x v u = 0 := by
  rw [h.christoffelMap_apply_eq_christoffelSecondKind b (by simp) (by simp) (by simp)]
  have hconst : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).chartMetric x =
      fun _ ↦ B := funext fun z ↦ chartMetric_const B hsymm hnd x z
  have hzero : christoffelFirstKind (fun _ : E ↦ B) (extChartAt 𝓘(ℝ, E) x x) u v = 0 := by
    ext w
    simp
  rw [hconst, christoffelSecondKind_apply, hzero, map_zero]

/-- **The affine lines are the geodesics** of a constant metric through each point. -/
theorem IsLeviCivitaConnection.isGeodesicOn_const_add_smul
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p v : E) : cov.IsGeodesicOn (fun t : ℝ ↦ p + t • v) univ := by
  refine (isGeodesicOn_iff_chart uniqueDiffOn_univ).2 ⟨?_, fun r _ ↦ ?_⟩
  · exact contMDiffOn_iff_contDiffOn.2 (by fun_prop)
  · have hd : deriv (fun t : ℝ ↦ p + t • v) = fun _ ↦ v := funext fun t ↦ by
      simpa using (((hasDerivAt_id t).smul_const v).const_add p).deriv
    rw [h.christoffelMap_const, add_zero]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp,
      derivWithin_univ, hd, deriv_const]

omit [FiniteDimensional ℝ E] in
/-- The position and velocity at time `0` of an affine line. -/
private theorem curveVelocityLift_add_smul (p v : E) :
    curveVelocityLift 𝓘(ℝ, E) (fun t : ℝ ↦ p + t • v) 0 =
      TotalSpace.mk' E p (v : TangentSpace 𝓘(ℝ, E) p) := by
  have h : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [curveVelocityLift_apply]
  refine TotalSpace.ext (by simp) (heq_of_eq ?_)
  rw [curveVelocity_apply, mfderiv_eq_fderiv]
  exact h.deriv

/-- The exponential map of a constant metric is defined on every tangent vector. -/
theorem IsLeviCivitaConnection.expDomain_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p : E) : cov.expDomain p = univ := by
  have : ContMDiffCovariantDerivative cov 1 := h.contMDiffCovariantDerivative (by simp) (by simp)
  refine eq_univ_of_forall fun v ↦ cov.mem_expDomain_iff.2 ?_
  rw [(h.isGeodesicOn_const_add_smul p v).geodesicInterval_eq_univ (curveVelocityLift_add_smul p v)]
  exact mem_univ _

/-- **The exponential map of a constant metric is translation**: `exp_p v = p + v`. -/
theorem IsLeviCivitaConnection.exp_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p v : E) : cov.exp p v = p + v := by
  have : ContMDiffCovariantDerivative cov 1 := h.contMDiffCovariantDerivative (by simp) (by simp)
  have hgeo := (h.isGeodesicOn_const_add_smul p v).maximalGeodesic_eq
    (curveVelocityLift_add_smul p v)
  exact (cov.exp_def p v).trans <| (congrFun hgeo 1).trans (congrArg (p + ·) (one_smul ℝ v))

/-- The differential of the exponential map of a constant metric is the identity. -/
theorem IsLeviCivitaConnection.mfderivExp_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p v w : E) : (cov.mfderivExp p v w : E) = w := by
  have hexp : (fun w : E ↦ cov.exp p ((tangentSpaceCastModel 𝓘(ℝ, E) p).symm w)) = (p + ·) :=
    funext fun w ↦ h.exp_const p _
  have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (p + ·) v (.id ℝ E) :=
    ((hasFDerivAt_id v).const_add p).hasMFDerivAt
  rw [← hexp] at hd
  exact (cov.mfderivExp_apply p v w).trans (DFunLike.congr_fun hd.mfderiv w)

/-- **The whole tangent space is a normal domain** of a constant metric. -/
theorem IsLeviCivitaConnection.isNormalDomain_univ_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p : E) : cov.IsNormalDomain p univ where
  isOpen := isOpen_univ
  zero_mem := mem_univ _
  starConvex := starConvex_univ _
  subset_expDomain := (h.expDomain_const p).ge
  isOpenEmbedding_domRestrict := by
    have hexp : univ.domRestrict (cov.exp p) =
        (Homeomorph.addLeft p : E ≃ₜ E) ∘ fun v : (univ : Set (TangentSpace 𝓘(ℝ, E) p)) ↦
          (v.val : E) := funext fun v ↦ h.exp_const p v.val
    rw [hexp]
    exact (Homeomorph.addLeft p).isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal

/-- The logarithm of a constant metric is `log_p x = x - p`. -/
theorem IsLeviCivitaConnection.log_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p x : E) : (cov.log p univ x : E) = x - p := by
  have hx : cov.exp p (x - p : E) = x := (h.exp_const p _).trans (add_sub_cancel p x)
  have hlog := (h.isNormalDomain_univ_const p).log_exp (mem_univ (x - p : E))
  rwa [hx] at hlog

/-- The normal quadratic function of the constant metric `B` at `p` is `x ↦ B (x - p) (x - p)`. -/
theorem IsLeviCivitaConnection.normalQuadratic_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p x : E) :
    (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).normalQuadratic cov p univ x =
      B (x - p) (x - p) := by
  rw [normalQuadratic_apply, const_apply]
  exact congrArg (fun v : E ↦ B v v) (h.log_const p x)

/-- The position vector field of a constant metric at `p` is `x ↦ x - p`. -/
theorem IsLeviCivitaConnection.positionField_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p x : E) : (cov.positionField p univ x : E) = x - p := by
  have : ContMDiffCovariantDerivative cov 1 := h.contMDiffCovariantDerivative (by simp) (by simp)
  have hx : cov.exp p (x - p : E) = x := (h.exp_const p _).trans (add_sub_cancel p x)
  have hpos := (h.isNormalDomain_univ_const p).positionField_exp (mem_univ (x - p : E))
  have hval := (congrArg (fun a : TangentSpace 𝓘(ℝ, E) _ ↦ (a : E)) hpos).trans
    (h.mfderivExp_const p (x - p : E) (x - p : E))
  rwa [hx] at hval

/-- The differential of the exponential map of a constant metric is invertible everywhere. -/
theorem IsLeviCivitaConnection.isInvertible_mfderivExp_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p v : E) : (cov.mfderivExp p v).IsInvertible :=
  -- All tangent spaces of `E` are `E`.
  ⟨(ContinuousLinearEquiv.refl ℝ E :),
    ContinuousLinearMap.ext fun w ↦ (h.mfderivExp_const p v w).symm⟩

/-- **The Gauss lemma for a constant metric**: the differential of `x ↦ B (x - p) (x - p)` at `x`
is `2 B (x - p)`. -/
theorem IsLeviCivitaConnection.mvfderiv_normalQuadratic_const
    (h : (const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).IsLeviCivitaConnection cov)
    (p x a : E) :
    mvfderiv 𝓘(ℝ, E)
      ((const B hsymm hnd : ContMDiffNondegenerateMetric (M := E) ∞).normalQuadratic cov p univ)
        x a = 2 * B (x - p) a := by
  have hx : cov.exp p (x - p : E) = x := (h.exp_const p _).trans (add_sub_cancel p x)
  have hgauss := h.mvfderiv_normalQuadratic (h.isNormalDomain_univ_const p) (mem_univ (x - p : E))
    (h.isInvertible_mfderivExp_const p (x - p))
  rw [hx] at hgauss
  refine (hgauss a).trans (congrArg (2 * ·) ?_)
  exact (const_apply B hsymm hnd x _ a).trans
    (congrArg (fun v : E ↦ B v a) (h.positionField_const p x))

end TauCeti.Manifold.ContMDiffNondegenerateMetric

end

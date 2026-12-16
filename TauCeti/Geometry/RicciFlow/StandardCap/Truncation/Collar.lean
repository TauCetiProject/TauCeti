/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.ClosedBall.Smooth
public import TauCeti.Geometry.RicciFlow.StandardCap.Truncation.Basic
public import TauCeti.Geometry.RicciFlow.StandardCap.CylindricalEnd

/-!
# The round boundary collar of a compact standard cap

The scaled polar collar of the closed ball has radial coordinate `R * (1 - t)`, where
`t` is its dimensionless depth. On the part of the collar inside the plateau of the
profile, the truncated cap metric is the pullback of the round cylinder metric by
this coordinate and the unit-sphere direction.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapter 15.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Function Manifold Metric Module Set
open TauCeti.EuclideanHalfSpace
open TauCeti.Manifold.Cone (radiusDomain coe_radiusDomain_pos mem_radiusDomain parametrization
  parametrization_def contMDiff_parametrization)
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = n + 1)]

local notation "B" => ModelWithCorners.boundary (I := 𝓡∂ (n + 1)) (closedBall (0 : V) 1)
local notation "D" => normalIioOpens 1
local notation "CModel" => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "PModel" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 n)
local notation "c" => SmoothCollar.closedBall n V ∞

namespace StandardCap

/-- The physical radius and the unit angular direction in the closed-ball collar. -/
def truncationPolar {R : ℝ} (hR : 0 < R) (p : B × D) : radiusDomain × sphere (0 : V) 1 :=
  (⟨R * (1 - (p.2 : EuclideanHalfSpace 1).val 0),
      mem_radiusDomain.mpr (mul_pos hR (sub_pos.mpr (mem_normalIioOpens.mp p.2.property)))⟩,
    (sphereDiffeomorphBoundaryClosedBall (n := n)).symm p.1)

/-- The radius component is the cutoff minus the physical inward depth. -/
@[simp]
theorem coe_truncationPolar_fst {R : ℝ} (hR : 0 < R) (p : B × D) :
    ((truncationPolar hR p).1 : ℝ) = R * (1 - (p.2 : EuclideanHalfSpace 1).val 0) := by
  rfl

/-- The angular component has the same ambient point as the collar boundary coordinate. -/
@[simp]
theorem coe_truncationPolar_snd {R : ℝ} (hR : 0 < R) (p : B × D) :
    ((truncationPolar hR p).2 : V) = ((p.1 : closedBall (0 : V) 1) : V) :=
  sphereDiffeomorphBoundaryClosedBall_symm_apply_coe p.1

/-- The positive radius and sphere direction depend smoothly on the collar variables. -/
theorem contMDiff_truncationPolar {R : ℝ} (hR : 0 < R) (k : ℕ∞ω) :
    ContMDiff CModel PModel k (truncationPolar (n := n) (V := V) hR) := by
  have ht : ContMDiff (𝓡∂ 1) 𝓘(ℝ) k (fun t : D ↦ (t : EuclideanHalfSpace 1).val 0) :=
    EuclideanHalfSpace.contMDiff_val_zero.comp (contMDiff_subtypeVal (U := D))
  have hrad : ContMDiff CModel 𝓘(ℝ) k
      (Subtype.val ∘ fun p : B × D ↦ (truncationPolar hR p).1) :=
    contMDiff_const.mul (contMDiff_const.sub (ht.comp contMDiff_snd))
  refine ((TauCeti.ContMDiff.subtypeVal_comp_iff radiusDomain _).1 hrad).prodMk ?_
  exact ((sphereDiffeomorphBoundaryClosedBall (n := n)).symm.contMDiff.of_le le_top).comp
    contMDiff_fst

/-- The scaled closed-ball collar is the cone parametrization in the physical coordinates. -/
theorem truncationMap_closedBallCollar {R : ℝ} (hR : 0 < R) (p : B × D) :
    truncationMap R (c p) =
      parametrization ((↑) : sphere (0 : V) 1 → V) (truncationPolar hR p) := by
  rw [truncationMap_apply, SmoothCollar.coe_closedBall_apply, smul_smul,
    parametrization_def, coe_truncationPolar_fst, coe_truncationPolar_snd]

end StandardCap

namespace IsStandardCapProfile

open StandardCap

variable {f : ℝ → ℝ} (hf : IsStandardCapProfile f)

private theorem truncationMetric_inner_of_comp_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {R : ℝ} (hR : 0 < R)
    {G : M → closedBall (0 : V) 1} {P : M → radiusDomain × sphere (0 : V) 1}
    {p : M} (hG : MDifferentiableAt I (𝓡∂ (n + 1)) G p)
    (hP : MDifferentiableAt I PModel P p)
    (hcomp : truncationMap R ∘ G = parametrization ((↑) : sphere (0 : V) 1 → V) ∘ P)
    (u v : TangentSpace I p) :
    (hf.truncationMetric hR).inner (G p) (mfderiv I (𝓡∂ (n + 1)) G p u)
      (mfderiv I (𝓡∂ (n + 1)) G p v) =
      (hf.puncturedMetric V).inner (P p) (mfderiv I PModel P p u) (mfderiv I PModel P p v) := by
  have ht := (contMDiff_truncationMap (n := n) R 1 (G p)).mdifferentiableAt one_ne_zero
  have hF := ((contMDiff_parametrization (k := 1) (contMDiff_coe_sphere (n := n)))
    (P p)).mdifferentiableAt one_ne_zero
  have hd (w : TangentSpace I p) :
      mvfderiv (𝓡∂ (n + 1)) (truncationMap R) (G p) (mfderiv I (𝓡∂ (n + 1)) G p w) =
        mvfderiv PModel (parametrization ((↑) : sphere (0 : V) 1 → V)) (P p)
          (mfderiv I PModel P p w) :=
    (mvfderiv_comp_apply p ht hG w).symm.trans
      ((congrArg (fun F ↦ mvfderiv I F p w) hcomp).trans (mvfderiv_comp_apply p hF hP w))
  have hmetric := hf.metric_inner_mfderiv_coneParametrization (P p)
    (mfderiv I PModel P p u) (mfderiv I PModel P p v)
  have hpoint : truncationMap R (G p) = parametrization ((↑) : sphere (0 : V) 1 → V) (P p) :=
    congrFun hcomp p
  -- The vector-valued derivative lets the composite equality rewrite without tangent casts.
  rw [hf.truncationMetric_inner, hf.metric_inner,
    ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hd u, hd v, hpoint]
  rw [hf.metric_inner, ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    ← mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply] at hmetric
  exact hmetric

/-- The truncated cap collar metric agrees with the warped polar metric in physical coordinates. -/
theorem truncationMetric_inner_closedBallCollar {R : ℝ} (hR : 0 < R) (p : B × D)
    (u v : TangentSpace CModel p) :
    (hf.truncationMetric hR).inner (c p) (mfderiv CModel (𝓡∂ (n + 1)) c p u)
      (mfderiv CModel (𝓡∂ (n + 1)) c p v) =
        (hf.puncturedMetric V).inner (truncationPolar hR p)
          (mfderiv CModel PModel (truncationPolar hR) p u)
          (mfderiv CModel PModel (truncationPolar hR) p v) := by
  have hc := ((c).contMDiff p).mdifferentiableAt (by simp)
  have hp := (contMDiff_truncationPolar hR 1 p).mdifferentiableAt one_ne_zero
  exact hf.truncationMetric_inner_of_comp_eq hR hc hp
    (funext (truncationMap_closedBallCollar hR)) u v

/-- At a collar point where the profile is `√2`, the truncation metric is the round cylinder
pairing in physical coordinates. -/
theorem truncationMetric_inner_cylindricalCollar {R : ℝ} (hR : 0 < R)
    (p : B × D) (hp : f (truncationPolar hR p).1 = Real.sqrt 2)
    (u v : TangentSpace CModel p) :
    (hf.truncationMetric hR).inner (c p) (mfderiv CModel (𝓡∂ (n + 1)) c p u)
      (mfderiv CModel (𝓡∂ (n + 1)) c p v) =
        (standardCapCylinderMetric (V := V)).inner (truncationPolar hR p)
          (mfderiv CModel PModel (truncationPolar hR) p u)
          (mfderiv CModel PModel (truncationPolar hR) p v) :=
  (hf.truncationMetric_inner_closedBallCollar hR p u v).trans
    (hf.puncturedMetric_inner_eq_standardCapCylinderMetric_inner _ hp _ _)

/-- The boundary of a standard cap cut in its cylindrical end carries the round sphere metric
of radius `√2`, in the native unit-sphere parametrization. -/
theorem truncationMetric_inner_boundary {R : ℝ} (hR : 0 < R) (hcut : f R = Real.sqrt 2)
    (p : sphere (0 : V) 1) (u v : TangentSpace (𝓡 n) p) :
    (hf.truncationMetric (n := n) hR).inner
      (Subtype.val (sphereDiffeomorphBoundaryClosedBall (n := n) (E := V) p))
      (mfderiv (𝓡 n) (𝓡∂ (n + 1))
        (Subtype.val ∘ sphereDiffeomorphBoundaryClosedBall (n := n) (E := V)) p u)
      (mfderiv (𝓡 n) (𝓡∂ (n + 1))
        (Subtype.val ∘ sphereDiffeomorphBoundaryClosedBall (n := n) (E := V)) p v) =
        (sphereRoundMetricOfRadius (E := V) (Real.sqrt 2)
          (Real.sqrt_pos.2 two_pos)).inner p u v := by
  let e := sphereDiffeomorphBoundaryClosedBall (n := n) (E := V)
  let j : B → closedBall (0 : V) 1 := Subtype.val
  let r : radiusDomain := ⟨R, mem_radiusDomain.mpr hR⟩
  have heq : truncationMap R ∘ (j ∘ e) =
      parametrization ((↑) : sphere (0 : V) 1 → V) ∘ Prod.mk r := by
    funext y
    simp only [Function.comp_apply, j, truncationMap_apply, e,
      sphereDiffeomorphBoundaryClosedBall_apply_coe, parametrization_def, r]
  have hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) 1 j :=
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := 1) (closedBall (0 : V) 1)).contMDiff
  have he := (e.contMDiff p).mdifferentiableAt (by simp)
  have hje := (hj (e p)).mdifferentiableAt one_ne_zero
  have hp : MDifferentiableAt (𝓡 n) PModel (Prod.mk r) p :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  refine (hf.truncationMetric_inner_of_comp_eq hR (hje.comp p he) hp heq u v).trans ?_
  have hs (w : TangentSpace (𝓡 n) p) :
      Manifold.tangentSpaceProdEquiv (r, p) (mfderiv (𝓡 n) PModel (Prod.mk r) p w) =
        (0, w) := by
    rw [mfderiv_prod_right, Manifold.tangentSpaceProdEquiv_apply]
    exact ContinuousLinearMap.inr_apply (R := ℝ) (M₁ := TangentSpace 𝓘(ℝ) r) w
  rw [hf.puncturedMetric_inner_eq_standardCapCylinderMetric_inner _ hcut]
  rw [standardCapCylinderMetric_def, ContMDiffRiemannianMetric.prodTangentSpace_inner,
    hs, hs]
  -- The constant radial coordinate contributes zero and the sphere coordinate is p.
  simp only [map_zero, zero_add]

end IsStandardCapProfile

end TauCeti

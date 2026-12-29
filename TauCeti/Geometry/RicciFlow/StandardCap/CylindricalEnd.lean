/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Instances.Cylinder
public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Norm.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Isometry
public import TauCeti.Geometry.RicciFlow.StandardCap.Metric
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Real
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Manifold.Riemannian.Cone.RadiusDomain
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Prod.Distance
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Curvature
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Prod.Basic

/-!
# The cylindrical end of a standard cap

Beyond any radius where a standard cap profile is constant at `√2`, its polar coordinates
identify the exterior with a round product cylinder. The coordinate `r` is the Euclidean norm
in the cap coordinates. The spherical coordinate is the unit direction, with its round metric
rescaled by two. The resulting isometry identifies each product slice with a Euclidean sphere
of the corresponding radius.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Clay Mathematics
  Monographs 3 (2007), Definition 12.1.
* [LeanEval Poincaré submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle Metric Set TopologicalSpace
open TauCeti.Manifold.Cone (radiusDomain coe_radiusDomain_pos edist_le_riemannianEDist_radiusDomain
  mem_radiusDomain parametrization parametrization_def)
open TauCeti.Manifold (restrictOpenTangentSpace_real_inner)
open scoped ContDiff Manifold Pointwise Topology

namespace TauCeti

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]


variable {V} {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

/-- The round cylinder metric with axial coefficient one and sphere radius `√2`, restricted
to the positive radial half-line. -/
def standardCapCylinderMetric :
    ContMDiffRiemannianMetric (𝓘(ℝ).prod (𝓡 n)) ∞ (ℝ × EuclideanSpace ℝ (Fin n))
      (fun p : radiusDomain × sphere (0 : V) 1 ↦
        TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :=
  (((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).restrictOpenTangentSpace
    radiusDomain).prodTangentSpace
      (sphereRoundMetricOfRadius (E := V) (Real.sqrt 2) (Real.sqrt_pos.2 two_pos))

/-- The cap cylinder metric is the product of the axial metric and the round sphere metric
of radius `√2`. -/
theorem standardCapCylinderMetric_def :
    (standardCapCylinderMetric (V := V) (n := n)) =
      (((riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top).restrictOpenTangentSpace
        radiusDomain).prodTangentSpace
        (sphereRoundMetricOfRadius (E := V) (Real.sqrt 2) (Real.sqrt_pos.2 two_pos)) := by
  rw [standardCapCylinderMetric]

section AxialDistance

open TauCeti.WithMetric
open scoped ENNReal

local notation "cylinderModel" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 n)
local notation "fullCylinder" => standardCapCylinderMetric (V := V) (n := n)
local notation "axisMetric" =>
  ContMDiffRiemannianMetric.restrictOpenTangentSpace
    (ContMDiffRiemannianMetric.ofLE (riemannianMetricVectorSpace ℝ) (m := ∞) le_top) radiusDomain
local notation "roundMetric" =>
  sphereRoundMetricOfRadius (E := V) (n := n) (Real.sqrt 2) (Iff.mpr Real.sqrt_pos two_pos)

/-- The axial coordinate of the standard cap cylinder contracts extended distance. -/
theorem edist_fst_le_riemannianEDist_standardCapCylinderMetric
    (p q : radiusDomain × sphere (0 : V) 1) :
    edist (p.1 : ℝ) (q.1 : ℝ) ≤
      _root_.Manifold.riemannianEDist cylinderModel
        (toWithMetric fullCylinder p) (toWithMetric fullCylinder q) := by
  rw [standardCapCylinderMetric_def (V := V) (n := n)]
  let Φ := prodTangentSpaceIsometry axisMetric roundMetric
  have hΦ (x : radiusDomain × sphere (0 : V) 1) :
      Φ (toWithMetric _ x) = (toWithMetric axisMetric x.1, toWithMetric roundMetric x.2) := by
    simpa only [ofWithMetric_toWithMetric] using
      prodTangentSpaceIsometry_apply axisMetric roundMetric (toWithMetric _ x)
  have h := TauCeti.Manifold.riemannianEDist_fst_le_prod
    (I := 𝓘(ℝ)) (J := 𝓡 n) (Φ (toWithMetric _ p)) (Φ (toWithMetric _ q))
  rw [Φ.riemannianEDist_eq, hΦ p, hΦ q] at h
  exact (edist_le_riemannianEDist_radiusDomain p.1 q.1).trans h

end AxialDistance

/-- The full curvature norm of the cap cylinder is the norm of its round sphere factor. -/
@[simp]
theorem riemannCurvatureNorm_standardCapCylinderMetric
    (p : radiusDomain × sphere (0 : V) 1) :
    (standardCapCylinderMetric (V := V) (n := n)).riemannCurvatureNorm p =
      (sphereRoundMetricOfRadius (E := V) (n := n) (Real.sqrt 2)
        (Real.sqrt_pos.2 two_pos)).riemannCurvatureNorm p.2 := by
  rw [standardCapCylinderMetric_def,
    ContMDiffRiemannianMetric.riemannCurvatureNorm_real_restrictOpenTangentSpace_prodTangentSpace]

/-- The cap cylinder metric pairs the axial coordinates and twice the round inner product
of the spherical coordinates. -/
@[simp]
theorem standardCapCylinderMetric_inner
    (p : radiusDomain × sphere (0 : V) 1)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    (standardCapCylinderMetric (V := V)).inner p v w =
      (show ℝ from (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) *
        (show ℝ from (TauCeti.Manifold.tangentSpaceProdEquiv p w).1) +
      2 * inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
        (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [standardCapCylinderMetric_def, ContMDiffRiemannianMetric.prodTangentSpace_inner,
    sphereRoundMetricOfRadius_inner, restrictOpenTangentSpace_real_inner, Real.sq_sqrt two_pos.le]

/-- Squared tangent length on the cap cylinder adds the axial square and twice the squared
round length of the angular component. -/
theorem standardCapCylinderMetric_inner_self
    (p : radiusDomain × sphere (0 : V) 1) (v : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    (standardCapCylinderMetric (V := V)).inner p v v =
      (show ℝ from (TauCeti.Manifold.tangentSpaceProdEquiv p v).1) ^ 2 +
        2 * inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p v).2 := by
  rw [standardCapCylinderMetric_inner, pow_two]

namespace IsStandardCapProfile

variable {f : ℝ → ℝ} (hf : IsStandardCapProfile f)

/-- At radius where the profile is `√2`, the polar metric is the round cylinder metric. -/
theorem puncturedMetric_inner_eq_standardCapCylinderMetric_inner
    (p : radiusDomain × sphere (0 : V) 1) (hp : f p.1 = Real.sqrt 2)
    (v w : TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :
    (hf.puncturedMetric V).inner p v w = (standardCapCylinderMetric (V := V)).inner p v w := by
  simp only [hf.puncturedMetric_inner, standardCapCylinderMetric_inner, hp,
    Real.sq_sqrt two_pos.le, restrictOpenTangentSpace_real_inner,
    ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner, inner_tangentSpace_sphere]

variable {R : ℝ}

local notation "capFinite" =>
  Module.finite_of_finrank_eq_succ (Fact.out : Module.finrank ℝ V = n + 1)

local notation "cylinderMetric" =>
  ContMDiffRiemannianMetric.restrictOpenTangentSpace
    (standardCapCylinderMetric (V := V) (n := n)) (radialCylinderEnd V R)
local notation "exteriorMetric" =>
  ContMDiffRiemannianMetric.restrictOpenTangentSpace
    (IsStandardCapProfile.metric V hf) (normExterior V R)

private abbrev cylindricalEndBundle :
    RiemannianBundle (fun p : radialCylinderEnd V R ↦ TangentSpace (𝓘(ℝ).prod (𝓡 n)) p) :=
  ⟨(cylinderMetric).toRiemannianMetric⟩

private abbrev exteriorBundle :
    RiemannianBundle (fun x : normExterior V R ↦ TangentSpace 𝓘(ℝ, V) x) :=
  ⟨(exteriorMetric).toRiemannianMetric⟩

private def cylindricalEndIsometryAux (hfR : ∀ r > R, f r = Real.sqrt 2) :
    letI := cylindricalEndBundle (V := V) (R := R) (n := n)
    letI := exteriorBundle (V := V) (R := R) hf
    RiemannianIsometry (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, V)
      (radialCylinderEnd V R) (normExterior V R) := by
  letI := cylindricalEndBundle (V := V) (R := R) (n := n)
  letI := exteriorBundle (V := V) (R := R) hf
  let Φ := radialCylinderEndDiffeomorph (V := V) (n := n) (hf.nonneg_of_forall_gt_eq_sqrt_two hfR)
  refine { toDiffeomorph := Φ, inner_mfderiv' := ?_ }
  intro p v w
  rw [ContMDiffRiemannianMetric.inner_riemannianBundle exteriorMetric,
    ContMDiffRiemannianMetric.inner_riemannianBundle cylinderMetric]
  have hcomp : (Subtype.val : normExterior V R → V) ∘ Φ =
      parametrization ((↑) : sphere (0 : V) 1 → V) ∘
        (Subtype.val : radialCylinderEnd V R → _) := by
    funext p
    simp only [Function.comp_apply, Φ, coe_radialCylinderEndDiffeomorph_apply, parametrization_def]
  simp only [ContMDiffRiemannianMetric.restrictOpenTangentSpace_inner,
    Manifold.tangentSpaceOpenEquiv_apply]
  rw [TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq hcomp v,
    TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq hcomp w]
  have hpoint : (Φ p : V) = parametrization ((↑) : sphere (0 : V) 1 → V) p.val :=
    congrFun hcomp p
  rw [hpoint]
  exact (hf.metric_inner_mfderiv_coneParametrization (n := n) p.val _ _).trans
    (hf.puncturedMetric_inner_eq_standardCapCylinderMetric_inner (n := n) p.val
      (hfR _ ((mem_radialCylinderEnd V p.val).mp p.property)) _ _)

private theorem cylindricalEndIsometryAux_toDiffeomorph (hfR : ∀ r > R, f r = Real.sqrt 2) :
    letI := cylindricalEndBundle (V := V) (R := R) (n := n)
    letI := exteriorBundle (V := V) (R := R) hf
    (hf.cylindricalEndIsometryAux (V := V) (n := n) hfR).toDiffeomorph =
      radialCylinderEndDiffeomorph (hf.nonneg_of_forall_gt_eq_sqrt_two hfR) :=
  (rfl)

/-- The standard cap exterior is isometric to the round product cylinder beyond any radius
where the profile is constantly `√2`. -/
def cylindricalEndIsometry (hfR : ∀ r > R, f r = Real.sqrt 2) :
    letI : FiniteDimensional ℝ V := capFinite
    RiemannianIsometry (𝓘(ℝ).prod (𝓡 n)) 𝓘(ℝ, V)
      (WithMetric cylinderMetric) (WithMetric exteriorMetric) :=
  letI : FiniteDimensional ℝ V := capFinite
  letI := cylindricalEndBundle (V := V) (R := R) (n := n)
  letI := exteriorBundle (V := V) (R := R) hf
  ((WithMetric.riemannianIsometry cylinderMetric).trans
    (hf.cylindricalEndIsometryAux hfR)).trans
    (WithMetric.riemannianIsometry exteriorMetric).symm

private theorem ofWithMetric_cylindricalEndIsometry_apply
    (hfR : ∀ r > R, f r = Real.sqrt 2) (p : radialCylinderEnd V R) :
    letI : FiniteDimensional ℝ V := capFinite
    (hf.cylindricalEndIsometry (n := n) hfR
      (WithMetric.toWithMetric cylinderMetric p)).ofWithMetric =
      radialCylinderEndDiffeomorph (n := n) (hf.nonneg_of_forall_gt_eq_sqrt_two hfR) p := by
  let : FiniteDimensional ℝ V := capFinite
  let := cylindricalEndBundle (V := V) (R := R) (n := n)
  let := exteriorBundle (V := V) (R := R) hf
  simp only [cylindricalEndIsometry, RiemannianIsometry.trans_apply,
    WithMetric.coe_riemannianIsometry, WithMetric.coe_riemannianIsometry_symm,
    WithMetric.ofWithMetric_toWithMetric]
  rw [← (hf.cylindricalEndIsometryAux (V := V) (n := n) hfR).coe_toDiffeomorph,
    cylindricalEndIsometryAux_toDiffeomorph]

/-- In ambient coordinates the cylindrical isometry takes `(r, u)` to `r • u`. -/
@[simp]
theorem coe_cylindricalEndIsometry_apply
    (hfR : ∀ r > R, f r = Real.sqrt 2) (p : radialCylinderEnd V R) :
    letI : FiniteDimensional ℝ V := capFinite
    ((hf.cylindricalEndIsometry (n := n) hfR
      (WithMetric.toWithMetric cylinderMetric p)).ofWithMetric : V) =
      (p.val.1 : ℝ) • (p.val.2 : V) := by
  rw [ofWithMetric_cylindricalEndIsometry_apply (n := n), coe_radialCylinderEndDiffeomorph_apply]

private theorem ofWithMetric_cylindricalEndIsometry_symm_apply
    (hfR : ∀ r > R, f r = Real.sqrt 2) (x : normExterior V R) :
    letI : FiniteDimensional ℝ V := capFinite
    ((hf.cylindricalEndIsometry (n := n) hfR).symm
      (WithMetric.toWithMetric exteriorMetric x)).ofWithMetric =
      (radialCylinderEndDiffeomorph (n := n) (hf.nonneg_of_forall_gt_eq_sqrt_two hfR)).symm x := by
  let : FiniteDimensional ℝ V := capFinite
  let e := radialCylinderEndDiffeomorph (V := V) (n := n) (hf.nonneg_of_forall_gt_eq_sqrt_two hfR)
  let Φ := hf.cylindricalEndIsometry (V := V) (n := n) hfR
  let p := (Φ.symm (WithMetric.toWithMetric exteriorMetric x)).ofWithMetric
  refine e.injective (calc
    e p = (Φ (WithMetric.toWithMetric cylinderMetric p)).ofWithMetric :=
      (ofWithMetric_cylindricalEndIsometry_apply (n := n) hf hfR p).symm
    _ = x := by
      dsimp only [p]
      rw [WithMetric.toWithMetric_ofWithMetric, Φ.apply_symm_apply,
        WithMetric.ofWithMetric_toWithMetric]
    _ = e (e.symm x) := (e.apply_symm_apply x).symm)

/-- The axial coordinate of an exterior point is its norm. -/
@[simp]
theorem coe_cylindricalEndIsometry_symm_apply_fst
    (hfR : ∀ r > R, f r = Real.sqrt 2) (x : normExterior V R) :
    letI : FiniteDimensional ℝ V := capFinite
    (((hf.cylindricalEndIsometry (n := n) hfR).symm
      (WithMetric.toWithMetric exteriorMetric x)).ofWithMetric.val.1 : ℝ) = ‖(x : V)‖ := by
  rw [ofWithMetric_cylindricalEndIsometry_symm_apply (n := n),
    coe_radialCylinderEndDiffeomorph_symm_apply_fst]

/-- The spherical coordinate of an exterior point is its normalized direction. -/
@[simp]
theorem coe_cylindricalEndIsometry_symm_apply_snd
    (hfR : ∀ r > R, f r = Real.sqrt 2) (x : normExterior V R) :
    letI : FiniteDimensional ℝ V := capFinite
    (((hf.cylindricalEndIsometry (n := n) hfR).symm
      (WithMetric.toWithMetric exteriorMetric x)).ofWithMetric.val.2 : V) =
      ‖(x : V)‖⁻¹ • (x : V) := by
  rw [ofWithMetric_cylindricalEndIsometry_symm_apply (n := n),
    coe_radialCylinderEndDiffeomorph_symm_apply_snd]

/-- Beyond the constant-profile cutoff, the cap's full curvature norm is the curvature
norm of the round sphere of radius `√2` at the normalized direction. -/
theorem riemannCurvatureNorm_metric_eq_of_lt
    (hfR : ∀ r > R, f r = Real.sqrt 2) {x : V} (hx : R < ‖x‖) :
    letI : FiniteDimensional ℝ V := capFinite
    (hf.metric V).riemannCurvatureNorm x =
      (sphereRoundMetricOfRadius (E := V) (n := n) (Real.sqrt 2)
        (Real.sqrt_pos.2 two_pos)).riemannCurvatureNorm
        ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
          have hnorm := (hf.nonneg_of_forall_gt_eq_sqrt_two hfR).trans_lt hx
          simp only [norm_smul, norm_inv, Real.norm_of_nonneg hnorm.le,
            inv_mul_cancel₀ hnorm.ne'])⟩ := by
  let : FiniteDimensional ℝ V := capFinite
  let x' : normExterior V R := ⟨x, (mem_normExterior V x).mpr hx⟩
  let Φ := hf.cylindricalEndIsometry (V := V) (n := n) hfR
  let q := Φ.symm (WithMetric.toWithMetric exteriorMetric x')
  -- Compare the restrictions using the inverse cylindrical isometry.
  have hiso := Φ.symm.isLocalRiemannianIsometry.riemannCurvatureNorm_map
    (WithMetric.toWithMetric exteriorMetric x')
  rw [WithMetric.riemannCurvatureNorm_toWithMetric exteriorMetric x'] at hiso
  have hq := WithMetric.riemannCurvatureNorm_toWithMetric cylinderMetric q.ofWithMetric
  rw [WithMetric.toWithMetric_ofWithMetric] at hq
  have hnorm := hiso.symm.trans hq
  simp only [ContMDiffRiemannianMetric.riemannCurvatureNorm_restrictOpenTangentSpace,
    riemannCurvatureNorm_standardCapCylinderMetric] at hnorm
  rw [hnorm]
  exact congrArg _ (Subtype.ext (hf.coe_cylindricalEndIsometry_symm_apply_snd (n := n) hfR x'))

/-- The cylindrical isometry sends an axial slice of radius `r` onto the sphere of that
radius in cap coordinates. -/
theorem range_cylindricalEndIsometry_slice {r : ℝ}
    (hfR : ∀ t > R, f t = Real.sqrt 2) (hr : R < r) :
    letI : FiniteDimensional ℝ V := capFinite
    range (fun u : sphere (0 : V) 1 ↦
      ((hf.cylindricalEndIsometry (n := n) hfR
        (WithMetric.toWithMetric cylinderMetric
          ⟨(⟨r, mem_radiusDomain.mpr ((hf.nonneg_of_forall_gt_eq_sqrt_two hfR).trans_lt hr)⟩, u),
          (mem_radialCylinderEnd V _).mpr hr⟩)).ofWithMetric : V)) =
      sphere (0 : V) r := by
  simp only [coe_cylindricalEndIsometry_apply]
  exact range_smul_coe_sphere ((hf.nonneg_of_forall_gt_eq_sqrt_two hfR).trans_lt hr)

end IsStandardCapProfile

end TauCeti

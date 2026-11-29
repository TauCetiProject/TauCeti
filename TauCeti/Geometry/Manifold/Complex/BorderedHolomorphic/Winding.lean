/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.SchottkyDouble.Basic
public import TauCeti.Geometry.Manifold.Degree.Circle
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.Degree.Boundary
import TauCeti.Geometry.Manifold.Degree.Global
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Stokes
import TauCeti.Geometry.Manifold.DifferentialForm.Plane.Exactness
import TauCeti.Geometry.Manifold.Orientation.ClosedBall.Boundary
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.RegularValue.Fibre

/-!
# The winding of a boundary phase and the signed zeros

For a smooth complex-valued function nonzero on the boundary of a compact oriented surface,
the total oriented degree of its boundary phase equals its signed count of zeros when zero is
a regular value. The original zero fibre and its derivatives are retained by a radial
modification that equals the circle phase outside a small ball. Apply Stokes' theorem to the
pullback of a primitive of a top form near zero. The local degree formula gives the signed
count, and the same calculation on the unit disc normalizes the boundary integral.
-/

public noncomputable section

open Function Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

open Manifold.Orientation

attribute [local instance] finrank_real_complex_fact'

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HS" => 𝓡∂ 2
local notation "Bd" M => ModelWithCorners.boundary (I := HS) M

/-- The standard real orientation of the complex plane, as a manifold orientation. -/
def complexPlaneOrientation : Manifold.Orientation IC ℂ (Fin 2) :=
  Manifold.Orientation.model Complex.orientation (by simp [Complex.finrank_real_complex])

section Radial

/-- Interpolate between the identity near zero and the radial projection off the support
of the bump. -/
private def radialPhaseExtension (b : ContDiffBump (0 : ℂ)) (z : ℂ) : ℂ :=
  (b z + (1 - b z) * ‖z‖⁻¹) • z

private theorem radialPhaseExtension_eventuallyEq (b : ContDiffBump (0 : ℂ)) :
    radialPhaseExtension b =ᶠ[𝓝 0] id := by
  filter_upwards [closedBall_mem_nhds (0 : ℂ) b.rIn_pos] with z hz
  simp [radialPhaseExtension, b.one_of_mem_closedBall hz]

private theorem contDiff_radialPhaseExtension (b : ContDiffBump (0 : ℂ)) :
    ContDiff ℝ ∞ (radialPhaseExtension b) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_id.congr_of_eventuallyEq (radialPhaseExtension_eventuallyEq b)
  · exact (b.contDiffAt.add ((contDiffAt_const.sub b.contDiffAt).mul
      ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)))).smul contDiffAt_id

private theorem radialPhaseExtension_eq_zero_iff (b : ContDiffBump (0 : ℂ)) (z : ℂ) :
    radialPhaseExtension b z = 0 ↔ z = 0 := by
  by_cases hz : z = 0
  · simp [hz, radialPhaseExtension]
  have hnorm : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz)
  have h : 0 < b z + (1 - b z) * ‖z‖⁻¹ := by
    by_cases hb : b z = 0
    · simpa [hb] using hnorm
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne b.nonneg (Ne.symm hb))
      (mul_nonneg (sub_nonneg.2 b.le_one) hnorm.le)
  rw [radialPhaseExtension, smul_eq_zero]
  simp only [h.ne', hz, or_self]

private theorem radialPhaseExtension_eq_normalize (b : ContDiffBump (0 : ℂ)) {z : ℂ}
    (hz : b.rOut ≤ ‖z‖) : radialPhaseExtension b z = NormedSpace.normalize z := by
  have hb : b z = 0 := by
    rw [← Function.notMem_support, b.support_eq, mem_ball_zero_iff]
    exact not_lt_of_ge hz
  simp [radialPhaseExtension, hb, NormedSpace.normalize]

private theorem radialPhaseExtension_comp_eventuallyEq {M : Type*} [TopologicalSpace M]
    {g : M → ℂ} (hg : Continuous g)
    (b : ContDiffBump (0 : ℂ)) {x : M} (hx : g x = 0) :
    radialPhaseExtension b ∘ g =ᶠ[𝓝 x] g := by
  have ht : Tendsto g (𝓝 x) (𝓝 0) := hx ▸ hg.continuousAt
  exact (radialPhaseExtension_eventuallyEq b).comp_tendsto ht

end Radial

section Primitive

private theorem exists_smooth_primitive_plane {φ : RoughForm IC ℂ ℝ 2}
    (hω : IsSmoothForm IC ∞ φ) :
    ∃ θ : RoughForm IC ℂ ℝ 1, IsSmoothForm IC ∞ θ ∧ mextDeriv θ = φ := by
  let U : Opens ℂ := ⊤
  let j : U → ℂ := Subtype.val
  let i : ℂ → U := fun z ↦ ⟨z, trivial⟩
  have hj : ContMDiff IC IC ∞ j := contMDiff_subtypeVal
  have hi : ContMDiff IC IC ∞ i :=
    (ContMDiff.subtypeVal_comp_iff U i).1 contMDiff_id
  obtain ⟨β, hβ, hdβ⟩ :=
    exists_isSmoothForm_mextDeriv_eq_of_opens_complex (n := ⊤) le_top
      (show IsSmoothForm IC ∞ (mpullback IC IC j φ) from hω.mpullback (hj.of_le (by simp)))
  refine ⟨mpullback IC IC i β, hβ.mpullback (hi.of_le (by simp)), ?_⟩
  have hβ₁ : IsSmoothForm IC 1 β := hβ.of_le (by simp)
  rw [← mpullback_mextDeriv (hi.of_le (by simp))
    ((isSmoothBundleForm_def 1 β).2 hβ₁.contMDiff), hdβ,
    ← mpullback_comp (hi.mdifferentiable (by simp)) (hj.mdifferentiable (by simp))]
  exact mpullback_id _

end Primitive

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold HS ∞ M]

local instance : IsManifold (𝓡 1) ∞ (Bd M) := isManifold_boundary (n := 1) M

omit [IsManifold HS ∞ M] in
/-- The unit-circle phase of a complex function nonzero on the outward boundary. -/
def boundaryCirclePhase (g : M → ℂ) (h₀ : ∀ x : Bd M, g x.val ≠ 0) (x : Bd M) : Circle :=
  normalizeSphereMap (m := ∞) (n := 1) ⟨g x.val, h₀ x⟩

omit [IsManifold HS ∞ M] in
@[simp]
theorem coe_boundaryCirclePhase (g : M → ℂ) (h₀ : ∀ x : Bd M, g x.val ≠ 0) (x : Bd M) :
    (boundaryCirclePhase g h₀ x : ℂ) = NormedSpace.normalize (g x.val) :=
  coe_normalizeSphereMap_apply (m := ∞) (n := 1) ⟨g x.val, h₀ x⟩

/-- The actual circle phase of a boundary-nonzero smooth complex function is smooth. -/
theorem contMDiff_boundaryCirclePhase {g : M → ℂ} (hg : ContMDiff HS IC ∞ g)
    (h₀ : ∀ x : Bd M, g x.val ≠ 0) : ContMDiff (𝓡 1) (𝓡 1) ∞ (boundaryCirclePhase g h₀) := by
  let V : Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let f : (Bd M) → V := fun x ↦ ⟨g x.val, h₀ x⟩
  have hf : ContMDiff (𝓡 1) IC ∞ f :=
    (ContMDiff.subtypeVal_comp_iff V f).1 hg.comp_subtypeVal_boundary
  exact (normalizeSphereMap (m := ∞) (n := 1)).contMDiff.comp hf

variable [CompactSpace M]

private theorem exists_radialPhaseExtension_for_boundary {g : M → ℂ} (hg : Continuous g)
    (h₀ : ∀ x : Bd M, g x.val ≠ 0) :
    ∃ b : ContDiffBump (0 : ℂ), ∀ x : Bd M, b.rOut ≤ ‖g x.val‖ := by
  have hc : IsCompact (g '' (𝓡∂ 2).boundary M) :=
    ((𝓡∂ 2).isClosed_boundary (n := 1) one_ne_zero).isCompact.image hg
  have hz : (0 : ℂ) ∈ (g '' (𝓡∂ 2).boundary M)ᶜ := by
    rintro ⟨x, hx, h⟩
    exact h₀ ⟨x, hx⟩ h
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (hc.isClosed.isOpen_compl.mem_nhds hz)
  refine ⟨⟨r / 2, r, by positivity, by linarith⟩, ?_⟩
  intro x
  by_contra! h
  exact hsub (mem_ball_zero_iff.2 h) ⟨x.val, x.property, rfl⟩

variable [T2Space M]

local instance : IsManifold (𝓡 1) 1 ((𝓡∂ (1 + 1)).boundary M) :=
  isManifold_boundary (n := 1) M

private theorem stokes_pullback_eq_boundary_degree
    (o : Manifold.Orientation HS M (Fin 2)) {F : M → ℂ} (hF : ContMDiff HS IC ∞ F)
    {γ : (Bd M) → Circle} (hγ : ContMDiff (𝓡 1) (𝓡 1) ∞ γ)
    (hγF : F ∘ (Subtype.val : (Bd M) → M) = (fun z : Circle ↦ (z : ℂ)) ∘ γ)
    {θ : RoughForm IC ℂ ℝ 1} (hθ : IsSmoothForm IC ∞ θ) :
    integralTopForm o (mpullback HS IC F (mextDeriv θ)) =
      degree (I := 𝓡 1) (J := 𝓡 1) (boundaryOrientation o) circleOrientation γ *
        integralTopForm circleOrientation (mpullback (𝓡 1) IC (fun z : Circle ↦ (z : ℂ)) θ) := by
  let p : Circle → ℂ := fun z ↦ (z : ℂ)
  have hp : ContMDiff (𝓡 1) IC ∞ p := contMDiff_coe_sphere
  have hval : MDifferentiable (𝓡 1) HS (Subtype.val : (Bd M) → M) :=
    (isImmersion_subtypeVal_boundary (k := 1) M).contMDiff.mdifferentiable one_ne_zero
  have hθ₁ : IsSmoothForm IC 1 θ := hθ.of_le (by simp)
  rw [mpullback_mextDeriv (hF.of_le (by simp))
    ((isSmoothBundleForm_def 1 θ).2 hθ₁.contMDiff),
    integralTopForm_mextDeriv o (hθ₁.mpullback (hF.of_le (by simp)))
      (isClosed_tsupport _).isCompact,
    boundaryRestriction_eq_mpullback, ← mpullback_comp hval (hF.mdifferentiable (by simp)), hγF,
    mpullback_comp (hγ.mdifferentiable (by simp)) (hp.mdifferentiable (by simp))]
  let : CompactSpace (Bd M) :=
    isCompact_iff_compactSpace.1 ((𝓡∂ 2).isClosed_boundary (n := 1) one_ne_zero).isCompact
  exact integralTopForm_mpullback_eq_degree_mul _ _ hγ hγ.continuous.isProperMap
    (hθ.mpullback (hp.of_le (by simp))) (isClosed_tsupport _).isCompact

end Surface

section UnitDisc

local notation "Disc" => Metric.closedBall (0 : ℂ) 1
local notation "ιD" => (Subtype.val : Disc → ℂ)
local notation "oD" => Manifold.Orientation.closedBall Complex.orientation

/-- Read the closed unit disc's existing real atlas in boundary dimension notation. -/
local instance discRealChartedSpace : ChartedSpace (EuclideanHalfSpace (1 + 1)) Disc :=
  instChartedSpaceClosedBallComplex

local instance : IsManifold (𝓡∂ (1 + 1)) ω Disc :=
  instIsManifoldClosedBallComplex

local instance : IsManifold (𝓡 1) 1 ((𝓡∂ (1 + 1)).boundary Disc) :=
  isManifold_boundary (n := 1) Disc

private theorem zero_notMem_image_disc_boundary : (0 : ℂ) ∉ ιD '' ModelWithCorners.boundary
    (I := HS) Disc := by
  rintro ⟨x, hx, h⟩
  rw [boundary_closedBall, mem_preimage, mem_sphere, dist_zero_right] at hx
  rw [h, norm_zero] at hx
  exact zero_ne_one hx

private theorem isRegularValue_disc_inclusion : IsRegularValue HS IC ιD 0 := by
  refine isRegularValue_iff.2 fun x _ ↦ isRegularPoint_iff.2 fun z ↦ ?_
  exact ⟨(subtypeValClosedBallTangentEquiv (n := 2) x).symm z,
    mfderiv_subtypeVal_closedBall_symm_apply x z⟩

private theorem degreeAtRegularValue_disc_inclusion :
    degreeAtRegularValue oD complexPlaneOrientation ιD 0 = 1 := by
  classical
  let x₀ : Disc := ⟨0, by simp⟩
  rw [degreeAtRegularValue_eq_sum (s := {x₀}) (fun x ↦ by
    rw [Finset.mem_singleton]
    exact Subtype.ext_iff), Finset.sum_singleton]
  exact orientationSign_of_isOrientationPreservingAt
    (Complex.orientation.isOrientationPreservingAt_subtypeVal_closedBall x₀)

private theorem degree_disc_boundary_circle :
    degree (I := 𝓡 1) (J := 𝓡 1) (boundaryOrientation oD) circleOrientation
      (sphereDiffeomorphBoundaryClosedBall (n := 1) (E := ℂ)).symm = 1 := by
  let d := sphereDiffeomorphBoundaryClosedBall (n := 1) (E := ℂ)
  have ho (x : Circle) :
      IsOrientationPreservingAt circleOrientation (boundaryOrientation oD) d x := by
    rw [circleOrientation_eq_sphereOrientation]
    exact isOrientationPreservingAt_sphereDiffeomorphBoundaryClosedBall Complex.orientation x
  have h := d.degree_comp_diffeomorph_of_isOrientationPreservingAt (by simp)
    circleOrientation ho d.symm
  have hcomp : (fun z : Circle ↦ d.symm (d z)) = id := funext d.symm_apply_apply
  exact h.symm.trans ((congrArg (degree circleOrientation circleOrientation) hcomp).trans
    (degree_id circleOrientation))

/-- The unit disc calibrates the primitive's integral on the positively oriented unit circle. -/
private theorem exists_nhds_integral_circle_eq_plane :
    ∃ V ∈ 𝓝 (0 : ℂ), ∀ {θ : RoughForm IC ℂ ℝ 1}, IsSmoothForm IC ∞ θ →
      IntegrableTopForm (mextDeriv θ) →
      _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) (mextDeriv θ) ⊆ V →
      integralTopForm circleOrientation (mpullback (𝓡 1) IC (fun z : Circle ↦ (z : ℂ)) θ) =
        integralTopForm complexPlaneOrientation (mextDeriv θ) := by
  have hι : ContMDiff HS IC ∞ ιD := contMDiff_subtypeVal_closedBall
  obtain ⟨-, V, hV, h⟩ :=
    finite_preimage_and_exists_mem_nhds_integralTopForm_mpullback_eq_degreeAtRegularValue_mul
      oD complexPlaneOrientation hι isRegularValue_disc_inclusion zero_notMem_image_disc_boundary
  refine ⟨V, hV, fun {θ} hθ hθi hθV ↦ ?_⟩
  let d := sphereDiffeomorphBoundaryClosedBall (n := 1) (E := ℂ)
  have hcmp :
      ιD ∘ (Subtype.val : (Bd Disc) → Disc) = (fun z : Circle ↦ (z : ℂ)) ∘ d.symm :=
    funext fun x ↦ (sphereDiffeomorphBoundaryClosedBall_symm_apply_coe x).symm
  have hs := stokes_pullback_eq_boundary_degree oD hι (d.symm.contMDiff.of_le le_top) hcmp hθ
  rw [degree_disc_boundary_circle, Int.cast_one, one_mul] at hs
  rw [← hs, h _ hθi hθV, degreeAtRegularValue_disc_inclusion, Int.cast_one, one_mul]

end UnitDisc

section Winding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold HS ∞ M] [T2Space M] [CompactSpace M]

local instance : IsManifold (𝓡 1) 1 ((𝓡∂ (1 + 1)).boundary M) :=
  isManifold_boundary (n := 1) M

omit [T2Space M] [CompactSpace M] in
private theorem degreeAtRegularValue_radialPhaseExtension_comp
    (o : Manifold.Orientation HS M (Fin 2)) (b : ContDiffBump (0 : ℂ))
    {g : M → ℂ} (hg : Continuous g) :
    degreeAtRegularValue o complexPlaneOrientation (radialPhaseExtension b ∘ g) 0 =
      degreeAtRegularValue o complexPlaneOrientation g 0 := by
  have hpre : (radialPhaseExtension b ∘ g) ⁻¹' {0} = g ⁻¹' {0} :=
    Set.ext fun x ↦ radialPhaseExtension_eq_zero_iff b (g x)
  rw [degreeAtRegularValue_def, degreeAtRegularValue_def]
  refine finsum_mem_congr hpre fun x hx ↦ ?_
  have hxg : g x = 0 := hx
  have he := (radialPhaseExtension_comp_eventuallyEq hg b hxg).mvfderiv_eq (I := HS)
  have h : @Eq (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
      (mfderiv HS IC (radialPhaseExtension b ∘ g) x) (mfderiv HS IC g x) := by
    ext v
    exact ((mvfderiv_apply_eq_mfderiv_apply _ x v).symm.trans
      (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ ↦ L v) he)).trans
      (mvfderiv_apply_eq_mfderiv_apply _ x v)
  classical
  simp only [orientationSign_def, isOrientationPreservingAt_iff, isOrientationReversingAt_iff,
    complexPlaneOrientation, orientationAt_model, h]
  rfl

/-- The winding of the actual normalized phase around the outward boundary equals the signed
number of zeros of the smooth complex function. Regularity is required only at the zeros,
which lie in the interior by the boundary nonvanishing hypothesis. -/
theorem degree_boundaryCirclePhase_eq_signedZeroCount
    (o : Manifold.Orientation HS M (Fin 2)) {g : M → ℂ} (hg : ContMDiff HS IC ∞ g)
    (h₀ : ∀ x : Bd M, g x.val ≠ 0) (hreg : IsRegularValue HS IC g 0) :
    degree (I := 𝓡 1) (J := 𝓡 1) (boundaryOrientation o) circleOrientation
      (boundaryCirclePhase g h₀) =
      degreeAtRegularValue o complexPlaneOrientation g 0 := by
  obtain ⟨b, hb⟩ := exists_radialPhaseExtension_for_boundary hg.continuous h₀
  let F := radialPhaseExtension b ∘ g
  have hF : ContMDiff HS IC ∞ F := (contDiff_radialPhaseExtension b).contMDiff.comp hg
  have hzero (x : M) : F x = 0 ↔ g x = 0 := radialPhaseExtension_eq_zero_iff b (g x)
  have hFB : (0 : ℂ) ∉ F '' (𝓡∂ 2).boundary M := by
    rintro ⟨x, hx, h⟩
    exact h₀ ⟨x, hx⟩ ((hzero x).1 h)
  have hFR : IsRegularValue HS IC F 0 := by
    refine isRegularValue_iff.2 fun x hx ↦ ?_
    have hxg := (hzero x).1 hx
    rw [isRegularPoint_iff_surjective_mvfderiv,
      (radialPhaseExtension_comp_eventuallyEq hg.continuous b hxg).mvfderiv_eq]
    exact isRegularPoint_iff_surjective_mvfderiv.1 (isRegularValue_iff.1 hreg x hxg)
  have hphase :
      F ∘ (Subtype.val : (Bd M) → M) =
        (fun z : Circle ↦ (z : ℂ)) ∘ boundaryCirclePhase g h₀ := by
    funext x
    exact (radialPhaseExtension_eq_normalize b (hb x)).trans (coe_boundaryCirclePhase g h₀ x).symm
  obtain ⟨-, V, hV, hl⟩ :=
    finite_preimage_and_exists_mem_nhds_integralTopForm_mpullback_eq_degreeAtRegularValue_mul
      o complexPlaneOrientation hF hFR hFB
  obtain ⟨U, hU, hd⟩ := exists_nhds_integral_circle_eq_plane
  obtain ⟨φ, hφ, hφone⟩ :=
    exists_compactlySupportedClosedForms_integralTopForm_eq_one
      complexPlaneOrientation 0 (inter_mem hV hU)
  obtain ⟨θ, hθ, hθd⟩ := exists_smooth_primitive_plane φ.val.isSmoothForm
  have hφi : IntegrableTopForm φ.val.val :=
    φ.val.isSmoothForm.integrableTopForm
      ((mem_compactlySupportedForms IC).1 ((mem_compactlySupportedClosedForms IC).1 φ.property).1)
      Complex.basisOneI
  have hunit := hd hθ (hθd.symm ▸ hφi) (hθd.symm ▸ hφ.trans inter_subset_right)
  have hs := stokes_pullback_eq_boundary_degree o hF (contMDiff_boundaryCirclePhase hg h₀) hphase hθ
  rw [hunit, hθd, hl _ hφi (hφ.trans inter_subset_left), hφone, mul_one, mul_one,
    degreeAtRegularValue_radialPhaseExtension_comp o b hg.continuous] at hs
  exact_mod_cast hs.symm

end Winding

section BorderedRiemannSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [HasGroupoid M borderedHolomorphicGroupoid] [T2Space M]

attribute [local instance] ClosedUpperHalfPlane.euclideanHalfSpaceChartedSpace
  ClosedUpperHalfPlane.isManifold_euclideanHalfSpace

local instance : IsManifold (𝓡 1) 1 ((𝓡∂ (1 + 1)).boundary M) :=
  isManifold_boundary (n := 1) M

/-- The orientation of a bordered Riemann surface, read from its complex-oriented first sheet
in the Schottky double. -/
def borderedRiemannSurfaceOrientation : Manifold.Orientation HS M (Fin 2) :=
  ((complexManifoldOrientation ℂ (SchottkyDouble M)).reindex
    (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2))).pullback
    (SchottkyDouble.isSmoothEmbedding_inl_euclideanHalfSpace (n := 1) (by simp)).contMDiff
    (fun x ↦ ⟨closedUpperHalfPlaneCoordinates.symm,
      (SchottkyDouble.hasMFDerivAt_inl_euclideanHalfSpace x).mfderiv.symm⟩)
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-- On a compact bordered Riemann surface the outward boundary degree of the actual circle
phase is the finite sum of the orientation signs of the original derivative at its zeros. -/
theorem degree_boundaryCirclePhase_eq_sum_orientationSign [CompactSpace M]
    {g : M → ℂ} (hg : ContMDiff HS IC ∞ g) (h₀ : ∀ x : Bd M, g x.val ≠ 0)
    (hreg : IsRegularValue HS IC g 0) :
    ∃ hfin : (g ⁻¹' {0}).Finite,
      degree (I := 𝓡 1) (J := 𝓡 1)
          (boundaryOrientation (borderedRiemannSurfaceOrientation (M := M)))
          circleOrientation (boundaryCirclePhase g h₀) =
        ∑ x ∈ hfin.toFinset,
          orientationSign borderedRiemannSurfaceOrientation complexPlaneOrientation g x := by
  have hfin := IsRegularValue.finite_preimage
    ((borderedRiemannSurfaceOrientation (M := M)).card_eq.symm.trans
      complexPlaneOrientation.card_eq)
    hg.continuous hreg
  refine ⟨hfin, ?_⟩
  rw [degree_boundaryCirclePhase_eq_signedZeroCount _ hg h₀ hreg,
    degreeAtRegularValue_eq_sum_of_finite hfin]

end BorderedRiemannSurface

end TauCeti

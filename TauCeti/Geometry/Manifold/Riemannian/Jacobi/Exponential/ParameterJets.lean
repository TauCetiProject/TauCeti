/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Basic
public import TauCeti.Analysis.ODE.SecondOrder.ParameterJets
public import TauCeti.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Normed.MulAction
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exponential Jacobi fields in the radial parallel frame

Radial parallel transport identifies the tangent spaces along a normal radial geodesic with
its initial tangent space. The differential of the exponential map and its covariant velocity,
read in that frame, solve the ordinary Jacobi equation. The coefficient is the actual
Levi-Civita curvature tensor transported to the initial tangent space.

This gives the geometric equation used in normal-coordinate parameter estimates.
The norm of the transported curvature coefficient at each time is controlled by the
Riemann curvature norm there and the squared length of the initial radial vector.
Bounds on curvature, its first covariant derivative and the exponential differential also
control the first parameter derivative of the coefficient.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff InnerProductSpace Manifold Topology

attribute [local instance] TauCeti.OperatorNorm.operatorGroup TauCeti.OperatorNorm.operatorSpace

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {p : M} {U : Set (TangentSpace I p)}

namespace IsNormalDomain

/-- The Jacobi curvature endomorphism, pulled back by radial parallel transport. -/
def radialJacobiCurvature (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U) (t : ℝ) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  let γ := fun s : ℝ ↦ riemannianExp I M p (s • v)
  let A := (((leviCivitaConnection I M).curvatureTensor (γ t)).flip
    (curveVelocity I γ t)).flip (curveVelocity I γ t)
  (h.radialFrameCoordinates b v hlr hseg t).comp
    (A.toContinuousLinearMap.comp
      (h.radialParallelLinearMap b v hlr hseg t).toContinuousLinearMap)

/-- The pulled-back curvature applies the native curvature tensor to the transported vector. -/
theorem radialJacobiCurvature_apply (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U) (t : ℝ)
    (x : TangentSpace I p) :
    h.radialJacobiCurvature b v hlr hseg t x =
      h.radialFrameCoordinates b v hlr hseg t
        ((leviCivitaConnection I M).curvatureTensor (riemannianExp I M p (t • v))
          (h.radialParallelLinearMap b v hlr hseg t x)
          (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t)
          (curveVelocity I (fun s : ℝ ↦ riemannianExp I M p (s • v)) t)) := by
  rfl

/-- The radial Jacobi curvature operator has norm at most the full curvature norm at
`exp (t • x)` at time `t`, multiplied by the squared norm of the initial radial vector. -/
theorem norm_radialJacobiCurvature_le (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l < r)
    {x : TangentSpace I p}
    (h0 : 0 ∈ Icc l r) (hseg : ∀ s ∈ Icc l r, s • x ∈ U) {t : ℝ} (ht : t ∈ Icc l r) :
    ‖h.radialJacobiCurvature b x hlr.le hseg t‖ ≤
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • x)) * ‖x‖ ^ 2 := by
  let cov := leviCivitaConnection I M
  let q := riemannianExp I M p (t • x)
  let P := h.radialParallelIsometry b x hlr hseg h0 ht
  let K := cov.riemannCurvatureNorm q
  have hK : 0 ≤ K := cov.riemannCurvatureNorm_nonneg q
  have hP (u : TangentSpace I p) : h.radialParallelLinearMap b x hlr.le hseg t u = P u :=
    (h.radialParallelIsometry_apply b x hlr hseg h0 ht u).symm
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (sq_nonneg _)) fun w ↦ ?_
  rw [radialJacobiCurvature_apply, h.norm_radialFrameCoordinates b x hlr hseg h0 ht,
    ← h.radialParallelLinearMap_radial b x hlr hseg h0 ht]
  simp only [hP]
  let R := cov.curvatureTensor q (P w) (P x) (P x)
  have hN : ‖innerSL ℝ R‖ ≤ K * ‖x‖ ^ 2 * ‖w‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hK (sq_nonneg _)) (norm_nonneg _)) fun a ↦ ?_
    have hR := cov.abs_riemannCurvatureTensor_le q (P w) (P x) (P x) a
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    simp only [CovariantDerivative.riemannCurvatureTensor_apply, P.norm_map] at hR
    calc
      _ ≤ K * ‖w‖ * ‖x‖ * ‖x‖ * ‖a‖ := hR
      _ = _ := by ring
  simpa only [innerSL_apply_norm, R] using hN

/-- The differential of the radial exponential variation, read in the parallel frame. -/
def radialJacobiPosition (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U) (t : ℝ) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  (h.radialFrameCoordinates b v hlr hseg t).comp
    ((mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v)).comp
      (t • ContinuousLinearMap.id ℝ (TangentSpace I p)))

/-- The position operator is the parallel-frame reading of the native exponential Jacobi field. -/
theorem radialJacobiPosition_apply (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U)
    (t : ℝ) (w : TangentSpace I p) :
    h.radialJacobiPosition b v hlr hseg t w =
      h.radialFrameCoordinates b v hlr hseg t
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w)) := by
  rfl

/-- The covariant velocity of the exponential Jacobi operator in radial parallel coordinates. -/
def radialJacobiVelocity (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U) (t : ℝ) :
    TangentSpace I p →L[ℝ] TangentSpace I p :=
  ∑ i, InnerProductSpace.rankOne ℝ
    (h.radialFrameCoordinates b v hlr hseg t
      (alongCurveWithin (leviCivitaConnection I M)
        (fun s : ℝ ↦ riemannianExp I M p (s • v))
        (fun s ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (s • v) (s • b i))
        (geodesicInterval I M p v) t)) (b i)

/-- Each velocity column is the native covariant derivative of its exponential Jacobi field. -/
theorem radialJacobiVelocity_apply_basis (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U) (t : ℝ) (i : ι) :
    h.radialJacobiVelocity b v hlr hseg t (b i) =
      h.radialFrameCoordinates b v hlr hseg t
        (alongCurveWithin (leviCivitaConnection I M)
          (fun s : ℝ ↦ riemannianExp I M p (s • v))
          (fun s ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
            (s • v) (s • b i)) (geodesicInterval I M p v) t) := by
  simp [radialJacobiVelocity, InnerProductSpace.rankOne_apply,
    orthonormal_iff_ite.mp b.orthonormal]

/-- The exponential Jacobi operator starts at zero. -/
@[simp]
theorem radialJacobiPosition_zero (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U) :
    h.radialJacobiPosition b v hlr hseg 0 = 0 := by
  simp only [radialJacobiPosition, zero_smul ℝ (ContinuousLinearMap.id ℝ (TangentSpace I p))]
  exact ContinuousLinearMap.comp_zero
    ((h.radialFrameCoordinates b v hlr hseg 0).comp
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (0 • v)))

/-- The initial covariant velocity of the exponential Jacobi operator is the identity. -/
@[simp]
theorem radialJacobiVelocity_zero (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U) :
    h.radialJacobiVelocity b v hlr hseg 0 = ContinuousLinearMap.id ℝ (TangentSpace I p) := by
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  -- Evaluating the coerced continuous linear map exposes the basis-vector identity.
  change h.radialJacobiVelocity b v hlr hseg 0 (b i) = b i
  rw [radialJacobiVelocity_apply_basis, radialFrameCoordinates_apply]
  have hbase : riemannianExp I M p ((0 : ℝ) • v) = p := by
    rw [zero_smul, riemannianExp_zero]
  have hinner (j : ι) := congrArg
    (fun q : M ↦ @inner ℝ (TangentSpace I q) _ (b j) (b i)) hbase
  simp only [radialParallelLinearMap_apply_zero,
    alongCurveWithin_mfderiv_riemannianExp_zero, hinner]
  exact b.sum_repr' (b i)

/-- The first ordinary equation for each column of the radial exponential Jacobi operator. -/
theorem hasDerivAt_radialJacobiPosition_apply_basis (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U) {t : ℝ}
    (ht : t ∈ Icc l r) (i : ι) :
    HasDerivAt (fun s ↦ h.radialJacobiPosition b v hlr hseg s (b i))
      (h.radialJacobiVelocity b v hlr hseg t (b i)) t := by
  let γ := fun s : ℝ ↦ riemannianExp I M p (s • v)
  let J := fun s : ℝ ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
    (s • v) (s • b i)
  have hmem : t ∈ geodesicInterval I M p v :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr (h.subset_expDomain (hseg t ht))
  have hJ := isJacobiFieldOn_mfderiv_riemannianExp p v (b i)
  have hcoord := differentiableAt_sectionCoord γ J
    ((hJ.contMDiffOn.contMDiffAt
      (isOpen_geodesicInterval.mem_nhds hmem)).mdifferentiableAt (by norm_num))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hd := h.hasDerivAt_radialFrameCoordinates b v hlr hseg ht hcoord
  rw [radialJacobiVelocity_apply_basis,
    alongCurveWithin_of_mem_nhds _ _ _ (isOpen_geodesicInterval.mem_nhds hmem)]
  simpa only [radialJacobiPosition_apply] using hd

/-- The second ordinary Jacobi equation follows from the native curvature equation. -/
theorem hasDerivAt_radialJacobiVelocity_apply_basis (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l < r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U)
    (h0 : 0 ∈ Icc l r) {t : ℝ} (ht : t ∈ Icc l r) (i : ι) :
    HasDerivAt (fun s ↦ h.radialJacobiVelocity b v hlr.le hseg s (b i))
      (-(h.radialJacobiCurvature b v hlr.le hseg t)
        (h.radialJacobiPosition b v hlr.le hseg t (b i))) t := by
  let γ := fun s : ℝ ↦ riemannianExp I M p (s • v)
  let J := fun s : ℝ ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
    (s • v) (s • b i)
  have hmem : t ∈ geodesicInterval I M p v :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr (h.subset_expDomain (hseg t ht))
  have hJ := isJacobiFieldOn_mfderiv_riemannianExp p v (b i)
  have hcoord := differentiableAt_sectionCoord γ _
    ((hJ.contMDiffOn_alongCurveWithin.contMDiffAt
      (isOpen_geodesicInterval.mem_nhds hmem)).mdifferentiableAt (by norm_num))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hd := h.hasDerivAt_radialFrameCoordinates b v hlr.le hseg ht hcoord
  have hDD := hJ.alongCurveWithin_alongCurveWithin_eq hmem
  rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_geodesicInterval.mem_nhds hmem),
    curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds hmem)] at hDD
  rw [hDD, map_neg] at hd
  have hR : h.radialJacobiCurvature b v hlr.le hseg t
      (h.radialJacobiPosition b v hlr.le hseg t (b i)) =
      h.radialFrameCoordinates b v hlr.le hseg t
        ((leviCivitaConnection I M).curvatureTensor (γ t) (J t)
          (curveVelocity I γ t) (curveVelocity I γ t)) := by
    rw [radialJacobiCurvature_apply, radialJacobiPosition_apply,
      h.radialParallelLinearMap_radialFrameCoordinates b v hlr hseg h0 ht]
  simpa only [radialJacobiVelocity_apply_basis, hR] using hd

/-- The exponential Jacobi position as a function of time and initial ray velocity.
Its value is zero outside the rays whose prescribed segment stays in the normal domain. -/
def radialJacobiPositionFamily (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    (z : ℝ × TangentSpace I p) : TangentSpace I p →L[ℝ] TangentSpace I p := by
  classical
  exact if hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U then
    h.radialJacobiPosition b z.2 hlr hseg z.1 else 0

/-- The exponential Jacobi velocity as a function of time and initial ray velocity.
Its value is zero outside the prescribed normal-ray domain. -/
def radialJacobiVelocityFamily (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    (z : ℝ × TangentSpace I p) : TangentSpace I p →L[ℝ] TangentSpace I p := by
  classical
  exact if hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U then
    h.radialJacobiVelocity b z.2 hlr hseg z.1 else 0

/-- Transported curvature as a function of time and initial ray velocity.
Its value is zero outside the prescribed normal-ray domain. -/
def radialJacobiCurvatureFamily (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    (z : ℝ × TangentSpace I p) : TangentSpace I p →L[ℝ] TangentSpace I p := by
  classical
  exact if hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U then
    h.radialJacobiCurvature b z.2 hlr hseg z.1 else 0

/-- On a normal ray the position family is the geometric Jacobi position. -/
@[simp]
theorem radialJacobiPositionFamily_eq (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    {z : ℝ × TangentSpace I p} (hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U) :
    h.radialJacobiPositionFamily b hlr z = h.radialJacobiPosition b z.2 hlr hseg z.1 := by
  simp only [radialJacobiPositionFamily, dite_eq_left hseg]

/-- The position family is zero when the prescribed segment leaves the normal domain. -/
@[simp]
theorem radialJacobiPositionFamily_eq_zero (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    {z : ℝ × TangentSpace I p} (hseg : ∃ s, l ≤ s ∧ s ≤ r ∧ s • z.2 ∉ U) :
    h.radialJacobiPositionFamily b hlr z = 0 := by
  have hnot : ¬ ∀ s ∈ Icc l r, s • z.2 ∈ U := by
    obtain ⟨s, hls, hsr, hs⟩ := hseg
    exact fun h ↦ hs (h s ⟨hls, hsr⟩)
  simp only [radialJacobiPositionFamily, dite_eq_right hnot]

/-- On a normal ray the velocity family is the geometric Jacobi velocity. -/
@[simp]
theorem radialJacobiVelocityFamily_eq (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    {z : ℝ × TangentSpace I p} (hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U) :
    h.radialJacobiVelocityFamily b hlr z = h.radialJacobiVelocity b z.2 hlr hseg z.1 := by
  simp only [radialJacobiVelocityFamily, dite_eq_left hseg]

/-- The velocity family is zero when the prescribed segment leaves the normal domain. -/
@[simp]
theorem radialJacobiVelocityFamily_eq_zero (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    {z : ℝ × TangentSpace I p} (hseg : ∃ s, l ≤ s ∧ s ≤ r ∧ s • z.2 ∉ U) :
    h.radialJacobiVelocityFamily b hlr z = 0 := by
  have hnot : ¬ ∀ s ∈ Icc l r, s • z.2 ∈ U := by
    obtain ⟨s, hls, hsr, hs⟩ := hseg
    exact fun h ↦ hs (h s ⟨hls, hsr⟩)
  simp only [radialJacobiVelocityFamily, dite_eq_right hnot]

/-- On a normal ray the curvature family is the actual transported curvature tensor. -/
@[simp]
theorem radialJacobiCurvatureFamily_eq (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    {z : ℝ × TangentSpace I p} (hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U) :
    h.radialJacobiCurvatureFamily b hlr z = h.radialJacobiCurvature b z.2 hlr hseg z.1 := by
  simp only [radialJacobiCurvatureFamily, dite_eq_left hseg]

/-- The curvature family is zero when the prescribed segment leaves the normal domain. -/
@[simp]
theorem radialJacobiCurvatureFamily_eq_zero (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    {z : ℝ × TangentSpace I p} (hseg : ∃ s, l ≤ s ∧ s ≤ r ∧ s • z.2 ∉ U) :
    h.radialJacobiCurvatureFamily b hlr z = 0 := by
  have hnot : ¬ ∀ s ∈ Icc l r, s • z.2 ∈ U := by
    obtain ⟨s, hls, hsr, hs⟩ := hseg
    exact fun h ↦ hs (h s ⟨hls, hsr⟩)
  simp only [radialJacobiCurvatureFamily, dite_eq_right hnot]

/-- The constructed radial exponential Jacobi family satisfies its ordinary operator equation.
Only differentiability of the concrete coefficient readings is assumed; the equation is derived
from the geometric Jacobi equation and radial parallel transport. -/
theorem radialJacobiFamily_timeFDeriv (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l < r)
    (h0 : 0 ∈ Icc l r) {z : ℝ × TangentSpace I p} (ht : z.1 ∈ Icc l r)
    (hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U)
    (hJ : DifferentiableAt ℝ (h.radialJacobiPositionFamily b hlr.le) z)
    (hV : DifferentiableAt ℝ (h.radialJacobiVelocityFamily b hlr.le) z) :
    timeFDeriv (h.radialJacobiPositionFamily b hlr.le) z.1 z.2 =
        h.radialJacobiVelocityFamily b hlr.le z ∧
      timeFDeriv (h.radialJacobiVelocityFamily b hlr.le) z.1 z.2 =
        -(h.radialJacobiCurvatureFamily b hlr.le z).comp
          (h.radialJacobiPositionFamily b hlr.le z) := by
  constructor
  · apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    have hd := (hasDerivAt_parameterCurve hJ).clm_apply (hasDerivAt_const z.1 (b i))
    simp only [map_zero, add_zero] at hd
    have heq : (fun s ↦ h.radialJacobiPositionFamily b hlr.le (s, z.2) (b i)) =
        fun s ↦ h.radialJacobiPosition b z.2 hlr.le hseg s (b i) := by
      funext s
      rw [h.radialJacobiPositionFamily_eq b hlr.le (z := (s, z.2)) hseg]
    rw [heq] at hd
    rw [h.radialJacobiVelocityFamily_eq b hlr.le (z := z) hseg]
    exact hd.unique (h.hasDerivAt_radialJacobiPosition_apply_basis b z.2 hlr.le hseg ht i)
  · apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro i
    have hd := (hasDerivAt_parameterCurve hV).clm_apply (hasDerivAt_const z.1 (b i))
    simp only [map_zero, add_zero] at hd
    have heq : (fun s ↦ h.radialJacobiVelocityFamily b hlr.le (s, z.2) (b i)) =
        fun s ↦ h.radialJacobiVelocity b z.2 hlr.le hseg s (b i) := by
      funext s
      rw [h.radialJacobiVelocityFamily_eq b hlr.le (z := (s, z.2)) hseg]
    rw [heq] at hd
    rw [h.radialJacobiCurvatureFamily_eq b hlr.le hseg,
      h.radialJacobiPositionFamily_eq b hlr.le hseg]
    exact hd.unique
      (h.hasDerivAt_radialJacobiVelocity_apply_basis b z.2 hlr hseg h0 ht i)

private theorem radialJacobiFamily_initialJet_le (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l ≤ r)
    {W : Set (ℝ × TangentSpace I p)} (hW : IsOpen W) {q : TangentSpace I p}
    (hq : (0, q) ∈ W)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q ↦
      (h.radialJacobiPositionFamily b hlr (0, q),
        h.radialJacobiVelocityFamily b hlr (0, q))) q‖ ≤ 1 := by
  have heq : (fun q ↦ (h.radialJacobiPositionFamily b hlr (0, q),
        h.radialJacobiVelocityFamily b hlr (0, q))) =ᶠ[𝓝 q]
      fun _ ↦ ((0 : TangentSpace I p →L[ℝ] TangentSpace I p),
        ContinuousLinearMap.id ℝ (TangentSpace I p)) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hW.mem_nhds hq)] with q' hq'
    -- The continuity API presents this as membership in the time-zero slice's preimage.
    change (0, q') ∈ W at hq'
    rw [h.radialJacobiPositionFamily_eq b hlr (z := (0, q')) (hWseg _ hq'),
      h.radialJacobiVelocityFamily_eq b hlr (hWseg _ hq'),
      radialJacobiPosition_zero, radialJacobiVelocity_zero]
  rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds]
  by_cases hj : j = 0
  · subst j
    simp only [norm_iteratedFDeriv_zero]
    rw [Prod.norm_def]
    exact max_le (by
      calc ‖(0 : TangentSpace I p →L[ℝ] TangentSpace I p)‖ = 0 :=
          ContinuousLinearMap.opNorm_zero
        _ ≤ 1 := zero_le_one) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))
  · simp only [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
    exact zero_le_one

/-- Parameter jets of the constructed exponential Jacobi operator and its covariant velocity
are controlled by the parameter jets of actual transported curvature. This is a geometric
application of the operator Jacobi estimate, with its ODE and constant initial data proved here. -/
theorem norm_iteratedFDeriv_radialJacobiFamily_le (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l < r)
    (n : ℕ) {W : Set (ℝ × TangentSpace I p)} (hW : IsOpen W)
    {q : TangentSpace I p} (hqW : ∀ s ∈ Icc (0 : ℝ) 1, (s, q) ∈ W)
    (hWtime : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U)
    (hR : ContDiffOn ℝ n (h.radialJacobiCurvatureFamily b hlr.le) W)
    (hJ : ContDiffOn ℝ (n + 1) (h.radialJacobiPositionFamily b hlr.le) W)
    (hV : ContDiffOn ℝ (n + 1) (h.radialJacobiVelocityFamily b hlr.le) W)
    {C : ℝ} (hbound : ∀ j ≤ n, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j (fun q ↦ h.radialJacobiCurvatureFamily b hlr.le (s, q)) q‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun q ↦ (h.radialJacobiPositionFamily b hlr.le (1, q),
      h.radialJacobiVelocityFamily b hlr.le (1, q))) q‖ ≤
      Real.exp ((2 : ℝ) ^ n * max 1 C) := by
  have h0W := hqW 0 ⟨le_rfl, zero_le_one⟩
  have h0 := hWtime _ h0W
  have hode := fun z hz ↦ h.radialJacobiFamily_timeFDeriv b hlr h0
    (hWtime z hz) (hWseg z hz)
    ((hJ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
    ((hV.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
  have hb := TauCeti.norm_iteratedFDeriv_le_exp_of_operatorJacobiODE n
    (a := 0) (b := 1) (t₀ := 0) (D := 1) ⟨le_rfl, zero_le_one⟩ hW hqW hR hJ hV
    (fun z hz ↦ (hode z hz).1) (fun z hz ↦ (hode z hz).2)
    (fun j _ ↦ h.radialJacobiFamily_initialJet_le b hlr.le hW h0W hWseg j) hbound
    ⟨zero_le_one, le_rfl⟩
  simpa only [one_mul, sub_zero, abs_one, mul_one] using hb

/-- The radial-coframe reading of the differential of the exponential map has exponentially
bounded parameter jets when the concrete Jacobi coefficient jets are controlled. -/
theorem norm_iteratedFDeriv_radialJacobiPositionFamily_le (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) {l r : ℝ} (hlr : l < r)
    (n : ℕ) {W : Set (ℝ × TangentSpace I p)} (hW : IsOpen W)
    {q : TangentSpace I p} (hqW : ∀ s ∈ Icc (0 : ℝ) 1, (s, q) ∈ W)
    (hWtime : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U)
    (hR : ContDiffOn ℝ n (h.radialJacobiCurvatureFamily b hlr.le) W)
    (hJ : ContDiffOn ℝ (n + 1) (h.radialJacobiPositionFamily b hlr.le) W)
    (hV : ContDiffOn ℝ (n + 1) (h.radialJacobiVelocityFamily b hlr.le) W)
    {C : ℝ} (hbound : ∀ j ≤ n, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j (fun q ↦ h.radialJacobiCurvatureFamily b hlr.le (s, q)) q‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun q ↦ h.radialJacobiPositionFamily b hlr.le (1, q)) q‖ ≤
      Real.exp ((2 : ℝ) ^ n * max 1 C) := by
  have h1W := hqW 1 ⟨zero_le_one, le_rfl⟩
  have hb := h.norm_iteratedFDeriv_radialJacobiFamily_le b hlr n hW hqW
    hWtime hWseg hR hJ hV hbound
  rw [iteratedFDeriv_prodMk (hJ.contDiffAt_timeSlice hW h1W)
    (hV.contDiffAt_timeSlice hW h1W) (by exact_mod_cast Nat.le_succ n),
    ContinuousMultilinearMap.opNorm_prod] at hb
  exact (le_max_left _ _).trans hb

/-- The actual radial Jacobi position has its constructed velocity as operator derivative. -/
theorem hasDerivAt_radialJacobiPosition (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l ≤ r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U)
    {t : ℝ} (ht : t ∈ Icc l r) :
    HasDerivAt (h.radialJacobiPosition b v hlr hseg)
      (h.radialJacobiVelocity b v hlr hseg t) t := by
  apply TauCeti.hasDerivAt_clm_apply.mpr
  intro x
  rw [← b.sum_repr' x]
  simp only [map_sum, map_smul]
  exact HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (h.hasDerivAt_radialJacobiPosition_apply_basis b v hlr hseg ht i).const_smul _

/-- The constructed velocity satisfies the actual ordinary operator Jacobi equation. -/
theorem hasDerivAt_radialJacobiVelocity (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (v : TangentSpace I p)
    {l r : ℝ} (hlr : l < r) (hseg : ∀ s ∈ Icc l r, s • v ∈ U)
    (h0 : 0 ∈ Icc l r) {t : ℝ} (ht : t ∈ Icc l r) :
    HasDerivAt (h.radialJacobiVelocity b v hlr.le hseg)
      (-((h.radialJacobiCurvature b v hlr.le hseg t).comp
        (h.radialJacobiPosition b v hlr.le hseg t))) t := by
  apply TauCeti.hasDerivAt_clm_apply.mpr
  intro x
  rw [← b.sum_repr' x]
  simp only [map_sum, map_smul, neg_apply, ContinuousLinearMap.comp_apply,
    Finset.sum_neg_distrib, smul_neg]
  simpa only [Pi.smul_apply, smul_neg, Finset.sum_neg_distrib] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (h.hasDerivAt_radialJacobiVelocity_apply_basis b v hlr hseg h0 ht i).const_smul
        ⟪b i, x⟫_ℝ

local notation "V" => TangentSpace I p
local notation "∇" => leviCivitaConnection I M

variable (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))

/-- The Jacobi coefficient consists of the transported curvature components with the same
initial velocity in both of its radial slots. -/
theorem inner_radialJacobiCurvature_eq_radialCurvatureComponent (x a u : V)
    {l r : ℝ} (hlr : l < r) (h0 : 0 ∈ Icc l r) (hs : ∀ t ∈ Icc l r, t • x ∈ U)
    {t : ℝ} (ht : t ∈ Icc l r) :
    ⟪h.radialJacobiCurvature b x hlr.le hs t u, a⟫_ℝ =
      h.radialCurvatureComponent b a u x x (t • x) := by
  let P := h.radialParallelIsometry b x hlr hs h0 ht
  rw [radialJacobiCurvature_apply, h.radialFrameCoordinates_eq_symm b x hlr hs h0 ht,
    P.symm.inner_map_eq_flip, ← h.radialParallelLinearMap_radial b x hlr hs h0 ht,
    radialCurvatureComponent_apply, real_inner_comm]
  simp only [P, LinearIsometryEquiv.symm_symm, h.radialParallelIsometry_apply,
    ← h.radialParallelEndpoint_smul b x hs h0 ht]

private theorem hasDerivAt_radialJacobiCurvatureComponent {t : ℝ} {x : V} (hx : t • x ∈ U)
    (a u w : V) :
    HasDerivAt (fun s : ℝ ↦ h.radialCurvatureComponent b a u (x + s • w) (x + s • w)
      (t • (x + s • w)))
      (fderiv ℝ (h.radialCurvatureComponent b a u x x) (t • x) (t • w) +
        h.radialCurvatureComponent b a u x w (t • x) +
        h.radialCurvatureComponent b a u w x (t • x)) 0 := by
  let F (v z : V) (s : ℝ) := h.radialCurvatureComponent b a u v z (t • (x + s • w))
  have hpath : HasDerivAt (fun s : ℝ ↦ t • (x + s • w)) (t • w) 0 :=
    (by simpa using (hasFDerivAt_id (𝕜 := ℝ) x).hasDerivAt_add_smul_zero w :
      HasDerivAt (fun s : ℝ ↦ x + s • w) w 0).const_smul t
  have hzero : t • (x + (0 : ℝ) • w) = t • x := by simp
  have hF (v z : V) : HasDerivAt (F v z)
      (fderiv ℝ (h.radialCurvatureComponent b a u v z) (t • x) (t • w)) 0 := by
    have hf := (h.contDiffOn_radialCurvatureComponent b a u v z).contDiffAt (h.isOpen.mem_nhds hx)
    have hg := hf.differentiableAt (by simp) |>.hasFDerivAt
    exact hg.comp_hasDerivAt_of_eq 0 hpath hzero.symm
  have hlinear (v z : V) : HasDerivAt (fun s : ℝ ↦ s * F v z s) (F v z 0) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul (hF v z)
  have hquadratic : HasDerivAt (fun s : ℝ ↦ s * (s * F w w s)) 0 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).fun_mul (hlinear w w)
  convert (((hF x x).add (hlinear x w)).add (hlinear w x)).add hquadratic using 1
  · ext s
    simp only [F, Pi.add_apply, radialCurvatureComponent_add_v, radialCurvatureComponent_add_z,
      radialCurvatureComponent_smul_v, radialCurvatureComponent_smul_z]
    ring
  · simp only [F, zero_smul, add_zero]

private theorem hasDerivAt_inner_radialJacobiCurvatureFamily
    {l r : ℝ} (hlr : l < r) (h0 : 0 ∈ Icc l r) {t : ℝ} (ht : t ∈ Icc l r)
    {x : V} (hs : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc l r, s • y ∈ U) (a u w : V) :
    HasDerivAt (fun s : ℝ ↦
      ⟪h.radialJacobiCurvatureFamily b hlr.le (t, x + s • w) u, a⟫_ℝ)
      (fderiv ℝ (h.radialCurvatureComponent b a u x x) (t • x) (t • w) +
        h.radialCurvatureComponent b a u x w (t • x) +
        h.radialCurvatureComponent b a u w x (t • x)) 0 := by
  have hx : t • x ∈ U := mem_of_mem_nhds hs t ht
  apply (h.hasDerivAt_radialJacobiCurvatureComponent b hx a u w).congr_of_eventuallyEq
  have hf : Tendsto (fun s : ℝ ↦ x + s • w) (𝓝 0) (𝓝 x) := by
    have hh : Tendsto (fun s : ℝ ↦ x + s • w) (𝓝 0) (𝓝 (x + (0 : ℝ) • w)) :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa only [zero_smul, add_zero] using hh
  filter_upwards [hf.eventually hs] with s hs'
  rw [h.radialJacobiCurvatureFamily_eq b hlr.le hs',
    h.inner_radialJacobiCurvature_eq_radialCurvatureComponent b _ _ _ hlr h0 hs' ht]

private theorem inner_fderiv_radialJacobiCurvatureFamily_apply
    {l r : ℝ} (hlr : l < r) (h0 : 0 ∈ Icc l r) {t : ℝ} (ht : t ∈ Icc l r)
    {x : V} (hs : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc l r, s • y ∈ U)
    (hd : DifferentiableAt ℝ (fun y ↦ h.radialJacobiCurvatureFamily b hlr.le (t, y)) x)
    (a u w : V) :
    ⟪fderiv ℝ (fun y ↦ h.radialJacobiCurvatureFamily b hlr.le (t, y)) x w u, a⟫_ℝ =
      fderiv ℝ (h.radialCurvatureComponent b a u x x) (t • x) (t • w) +
        h.radialCurvatureComponent b a u x w (t • x) +
        h.radialCurvatureComponent b a u w x (t • x) := by
  let F := fun y : V ↦ h.radialJacobiCurvatureFamily b hlr.le (t, y)
  let L : (V →L[ℝ] V) →L[ℝ] ℝ := (innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ V u)
  have hL : HasFDerivAt (L ∘ F) (L.comp (fderiv ℝ F x)) x :=
    L.hasFDerivAt.comp x hd.hasFDerivAt
  have heq := hL.apply_eq_of_hasDerivAt_add_smul (v := w)
    (h.hasDerivAt_inner_radialJacobiCurvatureFamily b hlr h0 ht hs a u w)
    (by simp [L, F, real_inner_comm a])
  simpa only [L, F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    innerSL_apply_apply, real_inner_comm a] using heq

private theorem abs_radialJacobiVariation_le {x : V} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : t • x ∈ U) (a u w : V)
    {K A D : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∇.riemannCurvatureNorm
      (riemannianExp I M p (s • x)) ≤ K)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : V,
      ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (s • x) w‖ ≤ A * ‖w‖)
    (hD : ∀ d a₁ a₂ a₃ : TangentSpace I (riemannianExp I M p (t • x)),
      ‖∇.derivCurvatureTensor ∇ (riemannianExp I M p (t • x)) d a₁ a₂ a₃‖ ≤
        D * ‖d‖ * ‖a₁‖ * ‖a₂‖ * ‖a₃‖) :
    |fderiv ℝ (h.radialCurvatureComponent b a u x x) (t • x) (t • w) +
      h.radialCurvatureComponent b a u x w (t • x) +
      h.radialCurvatureComponent b a u w x (t • x)| ≤
      ((D * A + 2 * K ^ 2 * A * ‖x‖) * ‖x‖ ^ 2 + 2 * K * ‖x‖) * ‖w‖ * ‖u‖ * ‖a‖ := by
  by_cases hw : w = 0
  · simp [hw]
  let : Nontrivial V := nontrivial_of_ne _ _ hw
  have hD₀ := ∇.nonneg_of_norm_derivCurvatureTensor_le (p := p) ∇ hD
  have hA₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA t ht w)) (norm_pos_iff.mpr hw)
  have hKt : ∀ s ∈ Icc (0 : ℝ) 1, ∇.riemannCurvatureNorm
      (riemannianExp I M p (s • (t • x))) ≤ K := fun s hs ↦ by
    rw [smul_smul]
    exact hK (s * t) (unitInterval.mul_mem hs ht)
  have hAt : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (s • (t • x)) (t • w)‖ ≤ A * ‖t • w‖ :=
    fun s hs ↦ by
    exact (congrArg (fun q : V ↦ ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) q (t • w)‖)
      (smul_smul s t x)).trans_le (hA (s * t) (unitInterval.mul_mem hs ht) (t • w))
  have hsmul (v : V) : ‖t • v‖ ≤ ‖v‖ :=
    norm_smul_le_of_norm_le_one ((Real.norm_of_nonneg ht.1).trans_le ht.2) v
  have hb₁ := h.abs_fderiv_radialCurvatureComponent_le b hx (t • w) a u x x hKt hAt hD
  have hb₂ := h.abs_radialCurvatureComponent_le b hx (hK t ht) a u x w
  have hb₃ := h.abs_radialCurvatureComponent_le b hx (hK t ht) a u w x
  calc
    _ ≤ (D * A + 2 * K ^ 2 * A * ‖t • x‖) * ‖t • w‖ * ‖a‖ * ‖u‖ * ‖x‖ * ‖x‖ +
        K * ‖a‖ * ‖u‖ * ‖x‖ * ‖w‖ + K * ‖a‖ * ‖u‖ * ‖w‖ * ‖x‖ :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb₁ hb₂)) hb₃)
    _ ≤ (D * A + 2 * K ^ 2 * A * ‖x‖) * ‖w‖ * ‖a‖ * ‖u‖ * ‖x‖ * ‖x‖ +
        K * ‖a‖ * ‖u‖ * ‖x‖ * ‖w‖ + K * ‖a‖ * ‖u‖ * ‖w‖ * ‖x‖ := by gcongr <;> apply hsmul
    _ = _ := by ring

/-- Bounds on curvature, its first covariant derivative, and the exponential differential
along the ray control the derivative of the Jacobi coefficient with respect to initial
velocity. The two velocity slots contribute the term linear in `‖x‖`. -/
theorem norm_fderiv_radialJacobiCurvatureFamily_le {l r : ℝ} (hlr : l < r)
    (h0 : 0 ∈ Icc l r) {x : V} {t : ℝ} (htlr : t ∈ Icc l r) (ht : t ∈ Icc (0 : ℝ) 1)
    (hseg : ∀ s ∈ Icc l r, s • x ∈ U)
    {K A D : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∇.riemannCurvatureNorm
      (riemannianExp I M p (s • x)) ≤ K)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w : V,
      ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (s • x) w‖ ≤ A * ‖w‖)
    (hD : ∀ d a₁ a₂ a₃ : TangentSpace I (riemannianExp I M p (t • x)),
      ‖∇.derivCurvatureTensor ∇ (riemannianExp I M p (t • x)) d a₁ a₂ a₃‖ ≤
        D * ‖d‖ * ‖a₁‖ * ‖a₂‖ * ‖a₃‖) :
    @Norm.norm _ ContinuousLinearMap.hasOpNorm
      (fderiv ℝ (fun y : V ↦ h.radialJacobiCurvatureFamily b hlr.le (t, y)) x) ≤
      (D * A + 2 * K ^ 2 * A * ‖x‖) * ‖x‖ ^ 2 + 2 * K * ‖x‖ := by
  let F := fun y : V ↦ h.radialJacobiCurvatureFamily b hlr.le (t, y)
  let B := (D * A + 2 * K ^ 2 * A * ‖x‖) * ‖x‖ ^ 2 + 2 * K * ‖x‖
  rcases subsingleton_or_nontrivial V with hV | hV
  · have hx : x = 0 := Subsingleton.elim _ _
    simp only [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun w ↦ by simp [Subsingleton.elim w 0]
  obtain ⟨z, hz⟩ := exists_ne (0 : V)
  have hx : t • x ∈ U := hseg t htlr
  have hD₀ := ∇.nonneg_of_norm_derivCurvatureTensor_le (p := p) ∇ hD
  have hA₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA t ht z)) (norm_pos_iff.mpr hz)
  have hK₀ : 0 ≤ K := (∇.riemannCurvatureNorm_nonneg _).trans (hK t ht)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  -- The operator in the norm is the fixed-time slice of the Jacobi coefficient.
  change @Norm.norm _ ContinuousLinearMap.hasOpNorm (fderiv ℝ F x) ≤ B
  by_cases hd : DifferentiableAt ℝ F x
  swap
  · rw [fderiv_zero_of_not_differentiableAt hd, norm_zero]
    exact hB
  have hseg' : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc l r, s • y ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs ↦
      (continuous_snd.smul continuous_fst).continuousAt.preimage_mem_nhds
        (h.isOpen.mem_nhds (hseg s hs))
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun w ↦ ?_
  refine ContinuousLinearMap.opNorm_le_of_norm_inner_le (mul_nonneg hB (norm_nonneg w))
    fun u a ↦ ?_
  rw [real_inner_comm, Real.norm_eq_abs,
    h.inner_fderiv_radialJacobiCurvatureFamily_apply b hlr h0 htlr hseg' hd a u w]
  exact h.abs_radialJacobiVariation_le b ht hx a u w hK hA hD

end IsNormalDomain

end TauCeti.Manifold

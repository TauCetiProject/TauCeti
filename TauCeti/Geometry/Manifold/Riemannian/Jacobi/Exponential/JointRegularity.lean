/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Coframe
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.ParameterJets
public import TauCeti.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Joint smoothness of the exponential Jacobi families

On an open set of valid time and ray parameters, the position, covariant velocity, and
curvature coefficient of the exponential Jacobi equation are jointly smooth. These results
supply the regularity needed for jet estimates of the exponential pullback metric.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Set
open scoped ContDiff InnerProductSpace Manifold TauCeti.OperatorNorm Topology

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {p : M} {U : Set (TangentSpace I p)}

local notation "V" => TangentSpace I p
local notation "J" => 𝓘(ℝ, ℝ × V)
private abbrev scaledRay (z : ℝ × V) : V := z.1 • z.2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contDiff_scaledRay : ContDiff ℝ ∞ (scaledRay : ℝ × V → V) :=
  contDiff_fst.smul contDiff_snd

local notation "radialPoint" => (riemannianExp I M p ∘ scaledRay)
local notation "cov" => leviCivitaConnection I M

variable (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))

/-- The position operator is jointly smooth wherever an open set of parameters consists of
valid normal segments and their times. -/
theorem contDiffOn_radialJacobiPositionFamily {l r : ℝ} (h0 : 0 ∈ Icc l r)
    {W : Set (ℝ × V)} (ht : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U) :
    ContDiffOn ℝ ∞ (h.radialJacobiPositionFamily b (h0.1.trans h0.2)) W := by
  -- Supply the operator seminormed group explicitly to fix the metric used by this instance.
  have : IsBoundedSMul ℝ (V →L[ℝ] V) :=
    @NormedSpace.toIsBoundedSMul ℝ (V →L[ℝ] V) _
      ContinuousLinearMap.toSeminormedAddCommGroup ContinuousLinearMap.toNormedSpace
  have hsmooth : ContDiffOn ℝ ∞ (fun z : ℝ × V ↦
      z.1 • h.radialExponentialCoframe b (scaledRay z)) W := by
    intro z hz
    have hU := h.isOpen.mem_nhds (hseg z hz z.1 (ht z hz))
    have hf := ((h.contDiffOn_radialExponentialCoframe b).contDiffAt hU).comp
      z contDiff_scaledRay.contDiffAt
    exact (contDiff_fst.contDiffAt.smul hf).contDiffWithinAt
  apply hsmooth.congr
  intro z hz
  rw [h.radialJacobiPositionFamily_eq b (h0.1.trans h0.2) (hseg z hz),
    h.radialJacobiPosition_eq_smul_radialExponentialCoframe b z.2 (hseg z hz) h0 (ht z hz)]

include h in
private theorem contMDiffAt_radialJacobiField {z : ℝ × V} (hz : scaledRay z ∈ U) (w : V) :
    ContMDiffAt J I.tangent ∞
      (fun y ↦ TotalSpace.mk' E (radialPoint y)
        (mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (scaledRay y) (y.1 • w))) z := by
  have hF : ContMDiffAt 𝓘(ℝ, V) I ∞ (riemannianExp I M p) (scaledRay z) :=
    contMDiffAt_riemannianExp (h.subset_expDomain hz)
  exact hF.mfderiv_apply_modelSpace contDiff_scaledRay.contDiffAt
    (contDiff_fst.smul contDiff_const).contDiffAt (by simp)

include h in
private theorem alongMap_radialJacobiField_eq {z : ℝ × V} (hz : scaledRay z ∈ U) (w : V) :
    let Y := fun y : ℝ × V ↦ mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (scaledRay y) (y.1 • w)
    (cov).alongMap J radialPoint Y z (1, 0) =
      (cov).alongCurveWithin (fun s ↦ riemannianExp I M p (s • z.2))
        (fun s ↦ Y (s, z.2)) (geodesicInterval I M p z.2) z.1 := by
  obtain ⟨t, x⟩ := z
  dsimp only
  let γ := fun s : ℝ ↦ (s, x)
  let Y := fun y : ℝ × V ↦ mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (scaledRay y) (y.1 • w)
  have hγ : HasDerivAt γ (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hY := (h.contMDiffAt_radialJacobiField hz w).mdifferentiableAt (by simp)
  have hder := (cov).alongMap_curveVelocity (f := radialPoint) (γ := γ) Y
    hγ.differentiableAt.mdifferentiableAt hY
  have hm : t ∈ geodesicInterval I M p x :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr (h.subset_expDomain hz)
  rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_geodesicInterval.mem_nhds hm)]
  rw [curveVelocity_eq_deriv, hγ.deriv, Function.comp_def, Function.comp_def] at hder
  exact hder

include h in
private theorem contMDiffAt_radialJacobiFieldVelocity {z : ℝ × V} (hz : scaledRay z ∈ U) (w : V) :
    let Y := fun y : ℝ × V ↦ mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (scaledRay y) (y.1 • w)
    ContMDiffAt J I.tangent ∞
      (fun y ↦ TotalSpace.mk' E (radialPoint y) ((cov).alongMap J radialPoint Y y (1, 0))) z := by
  dsimp only
  let X : ℝ × V → TangentBundle J (ℝ × V) := fun y ↦ TotalSpace.mk' (ℝ × V) y (1, 0)
  let Y := fun y : ℝ × V ↦
    mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (scaledRay y) (y.1 • w)
  have hconst : ContMDiff J (J).tangent ∞ X :=
    contMDiff_tangentBundle_mk_modelSpace contMDiff_id contMDiff_const
  have hY : ContMDiffAt J I.tangent ∞ (fun y ↦ TotalSpace.mk' E (radialPoint y) (Y y)) z :=
    h.contMDiffAt_radialJacobiField hz w
  exact (cov).contMDiffAt_alongMap_apply (n := ∞) hY hconst.contMDiffAt

private theorem contMDiffAt_scaledRadialParallelEndpoint {z : ℝ × V}
    (hz : scaledRay z ∈ U) (a : V) :
    ContMDiffAt J I.tangent ∞ (fun y ↦ TotalSpace.mk' E (radialPoint y)
      (h.radialParallelEndpoint b (scaledRay y) a)) z := by
  exact ((h.contMDiffOn_radialParallelEndpoint_apply b a).contMDiffAt (h.isOpen.mem_nhds hz)).comp
    z contDiff_scaledRay.contMDiff.contMDiffAt

private theorem radialJacobiVelocityFamily_apply_eq {l r : ℝ} (h0 : 0 ∈ Icc l r)
    {z : ℝ × V} (ht : z.1 ∈ Icc l r) (hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U) (w : V) :
    let Y := fun (i : ι) (y : ℝ × V) ↦
      mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (scaledRay y) (y.1 • b i)
    h.radialJacobiVelocityFamily b (h0.1.trans h0.2) z w =
      ∑ i : ι, ∑ j : ι, (⟪b i, w⟫_ℝ * ⟪h.radialParallelEndpoint b (scaledRay z) (b j),
        (cov).alongMap J radialPoint (Y i) z (1, 0)⟫_ℝ) • b j := by
  dsimp only
  rw [h.radialJacobiVelocityFamily_eq b _ hseg]
  let L := h.radialJacobiVelocity b z.2 (h0.1.trans h0.2) hseg z.1
  calc
    L w = L (∑ i, ⟪b i, w⟫_ℝ • b i) := congrArg L (b.sum_repr' w).symm
    _ = _ := by
      simp only [map_sum, map_smul, L, radialJacobiVelocity_apply_basis,
        radialFrameCoordinates_apply, ← h.radialParallelEndpoint_smul b z.2 hseg h0 ht,
        ← h.alongMap_radialJacobiField_eq (hseg z.1 ht), Finset.smul_sum, smul_smul]

/-- The covariant velocity of the exponential Jacobi field is jointly smooth in time and ray
on an open set of valid normal segments and their times. -/
theorem contDiffOn_radialJacobiVelocityFamily {l r : ℝ} (h0 : 0 ∈ Icc l r)
    {W : Set (ℝ × V)} (hW : IsOpen W) (ht : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U) :
    ContDiffOn ℝ ∞ (h.radialJacobiVelocityFamily b (h0.1.trans h0.2)) W := by
  refine contDiffOn_clm_apply.mpr fun w z hz ↦ ?_
  apply ContDiffAt.contDiffWithinAt
  let Y := fun (i : ι) (y : ℝ × V) ↦
    mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (scaledRay y) (y.1 • b i)
  have hU := hseg z hz z.1 (ht z hz)
  have hterm (i : ι) : ContDiffAt ℝ ∞ (fun y ↦ ⟪b i, w⟫_ℝ •
      ∑ j, ⟪h.radialParallelEndpoint b (scaledRay y) (b j),
        (cov).alongMap J radialPoint (Y i) y (1, 0)⟫_ℝ • b j) z := by
    exact contDiffAt_const.smul (contDiffAt_sum_inner_tangent_smul (fun j ↦ b j)
      (fun j ↦ h.contMDiffAt_scaledRadialParallelEndpoint b hU (b j))
      (h.contMDiffAt_radialJacobiFieldVelocity hU (b i)))
  have hsum := ContDiffAt.sum (s := Finset.univ) fun i _ ↦ hterm i
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hz] with y hy
  simpa only [Finset.smul_sum, smul_smul] using
    h.radialJacobiVelocityFamily_apply_eq b h0 (ht y hy) (hseg y hy) w

include h in
private theorem contMDiffAt_radialPoint {z : ℝ × V} (hz : scaledRay z ∈ U) :
    ContMDiffAt J I ∞ radialPoint z :=
  (contMDiffAt_riemannianExp (h.subset_expDomain hz)).comp z
    contDiff_scaledRay.contMDiff.contMDiffAt

include h in
private theorem contMDiffAt_radialVelocity {z : ℝ × V} (hz : scaledRay z ∈ U) :
    ContMDiffAt J I.tangent ∞ (fun y ↦ TotalSpace.mk' E (radialPoint y)
      (mfderiv J I radialPoint y (1, 0))) z := by
  have hf := h.contMDiffAt_radialPoint hz
  exact hf.mfderiv_apply_modelSpace contDiffAt_id contDiffAt_const (by simp)

private theorem radialJacobiCurvatureFamily_apply_eq {l r : ℝ} (h0 : 0 ∈ Icc l r)
    {z : ℝ × V} (ht : z.1 ∈ Icc l r) (hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U) (w : V) :
    let v := mfderiv J I radialPoint z (1, 0)
    let P := h.radialParallelEndpoint b (scaledRay z)
    h.radialJacobiCurvatureFamily b (h0.1.trans h0.2) z w =
      ∑ i : ι, ⟪P (b i), (cov).curvatureTensor (radialPoint z) (P w) v v⟫_ℝ • b i := by
  have hF := h.contMDiffAt_radialPoint (hseg z.1 ht)
  have hv := curveVelocity_eq_mfderiv_fst (f := fun s q ↦ riemannianExp I M p (s • q))
    (hF.mdifferentiableAt (by simp))
  rw [h.radialJacobiCurvatureFamily_eq b _ hseg, radialJacobiCurvature_apply,
    radialFrameCoordinates_apply, hv]
  simp only [← h.radialParallelEndpoint_smul b z.2 hseg h0 ht, Function.comp_def, scaledRay]

/-- The intrinsic curvature coefficient of the exponential Jacobi equation is jointly smooth
on an open set of valid normal segments and their times. -/
theorem contDiffOn_radialJacobiCurvatureFamily {l r : ℝ} (h0 : 0 ∈ Icc l r)
    {W : Set (ℝ × V)} (hW : IsOpen W) (ht : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U) :
    ContDiffOn ℝ ∞ (h.radialJacobiCurvatureFamily b (h0.1.trans h0.2)) W := by
  refine contDiffOn_clm_apply.mpr fun w z hz ↦ ?_
  apply ContDiffAt.contDiffWithinAt
  have hU := hseg z hz z.1 (ht z hz)
  have hvel := h.contMDiffAt_radialVelocity hU
  have hcurv := (cov).contMDiffAt_curvatureTensor (n := ∞) le_rfl
    (h.contMDiffAt_scaledRadialParallelEndpoint b hU w) hvel hvel
  let v := fun y : ℝ × V ↦ mfderiv J I radialPoint y (1, 0)
  let Y := fun y : ℝ × V ↦ (cov).curvatureTensor (radialPoint y)
    (h.radialParallelEndpoint b (scaledRay y) w) (v y) (v y)
  have hsum : ContDiffAt ℝ ∞ (fun y ↦ ∑ i,
      ⟪h.radialParallelEndpoint b (scaledRay y) (b i), Y y⟫_ℝ • b i) z :=
    contDiffAt_sum_inner_tangent_smul (fun i ↦ b i)
      (fun i ↦ h.contMDiffAt_scaledRadialParallelEndpoint b hU (b i)) hcurv
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hz] with y hy
  exact h.radialJacobiCurvatureFamily_apply_eq b h0 (ht y hy) (hseg y hy) w

end TauCeti.Manifold.IsNormalDomain

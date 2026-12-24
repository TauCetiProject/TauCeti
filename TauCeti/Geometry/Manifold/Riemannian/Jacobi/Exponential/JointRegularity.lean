/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.Coframe
public import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Exponential.ParameterJets
public import TauCeti.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.ODE.SecondOrder.ParameterJets
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Joint smoothness of the exponential Jacobi families

The position of the exponential Jacobi equation is jointly smooth on any set of valid time and
ray parameters. The covariant velocity and curvature coefficient are jointly smooth on open
sets of such parameters. Combining this joint smoothness with the operator Jacobi ODE yields
exponential parameter-jet bounds for the Jacobi position and velocity families, supplying the
estimates needed for the exponential pullback metric.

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

variable (I p) in
private abbrev radialJacobiField (w : V) (y : ℝ × V) : TangentSpace I (radialPoint y) :=
  mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (scaledRay y) (y.1 • w)

variable (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))

/-- The position operator is jointly smooth on any set of parameters whose times lie in
`[l, r]` and whose rays give valid normal segments on that interval. -/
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
  exact h.radialJacobiPositionFamily_eq_smul_radialExponentialCoframe b h0 (hseg z hz) (ht z hz)

include h in
private theorem contMDiffAt_radialJacobiField {z : ℝ × V} (hz : scaledRay z ∈ U) (w : V) :
    ContMDiffAt J I.tangent ∞
      (fun y ↦ TotalSpace.mk' E (radialPoint y) (radialJacobiField I p w y)) z := by
  have hF : ContMDiffAt 𝓘(ℝ, V) I ∞ (riemannianExp I M p) (scaledRay z) :=
    contMDiffAt_riemannianExp (h.subset_expDomain hz)
  exact hF.mfderiv_apply_modelSpace contDiff_scaledRay.contDiffAt
    (contDiff_fst.smul contDiff_const).contDiffAt (by simp)

include h in
private theorem alongMap_radialJacobiField_eq {z : ℝ × V} (hz : scaledRay z ∈ U) (w : V) :
    (cov).alongMap J radialPoint (radialJacobiField I p w) z (1, 0) =
      (cov).alongCurveWithin (fun s ↦ riemannianExp I M p (s • z.2))
        (fun s ↦ radialJacobiField I p w (s, z.2)) (geodesicInterval I M p z.2) z.1 := by
  obtain ⟨t, x⟩ := z
  let γ := fun s : ℝ ↦ (s, x)
  have hγ : HasDerivAt γ (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hY := (h.contMDiffAt_radialJacobiField hz w).mdifferentiableAt (by simp)
  have hder := (cov).alongMap_curveVelocity (f := radialPoint) (γ := γ) (radialJacobiField I p w)
    hγ.differentiableAt.mdifferentiableAt hY
  have hm : t ∈ geodesicInterval I M p x :=
    mem_geodesicInterval_iff_smul_mem_expDomain.mpr (h.subset_expDomain hz)
  rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_geodesicInterval.mem_nhds hm)]
  rw [curveVelocity_eq_deriv, hγ.deriv, Function.comp_def, Function.comp_def] at hder
  exact hder

include h in
private theorem contMDiffAt_radialJacobiFieldVelocity {z : ℝ × V} (hz : scaledRay z ∈ U) (w : V) :
    ContMDiffAt J I.tangent ∞
      (fun y ↦ TotalSpace.mk' E (radialPoint y)
        ((cov).alongMap J radialPoint (radialJacobiField I p w) y (1, 0))) z := by
  let X : ℝ × V → TangentBundle J (ℝ × V) := fun y ↦ TotalSpace.mk' (ℝ × V) y (1, 0)
  have hconst : ContMDiff J (J).tangent ∞ X :=
    contMDiff_tangentBundle_mk_modelSpace contMDiff_id contMDiff_const
  exact (cov).contMDiffAt_alongMap_apply (n := ∞)
    (h.contMDiffAt_radialJacobiField hz w) hconst.contMDiffAt

private theorem contMDiffAt_scaledRadialParallelEndpoint {z : ℝ × V}
    (hz : scaledRay z ∈ U) (a : V) :
    ContMDiffAt J I.tangent ∞ (fun y ↦ TotalSpace.mk' E (radialPoint y)
      (h.radialParallelEndpoint b (scaledRay y) a)) z := by
  exact ((h.contMDiffOn_radialParallelEndpoint_apply b a).contMDiffAt (h.isOpen.mem_nhds hz)).comp
    z contDiff_scaledRay.contMDiff.contMDiffAt

private theorem radialJacobiVelocityFamily_apply_eq {l r : ℝ} (h0 : 0 ∈ Icc l r)
    {z : ℝ × V} (ht : z.1 ∈ Icc l r) (hseg : ∀ s ∈ Icc l r, s • z.2 ∈ U) (w : V) :
    h.radialJacobiVelocityFamily b (h0.1.trans h0.2) z w =
      ∑ i : ι, ∑ j : ι, (⟪b i, w⟫_ℝ * ⟪h.radialParallelEndpoint b (scaledRay z) (b j),
        (cov).alongMap J radialPoint (radialJacobiField I p (b i)) z (1, 0)⟫_ℝ) • b j := by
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
  have hU := hseg z hz z.1 (ht z hz)
  have hterm (i : ι) : ContDiffAt ℝ ∞ (fun y ↦ ⟪b i, w⟫_ℝ •
      ∑ j, ⟪h.radialParallelEndpoint b (scaledRay y) (b j),
        (cov).alongMap J radialPoint (radialJacobiField I p (b i)) y (1, 0)⟫_ℝ • b j) z := by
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

private theorem radialJacobiFamily_initialJet_le {l r : ℝ} (hlr : l ≤ r)
    {W : Set (ℝ × V)} (hW : IsOpen W) {q : V} (hq : (0, q) ∈ W)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun q ↦
      (h.radialJacobiPositionFamily b hlr (0, q),
        h.radialJacobiVelocityFamily b hlr (0, q))) q‖ ≤ 1 := by
  have heq : (fun q ↦ (h.radialJacobiPositionFamily b hlr (0, q),
        h.radialJacobiVelocityFamily b hlr (0, q))) =ᶠ[𝓝 q]
      fun _ ↦ ((0 : V →L[ℝ] V), ContinuousLinearMap.id ℝ V) := by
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
      calc ‖(0 : V →L[ℝ] V)‖ = 0 := ContinuousLinearMap.opNorm_zero
        _ ≤ 1 := zero_le_one) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ))
  · simp only [iteratedFDeriv_const_of_ne hj, Pi.zero_apply, norm_zero]
    exact zero_le_one

/-- Parameter jets of the constructed exponential Jacobi operator and its covariant velocity
are controlled by the parameter jets of actual transported curvature. This is a geometric
application of the operator Jacobi estimate, with joint smoothness, ODE, and constant initial data
derived internally. -/
theorem norm_iteratedFDeriv_radialJacobiFamily_le {l r : ℝ}
    (n : ℕ) {W : Set (ℝ × V)} (hW : IsOpen W)
    {q : V} (hqW : ∀ s ∈ Icc (0 : ℝ) 1, (s, q) ∈ W)
    (hWtime : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U)
    {C : ℝ} (hbound : ∀ j ≤ n, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j
        (fun q ↦ h.radialJacobiCurvatureFamily b
          (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (s, q)) q‖ ≤ C) :
    ‖iteratedFDeriv ℝ n
      (fun q ↦
        (h.radialJacobiPositionFamily b
            (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (1, q),
          h.radialJacobiVelocityFamily b
            (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (1, q))) q‖ ≤
      Real.exp ((2 : ℝ) ^ n * max 1 C) := by
  have h0W := hqW 0 ⟨le_rfl, zero_le_one⟩
  have h0 := hWtime _ h0W
  have hR : ContDiffOn ℝ n (h.radialJacobiCurvatureFamily b (h0.1.trans h0.2)) W :=
    (h.contDiffOn_radialJacobiCurvatureFamily b h0 hW hWtime hWseg).of_le (by simp)
  have hJ : ContDiffOn ℝ (n + 1) (h.radialJacobiPositionFamily b (h0.1.trans h0.2)) W :=
    (h.contDiffOn_radialJacobiPositionFamily b h0 hWtime hWseg).of_le (by simp)
  have hV : ContDiffOn ℝ (n + 1) (h.radialJacobiVelocityFamily b (h0.1.trans h0.2)) W :=
    (h.contDiffOn_radialJacobiVelocityFamily b h0 hW hWtime hWseg).of_le (by simp)
  have hode := fun z hz ↦ h.radialJacobiFamily_timeFDeriv b h0
    (hWtime z hz)
    ((hJ.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
    ((hV.contDiffAt (hW.mem_nhds hz)).differentiableAt (by simp))
  have hb := TauCeti.norm_iteratedFDeriv_le_exp_of_operatorJacobiODE n
    (a := 0) (b := 1) (t₀ := 0) (D := 1) ⟨le_rfl, zero_le_one⟩ hW hqW hR hJ hV
    (fun z hz ↦ (hode z hz).1) (fun z hz ↦ (hode z hz).2)
    (fun j _ ↦ h.radialJacobiFamily_initialJet_le b (h0.1.trans h0.2) hW h0W hWseg j) hbound
    ⟨zero_le_one, le_rfl⟩
  simpa only [one_mul, sub_zero, abs_one, mul_one] using hb

/-- The radial-coframe reading of the differential of the exponential map has exponentially
bounded parameter jets when the concrete Jacobi coefficient jets are controlled. -/
theorem norm_iteratedFDeriv_radialJacobiPositionFamily_le {l r : ℝ}
    (n : ℕ) {W : Set (ℝ × V)} (hW : IsOpen W)
    {q : V} (hqW : ∀ s ∈ Icc (0 : ℝ) 1, (s, q) ∈ W)
    (hWtime : ∀ z ∈ W, z.1 ∈ Icc l r)
    (hWseg : ∀ z ∈ W, ∀ s ∈ Icc l r, s • z.2 ∈ U)
    {C : ℝ} (hbound : ∀ j ≤ n, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ j
        (fun q ↦ h.radialJacobiCurvatureFamily b
          (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (s, q)) q‖ ≤ C) :
    ‖iteratedFDeriv ℝ n
      (fun q ↦ h.radialJacobiPositionFamily b
        (nonempty_Icc.mp ⟨0, hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)⟩) (1, q)) q‖ ≤
      Real.exp ((2 : ℝ) ^ n * max 1 C) := by
  have h0 := hWtime _ (hqW 0 ⟨le_rfl, zero_le_one⟩)
  have h1W := hqW 1 ⟨zero_le_one, le_rfl⟩
  have hJ := h.contDiffOn_radialJacobiPositionFamily b h0 hWtime hWseg
  have hV := h.contDiffOn_radialJacobiVelocityFamily b h0 hW hWtime hWseg
  have hb := h.norm_iteratedFDeriv_radialJacobiFamily_le b n hW hqW hWtime hWseg hbound
  rw [iteratedFDeriv_prodMk (hJ.contDiffAt_timeSlice hW h1W)
    (hV.contDiffAt_timeSlice hW h1W) (by simp),
    ContinuousMultilinearMap.opNorm_prod] at hb
  exact (le_max_left _ _).trans hb

end TauCeti.Manifold.IsNormalDomain

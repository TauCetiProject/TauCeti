/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel.Joint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Norm.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface

/-!
# Transverse derivatives of radial parallel transport

The variation `exp_p(t • (x + s • w))` gives a radial connection component by
differentiating in `s` at zero with `t` fixed. For `t • x ∈ U` the component
satisfies a scalar curvature equation. Integration gives the difference of
components on an oriented interval, and for `x ∈ U` the component at unit time
is the integral from zero to one. The endpoint covariant derivative bound
controls frame-connection terms when differentiating radial curvature components.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* Formalization references in [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions):
  [`covDerivAlong_variation_radial_field`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/Riemannian/Coordinates/Exponential/JetBounds/RadialFrameVariation.lean#L66),
  [`radial_connection_eq_integral`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/Riemannian/Coordinates/Exponential/JetBounds/RadialConnection.lean#L55), and
  [`tangentNorm_covariantDerivative_radial_field_le`](https://github.com/frenzymath/lean-eval-submissions/blob/4e26ba44d2a12aea8ab6b676307e8ef99c51298e/submissions/poincare_3d_smooth/Submission/PoincareLib/Geometry/Riemannian/Coordinates/Exponential/JetBounds/RadialConnectionBounds.lean#L55).
* [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Bundle CovariantDerivative Filter Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold.IsNormalDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {p : M} {U : Set (TangentSpace I p)}
  [I.Boundaryless] [T2Space M]

variable (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))
  {x : TangentSpace I p} (w a c : TangentSpace I p)

/-- The connection component of the radial parallel frame for
`(t, s) ↦ exp_p(t • (x + s • w))`, taking the covariant derivative in `s`
at zero with `t` fixed. -/
def radialConnectionComponent (x w a c : TangentSpace I p) (t : ℝ) : ℝ :=
  let f := fun q s : ℝ ↦ riemannianExp I M p (q • (x + s • w))
  let W := fun q s : ℝ ↦ h.radialParallelEndpoint b (q • (x + s • w)) a
  ⟪h.radialParallelEndpoint b (t • (x + (0 : ℝ) • w)) c,
    (leviCivitaConnection I M).alongCurve (f t) (W t) 0⟫_ℝ

/-- Evaluate the connection component using the variation and its transported section. -/
theorem radialConnectionComponent_apply (t : ℝ) :
    let f := fun q s : ℝ ↦ riemannianExp I M p (q • (x + s • w))
    let W := fun q s : ℝ ↦ h.radialParallelEndpoint b (q • (x + s • w)) a
    h.radialConnectionComponent b x w a c t =
      ⟪h.radialParallelEndpoint b (t • (x + (0 : ℝ) • w)) c,
        (leviCivitaConnection I M).alongCurve (f t) (W t) 0⟫_ℝ := by
  unfold radialConnectionComponent
  rfl

/-- The connection component vanishes when the scaled vector lies outside the normal domain. -/
theorem radialConnectionComponent_of_notMem {t : ℝ} (ht : t • x ∉ U) :
    h.radialConnectionComponent b x w a c t = 0 := by
  have hzt : t • (x + (0 : ℝ) • w) ∉ U := by simpa only [zero_smul, add_zero] using ht
  rw [h.radialConnectionComponent_apply b w a c,
    h.radialParallelEndpoint_apply_eq_zero_of_notMem b _ hzt, inner_zero_left]

/-- The Levi-Civita curvature component on the radial and transverse velocities of
`(t, s) ↦ exp_p(t • (x + s • w))` at `s = 0`, and the two transported vectors. -/
def radialVariationCurvatureComponent (x w a c : TangentSpace I p) (t : ℝ) : ℝ :=
  let f := fun q s : ℝ ↦ riemannianExp I M p (q • (x + s • w))
  let z := t • (x + (0 : ℝ) • w)
  (leviCivitaConnection I M).riemannCurvatureTensor (f t 0)
    (curveVelocity I (fun q ↦ f q 0) t) (curveVelocity I (f t) 0)
    (h.radialParallelEndpoint b z a) (h.radialParallelEndpoint b z c)

/-- The curvature contraction evaluates the metric-lowered curvature tensor on the
radial velocity, transverse velocity and two radially transported vectors, in that order. -/
theorem radialVariationCurvatureComponent_apply (t : ℝ) :
    let f := fun q s : ℝ ↦ riemannianExp I M p (q • (x + s • w))
    let z := t • (x + (0 : ℝ) • w)
    h.radialVariationCurvatureComponent b x w a c t =
      (leviCivitaConnection I M).riemannCurvatureTensor (f t 0)
        (curveVelocity I (fun q ↦ f q 0) t) (curveVelocity I (f t) 0)
        (h.radialParallelEndpoint b z a) (h.radialParallelEndpoint b z c) := by
  rfl

/-- The variation curvature component vanishes outside the normal domain. -/
theorem radialVariationCurvatureComponent_of_notMem {t : ℝ} (ht : t • x ∉ U) :
    h.radialVariationCurvatureComponent b x w a c t = 0 := by
  have hzt : t • (x + (0 : ℝ) • w) ∉ U := by simpa only [zero_smul, add_zero] using ht
  rw [h.radialVariationCurvatureComponent_apply b w a c]
  simp only [h.radialParallelEndpoint_apply_eq_zero_of_notMem b _ hzt, map_zero]

/-- The transverse argument of the curvature tensor is the exponential differential
applied to the scaled direction `t • w`. -/
theorem radialVariationCurvatureComponent_eq_riemannCurvatureTensor (t : ℝ) :
    h.radialVariationCurvatureComponent b x w a c t =
      (leviCivitaConnection I M).riemannCurvatureTensor (riemannianExp I M p (t • x))
        (curveVelocity I (fun q : ℝ ↦ riemannianExp I M p (q • x)) t)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) (t • w))
        (h.radialParallelEndpoint b (t • x) a) (h.radialParallelEndpoint b (t • x) c) := by
  let F := fun s q : ℝ ↦ riemannianExp I M p (q • (x + s • w))
  let z := t • (x + (0 : ℝ) • w)
  let L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x)
  have hz : z = t • x := by simp [z]
  have hF (s q : ℝ) : F s q = riemannianExp I M p (q • (x + s • w)) := rfl
  by_cases ht : t • x ∈ U
  swap
  · rw [h.radialVariationCurvatureComponent_of_notMem b w a c ht]
    simp only [h.radialParallelEndpoint_apply_eq_zero_of_notMem b _ ht, map_zero]
  have hv := variationField_radialVariation hF
    (mem_geodesicInterval_iff_smul_mem_expDomain.2 (h.subset_expDomain ht))
  rw [variationField_apply] at hv
  let A := fun (γ : ℝ → M) (y : TangentSpace I p) ↦
    (leviCivitaConnection I M).riemannCurvatureTensor (γ t)
      (curveVelocity I γ t) (L (t • w)) (h.radialParallelEndpoint b y a)
      (h.radialParallelEndpoint b y c)
  calc
    h.radialVariationCurvatureComponent b x w a c t = A (F 0) z := by
      rw [h.radialVariationCurvatureComponent_apply b w a c]
      -- The transverse velocity formula compares vectors in the common model type of the
      -- tangent fibres. At the radial slice, `F 0 t = exp_p(t • x)` by `radialVariation_zero`.
      exact congrArg (fun W : TangentSpace I (F 0 t) ↦
        (leviCivitaConnection I M).riemannCurvatureTensor (F 0 t)
          (curveVelocity I (F 0) t) W (h.radialParallelEndpoint b z a)
          (h.radialParallelEndpoint b z c)) hv
    _ = A (fun q : ℝ ↦ riemannianExp I M p (q • x)) (t • x) :=
      congrArg₂ A (radialVariation_zero hF) hz

/-- The variation curvature component at radial time zero vanishes. -/
@[simp] theorem radialVariationCurvatureComponent_zero :
    h.radialVariationCurvatureComponent b x w a c 0 = 0 := by
  rw [h.radialVariationCurvatureComponent_eq_riemannCurvatureTensor b w a c]
  let L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • x)
  have hL : L ((0 : ℝ) • w) = 0 :=
    (congrArg L (zero_smul ℝ w)).trans L.map_zero
  rw [hL]
  simp only [map_zero, LinearMap.zero_apply]

private theorem contMDiffAt_radialParallelEndpoint_variation {t : ℝ}
    (ht : t • x ∈ U) (d : TangentSpace I p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (riemannianExp I M p (z.1 • (x + z.2 • w)))
        (h.radialParallelEndpoint b (z.1 • (x + z.2 • w)) d)) (t, 0) := by
  let g := fun z : ℝ × ℝ ↦ z.1 • (x + z.2 • w)
  have hg : ContDiff ℝ ∞ g := by fun_prop
  have hgt : g (t, 0) ∈ U := by simpa [g] using ht
  exact ((h.contMDiffOn_radialParallelEndpoint_apply b d).contMDiffAt
    (h.isOpen.mem_nhds hgt)).comp (t, 0)
      hg.contMDiff.contMDiffAt

/-- At times with `t • x ∈ U`, the derivative of the scalar radial connection component
is the curvature pairing between the radial and transverse velocities. -/
theorem hasDerivAt_radialConnectionComponent {t : ℝ} (ht : t • x ∈ U) :
    HasDerivAt (h.radialConnectionComponent b x w a c)
      (h.radialVariationCurvatureComponent b x w a c t) t := by
  let f := fun q s : ℝ ↦ riemannianExp I M p (q • (x + s • w))
  let W := fun q s : ℝ ↦ h.radialParallelEndpoint b (q • (x + s • w)) a
  let V := fun q s : ℝ ↦ h.radialParallelEndpoint b (q • (x + s • w)) c
  let cov := leviCivitaConnection I M
  let γ := fun q ↦ f q 0
  let D := fun q ↦ cov.alongCurve (f q) (W q) 0
  have hgt : t • (x + (0 : ℝ) • w) ∈ U := by simpa using ht
  have hW : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2) (W z.1 z.2)) (t, 0) :=
    (h.contMDiffAt_radialParallelEndpoint_variation b w ht a).of_le (by simp)
  have hVsmooth : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent 2
      (fun q : ℝ ↦ TotalSpace.mk' E (γ q) (V q 0)) t :=
    ((h.contMDiffAt_radialParallelEndpoint_variation b w ht c).of_le (by simp)).comp t
      (contMDiff_iff_contDiff.mpr (contDiff_prodMk_left (n := 2) (0 : ℝ))).contMDiffAt
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp t hVsmooth).mdifferentiableAt (by norm_num)
  have hVcoord := differentiableAt_sectionCoord γ (fun q ↦ V q 0)
    (hVsmooth.mdifferentiableAt (by norm_num))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hDcoord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ D (γ t)) t :=
    cov.differentiableAt_sectionCoord_alongCurve hW
  have hvanish : ∀ᶠ s in 𝓝 (0 : ℝ),
      cov.alongCurve (fun q ↦ f q s) (fun q ↦ W q s) t = 0 := by
    have hc : Continuous (fun s : ℝ ↦ t • (x + s • w)) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_mem (h.isOpen.mem_nhds hgt)] with s hs
    exact h.alongCurve_radialParallelEndpoint_eq_zero b hs a
  have hcomm := cov.alongCurve_alongCurve_sub_alongCurve_alongCurve hW
  rw [cov.alongCurve_congr (f t) _ hvanish, cov.alongCurve_zero, sub_zero] at hcomm
  have hVzero : cov.alongCurve γ (fun q ↦ V q 0) t = 0 :=
    h.alongCurve_radialParallelEndpoint_eq_zero b hgt c
  have hd := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve
    hγ hVcoord hDcoord
  rw [hVzero, inner_zero_left, zero_add, hcomm] at hd
  rw [h.radialVariationCurvatureComponent_apply b w a c t, riemannCurvatureTensor_apply,
    real_inner_comm]
  have hcomponent : h.radialConnectionComponent b x w a c = fun q ↦ ⟪V q 0, D q⟫_ℝ := by
    funext q
    exact h.radialConnectionComponent_apply b w a c q
  rw [hcomponent]
  exact hd

/-- At radial time `t`, the connection component pairs the transported test vector with
the covariant derivative of the endpoint section at `t • x` in direction `t • w`. -/
theorem radialConnectionComponent_eq_inner_alongMap (t : ℝ) :
    h.radialConnectionComponent b x w a c t =
      ⟪h.radialParallelEndpoint b (t • x) c,
        (leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
          (riemannianExp I M p) (fun y ↦ h.radialParallelEndpoint b y a) (t • x) (t • w)⟫_ℝ := by
  let γ := fun s : ℝ ↦ t • (x + s • w)
  have hγ : γ 0 = t • x := by simp [γ]
  by_cases ht : t • x ∈ U
  swap
  · rw [h.radialConnectionComponent_of_notMem b w a c ht,
      h.radialParallelEndpoint_apply_eq_zero_of_notMem b _ ht, inner_zero_left]
  have hd : HasDerivAt γ (t • w) 0 := by
    have hline : γ = fun s ↦ t • x + s • (t • w) := by
      funext s
      simp only [γ, smul_add, smul_comm t s w]
    rw [hline]
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (t • w)).const_add (t • x)
  have hs := ((h.contMDiffOn_radialParallelEndpoint_apply b a).contMDiffAt
    (h.isOpen.mem_nhds ht)).mdifferentiableAt (by norm_num)
  have heq := (leviCivitaConnection I M).alongMap_curveVelocity
    (f := riemannianExp I M p) (γ := γ)
    (tangentV := fun y ↦ h.radialParallelEndpoint b y a)
    hd.differentiableAt.mdifferentiableAt (hγ ▸ hs)
  rw [curveVelocity_eq_deriv, hd.deriv] at heq
  let F := fun y : TangentSpace I p ↦ ⟪h.radialParallelEndpoint b y c,
    (leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
      (riemannianExp I M p) (fun v ↦ h.radialParallelEndpoint b v a) y (t • w)⟫_ℝ
  calc
    h.radialConnectionComponent b x w a c t = F (γ 0) := by
      rw [h.radialConnectionComponent_apply b w a c]
      dsimp only [F]
      rw [heq]
      -- The transported test vector in both pairings is evaluated at `γ 0`.
      rfl
    _ = F (t • x) := congrArg F hγ

/-- The unit-time connection component uses the original normal-coordinate direction. -/
theorem radialConnectionComponent_one_eq_inner_alongMap :
    h.radialConnectionComponent b x w a c 1 =
      ⟪h.radialParallelEndpoint b x c,
        (leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
          (riemannianExp I M p) (fun y ↦ h.radialParallelEndpoint b y a) x w⟫_ℝ := by
  let F := fun y : TangentSpace I p ↦ ⟪h.radialParallelEndpoint b y c,
    (leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
      (riemannianExp I M p) (fun v ↦ h.radialParallelEndpoint b v a) y w⟫_ℝ
  calc
    h.radialConnectionComponent b x w a c 1 = F ((1 : ℝ) • x) := by
      rw [h.radialConnectionComponent_eq_inner_alongMap b w a c]
      simp only [F, one_smul ℝ w]
    _ = F x := congrArg F (one_smul ℝ x)

/-- At radial time zero the connection component vanishes for all four initial vectors. -/
@[simp] theorem radialConnectionComponent_zero :
    h.radialConnectionComponent b x w a c 0 = 0 := by
  rw [h.radialConnectionComponent_eq_inner_alongMap b w a c]
  let L := (leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
    (riemannianExp I M p) (fun y ↦ h.radialParallelEndpoint b y a) ((0 : ℝ) • x)
  have hL : L ((0 : ℝ) • w) = 0 :=
    (congrArg L (zero_smul ℝ w)).trans L.map_zero
  rw [hL, inner_zero_right]

/-- The variation curvature component is smooth wherever the scaled vector `t • x`
lies in the normal domain. -/
theorem contDiffOn_radialVariationCurvatureComponent :
    ContDiffOn ℝ ∞ (h.radialVariationCurvatureComponent b x w a c) {t | t • x ∈ U} := by
  intro t ht
  let g := fun z : ℝ × ℝ ↦ z.1 • (x + z.2 • w)
  let f := fun q s : ℝ ↦ riemannianExp I M p (g (q, s))
  let γ := fun q ↦ f q 0
  let S := fun d q ↦ h.radialParallelEndpoint b (g (q, 0)) d
  have hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2) (t, 0) :=
    (contMDiff_proj (TangentSpace I)).contMDiffAt.comp (t, 0)
      (h.contMDiffAt_radialParallelEndpoint_variation b w ht a)
  have hslice : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : ℝ ↦ (q, (0 : ℝ))) t :=
    (contDiff_prodMk_left (n := ∞) (0 : ℝ)).contMDiff.contMDiffAt
  have hU : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun q ↦ TotalSpace.mk' E (γ q) (curveVelocity I γ q)) t :=
    (hf.contMDiffAt_curveVelocity_fst (by simp)).comp t hslice
  have hW : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun q ↦ TotalSpace.mk' E (γ q) (curveVelocity I (f q) 0)) t :=
    hf.contMDiffAt_curveVelocity_snd_slice (by simp)
  have hS (d : TangentSpace I p) :
      ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞ (fun q ↦ TotalSpace.mk' E (γ q) (S d q)) t :=
    (h.contMDiffAt_radialParallelEndpoint_variation b w ht d).comp t hslice
  have hR := (leviCivitaConnection I M).contMDiffAt_curvatureTensor le_rfl hU hW (hS a)
  have heq : h.radialVariationCurvatureComponent b x w a c = fun q ↦
      ⟪S c q, (leviCivitaConnection I M).curvatureTensor (γ q)
        (curveVelocity I γ q) (curveVelocity I (f q) 0) (S a q)⟫_ℝ := by
    funext q
    rw [h.radialVariationCurvatureComponent_apply b w a c q, riemannCurvatureTensor_apply,
      real_inner_comm]
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (h.radialVariationCurvatureComponent b x w a c) t := by
    rw [heq]
    exact ContMDiffAt.inner_bundle (F := E) (hS c) hR
  exact hc.contDiffAt.contDiffWithinAt

/-- On an oriented radial interval contained in the domain, the difference of the
connection components at its endpoints equals the curvature integral. -/
theorem radialConnectionComponent_sub_eq_integral {l r : ℝ}
    (hseg : ∀ t ∈ uIcc l r, t • x ∈ U) :
    h.radialConnectionComponent b x w a c r - h.radialConnectionComponent b x w a c l =
      ∫ t in l..r, h.radialVariationCurvatureComponent b x w a c t := by
  have hint : IntervalIntegrable (h.radialVariationCurvatureComponent b x w a c)
      MeasureTheory.volume l r :=
    ((h.contDiffOn_radialVariationCurvatureComponent b w a c).continuousOn.mono
      hseg).intervalIntegrable
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ h.hasDerivAt_radialConnectionComponent b w a c (hseg t ht)) hint).symm

/-- For `x ∈ U`, the transverse connection component at unit time is the curvature
integral over `[0, 1]`. -/
theorem radialConnectionComponent_one_eq_integral (hx : x ∈ U) :
    h.radialConnectionComponent b x w a c 1 =
      ∫ t in (0 : ℝ)..1, h.radialVariationCurvatureComponent b x w a c t := by
  have hseg : ∀ t ∈ uIcc (0 : ℝ) 1, t • x ∈ U := by
    rw [uIcc_of_le zero_le_one]
    exact h.smul_mem_Icc hx
  simpa only [h.radialConnectionComponent_zero b w a c, sub_zero] using
    h.radialConnectionComponent_sub_eq_integral b w a c hseg

/-- The curvature component is independent of the auxiliary basis for radial transport. -/
theorem radialVariationCurvatureComponent_eq {κ : Type*}
    [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (b' : OrthonormalBasis κ ℝ (TangentSpace I p)) (t : ℝ) :
    h.radialVariationCurvatureComponent b x w a c t =
      h.radialVariationCurvatureComponent b' x w a c t := by
  simp only [radialVariationCurvatureComponent_eq_riemannCurvatureTensor,
    h.radialParallelEndpoint_eq b b']

/-- The curvature component is additive in the transverse direction. -/
theorem radialVariationCurvatureComponent_add_w (t : ℝ) (d : TangentSpace I p) :
    h.radialVariationCurvatureComponent b x (w + d) a c t =
      h.radialVariationCurvatureComponent b x w a c t +
        h.radialVariationCurvatureComponent b x d a c t := by
  let L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x)
  have hL : L (t • (w + d)) = L (t • w) + L (t • d) :=
    (congrArg L (smul_add t w d)).trans (L.map_add _ _)
  dsimp only [L] at hL
  simp only [radialVariationCurvatureComponent_eq_riemannCurvatureTensor, hL,
    map_add, LinearMap.add_apply]

/-- The curvature component is homogeneous in the transverse direction. -/
theorem radialVariationCurvatureComponent_smul_w (t : ℝ) (r : ℝ) :
    h.radialVariationCurvatureComponent b x (r • w) a c t =
      r * h.radialVariationCurvatureComponent b x w a c t := by
  let L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x)
  have hL : L (t • (r • w)) = r • L (t • w) :=
    (congrArg L (smul_comm t r w)).trans (L.map_smul _ _)
  dsimp only [L] at hL
  simp only [radialVariationCurvatureComponent_eq_riemannCurvatureTensor, hL,
    map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The curvature component is additive in the transported section. -/
theorem radialVariationCurvatureComponent_add_a (t : ℝ) (d : TangentSpace I p) :
    h.radialVariationCurvatureComponent b x w (a + d) c t =
      h.radialVariationCurvatureComponent b x w a c t +
        h.radialVariationCurvatureComponent b x w d c t := by
  simp only [radialVariationCurvatureComponent_eq_riemannCurvatureTensor, map_add,
    LinearMap.add_apply]

/-- The curvature component is homogeneous in the transported section. -/
theorem radialVariationCurvatureComponent_smul_a (t : ℝ) (r : ℝ) :
    h.radialVariationCurvatureComponent b x w (r • a) c t =
      r * h.radialVariationCurvatureComponent b x w a c t := by
  simp only [radialVariationCurvatureComponent_eq_riemannCurvatureTensor, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- The curvature component is additive in the transported test vector. -/
theorem radialVariationCurvatureComponent_add_c (t : ℝ) (d : TangentSpace I p) :
    h.radialVariationCurvatureComponent b x w a (c + d) t =
      h.radialVariationCurvatureComponent b x w a c t +
        h.radialVariationCurvatureComponent b x w a d t := by
  simp only [radialVariationCurvatureComponent_eq_riemannCurvatureTensor, map_add]

/-- The curvature component is homogeneous in the transported test vector. -/
theorem radialVariationCurvatureComponent_smul_c (t : ℝ) (r : ℝ) :
    h.radialVariationCurvatureComponent b x w a (r • c) t =
      r * h.radialVariationCurvatureComponent b x w a c t := by
  simp only [radialVariationCurvatureComponent_eq_riemannCurvatureTensor, map_smul, smul_eq_mul]

/-- The connection component is independent of the auxiliary basis for radial transport. -/
theorem radialConnectionComponent_eq {κ : Type*}
    [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (b' : OrthonormalBasis κ ℝ (TangentSpace I p)) (t : ℝ) :
    h.radialConnectionComponent b x w a c t = h.radialConnectionComponent b' x w a c t := by
  simp only [radialConnectionComponent_eq_inner_alongMap, h.radialParallelEndpoint_eq b b']

/-- The connection component is additive in the transverse direction. -/
theorem radialConnectionComponent_add_w (t : ℝ) (d : TangentSpace I p) :
    h.radialConnectionComponent b x (w + d) a c t =
      h.radialConnectionComponent b x w a c t +
        h.radialConnectionComponent b x d a c t := by
  let L := (leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
    (riemannianExp I M p) (fun y ↦ h.radialParallelEndpoint b y a) (t • x)
  have hL : L (t • (w + d)) = L (t • w) + L (t • d) :=
    (congrArg L (smul_add t w d)).trans (L.map_add _ _)
  dsimp only [L] at hL
  simp only [radialConnectionComponent_eq_inner_alongMap, hL, inner_add_right]

/-- The connection component is homogeneous in the transverse direction. -/
theorem radialConnectionComponent_smul_w (t : ℝ) (r : ℝ) :
    h.radialConnectionComponent b x (r • w) a c t =
      r * h.radialConnectionComponent b x w a c t := by
  let L := (leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
    (riemannianExp I M p) (fun y ↦ h.radialParallelEndpoint b y a) (t • x)
  have hL : L (t • (r • w)) = r • L (t • w) :=
    (congrArg L (smul_comm t r w)).trans (L.map_smul _ _)
  dsimp only [L] at hL
  simp only [radialConnectionComponent_eq_inner_alongMap, hL, real_inner_smul_right]

/-- The connection component is additive in the transported section. -/
theorem radialConnectionComponent_add_a (t : ℝ) (d : TangentSpace I p) :
    h.radialConnectionComponent b x w (a + d) c t =
      h.radialConnectionComponent b x w a c t +
        h.radialConnectionComponent b x w d c t := by
  by_cases ht : t • x ∈ U
  swap
  · simp only [h.radialConnectionComponent_of_notMem b _ _ c ht, add_zero]
  simp only [radialConnectionComponent_eq_inner_alongMap]
  let exp := riemannianExp I M p
  let cov := leviCivitaConnection I M
  let S := fun d y ↦ h.radialParallelEndpoint b y d
  have hc (u : TangentSpace I p) :=
    mdifferentiableAt_sectionCoord (F := E) exp (S u)
      (((h.contMDiffOn_radialParallelEndpoint_apply b u).contMDiffAt
        (h.isOpen.mem_nhds ht)).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (exp (t • x)))
  have ha : S (a + d) = fun y ↦ S a y + S d y := funext fun y ↦ map_add
    (h.radialParallelEndpoint b y) a d
  let J := 𝓘(ℝ, TangentSpace I p)
  have hL : cov.alongMap J exp (S (a + d)) (t • x) =
      cov.alongMap J exp (S a) (t • x) + cov.alongMap J exp (S d) (t • x) := by
    rw [ha]
    exact cov.alongMap_fun_add exp _ _ (hc a) (hc d)
  have hval := congrArg (fun L : TangentSpace J (t • x) →L[ℝ]
      TangentSpace I (exp (t • x)) ↦ L (t • w)) hL
  exact (congrArg (fun z ↦ ⟪h.radialParallelEndpoint b (t • x) c, z⟫_ℝ) hval).trans
    (inner_add_right _ _ _)

/-- The connection component is homogeneous in the transported section. -/
theorem radialConnectionComponent_smul_a (t : ℝ) (r : ℝ) :
    h.radialConnectionComponent b x w (r • a) c t =
      r * h.radialConnectionComponent b x w a c t := by
  let cov := leviCivitaConnection I M
  let J := 𝓘(ℝ, TangentSpace I p)
  let exp := riemannianExp I M p
  have heq := cov.alongMap_fun_const_smul (J := J) exp
    (fun y ↦ h.radialParallelEndpoint b y a) r (t • x)
  have hval := congrArg (fun L : TangentSpace J (t • x) →L[ℝ]
      TangentSpace I (exp (t • x)) ↦ L (t • w)) heq
  simp only [radialConnectionComponent_eq_inner_alongMap, map_smul]
  exact (congrArg (fun z ↦ ⟪h.radialParallelEndpoint b (t • x) c, z⟫_ℝ) hval).trans
    (real_inner_smul_right _ _ _)

/-- The connection component is additive in the transported test vector. -/
theorem radialConnectionComponent_add_c (t : ℝ) (d : TangentSpace I p) :
    h.radialConnectionComponent b x w a (c + d) t =
      h.radialConnectionComponent b x w a c t +
        h.radialConnectionComponent b x w a d t := by
  simp only [radialConnectionComponent_eq_inner_alongMap, map_add, inner_add_left]

/-- The connection component is homogeneous in the transported test vector. -/
theorem radialConnectionComponent_smul_c (t : ℝ) (r : ℝ) :
    h.radialConnectionComponent b x w a (r • c) t =
      r * h.radialConnectionComponent b x w a c t := by
  simp only [radialConnectionComponent_eq_inner_alongMap, map_smul, real_inner_smul_left]

private theorem abs_radialVariationCurvatureComponent_le {t B : ℝ} (ht : t • x ∈ U) (ht₀ : 0 ≤ t)
    (hB : (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • x)) *
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) w‖ ≤ B) :
    |h.radialVariationCurvatureComponent b x w a c t| ≤ t * (B * ‖x‖ * ‖a‖ * ‖c‖) := by
  let F := fun s q : ℝ ↦ riemannianExp I M p (q • (x + s • w))
  let z := t • (x + (0 : ℝ) • w)
  let cov := leviCivitaConnection I M
  let L := mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x)
  have hF (s q : ℝ) : F s q = riemannianExp I M p (q • (x + s • w)) := rfl
  have htime := mem_geodesicInterval_iff_smul_mem_expDomain.2 (h.subset_expDomain ht)
  have hzt : z ∈ U := by simpa only [z, zero_smul, add_zero] using ht
  have hRadial : ‖curveVelocity I (F 0) t‖ = ‖x‖ := by
    have heq : F 0 = maximalGeodesic I M p x := by
      simpa only [zero_smul, add_zero] using radialVariation_eq_maximalGeodesic hF 0
    exact (congrArg (fun γ : ℝ → M ↦ ‖curveVelocity I γ t‖) heq).trans
      (norm_curveVelocity_maximalGeodesic htime)
  have hTransverse : ‖curveVelocity I (fun s ↦ F s t) 0‖ = t * ‖L w‖ := by
    have heq := congrArg norm (variationField_radialVariation hF htime)
    rw [variationField_apply] at heq
    have hbase : F 0 t = riemannianExp I M p (t • x) := by
      rw [hF, zero_smul, add_zero]
    -- Each tangent fibre has underlying type `E`. Holding the vector fixed in `E`,
    -- the base-point equality identifies the two fibre norms.
    calc
      ‖curveVelocity I (fun s ↦ F s t) 0‖ = ‖L (t • w)‖ :=
        heq.trans (congrArg (fun y : M ↦ @norm (TangentSpace I y) inferInstance (L (t • w))) hbase)
      _ = ‖t • L w‖ := congrArg norm (L.map_smul t w)
      _ = t * ‖L w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀]
  have hbound := cov.abs_riemannCurvatureTensor_le (F 0 t)
    (curveVelocity I (F 0) t) (curveVelocity I (fun s ↦ F s t) 0)
    (h.radialParallelEndpoint b z a) (h.radialParallelEndpoint b z c)
  rw [← h.radialVariationCurvatureComponent_apply b w a c t] at hbound
  simp only [hRadial, hTransverse, h.norm_radialParallelEndpoint b hzt] at hbound
  calc
    |h.radialVariationCurvatureComponent b x w a c t| ≤
        cov.riemannCurvatureNorm (F 0 t) * ‖x‖ * (t * ‖L w‖) * ‖a‖ * ‖c‖ := hbound
    _ = t * ((cov.riemannCurvatureNorm (riemannianExp I M p (t • x)) * ‖L w‖) *
        ‖x‖ * ‖a‖ * ‖c‖) := by rw [hF, zero_smul, add_zero]; ring
    _ ≤ t * (B * ‖x‖ * ‖a‖ * ‖c‖) := by gcongr

omit [I.Boundaryless] in
private theorem radialCurvatureNorm_mul_expDeriv_bound_nonneg {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1,
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • x)) *
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) w‖ ≤ B) :
    0 ≤ B :=
  (mul_nonneg ((leviCivitaConnection I M).riemannCurvatureNorm_nonneg _)
    (norm_nonneg _)).trans (hB 0 (left_mem_Icc.2 zero_le_one))

omit [I.Boundaryless] in
private theorem radialCurvatureNorm_mul_expDeriv_le {K A : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (leviCivitaConnection I M).riemannCurvatureNorm
      (riemannianExp I M p (t • x)) ≤ K)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) w‖ ≤ A * ‖w‖) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • x)) *
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) w‖ ≤ K * A * ‖w‖ := by
  intro t ht
  rw [mul_assoc]
  exact mul_le_mul (hK t ht) (hA t ht) (norm_nonneg _)
    (((leviCivitaConnection I M).riemannCurvatureNorm_nonneg _).trans (hK t ht))

/-- The product of the curvature norm and the directional exponential differential
bounds the unit-time connection component. Outside the normal domain the component is zero. -/
theorem abs_radialConnectionComponent_one_le_of_riemannCurvatureNorm_mul_le {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1,
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • x)) *
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) w‖ ≤ B) :
    |h.radialConnectionComponent b x w a c 1| ≤ B * ‖x‖ * ‖a‖ * ‖c‖ / 2 := by
  by_cases hx : x ∈ U
  swap
  · have hxt : (1 : ℝ) • x ∉ U := by simpa only [one_smul] using hx
    rw [h.radialConnectionComponent_of_notMem b w a c hxt, abs_zero]
    have hB₀ := radialCurvatureNorm_mul_expDeriv_bound_nonneg w hB
    positivity
  let C := B * ‖x‖ * ‖a‖ * ‖c‖
  have hCt : Continuous (fun t : ℝ ↦ t * C) := continuous_id.mul continuous_const
  rw [h.radialConnectionComponent_one_eq_integral b w a c hx, ← Real.norm_eq_abs]
  calc
    ‖∫ t in (0 : ℝ)..1, h.radialVariationCurvatureComponent b x w a c t‖ ≤
        ∫ t in (0 : ℝ)..1, t * C :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun t ht ↦ by
          have ht' := Ioc_subset_Icc_self ht
          simpa only [Real.norm_eq_abs] using
            h.abs_radialVariationCurvatureComponent_le b w a c
              (h.smul_mem_Icc hx t ht') ht.1.le (hB t ht'))
        (hCt.intervalIntegrable 0 1)
    _ = C / 2 := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring

/-- The joint curvature bound controls the norm of the covariant derivative at `x ∈ U`
in direction `w`. -/
theorem norm_alongMap_radialParallelEndpoint_le_of_riemannCurvatureNorm_mul_le (hx : x ∈ U) {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1,
      (leviCivitaConnection I M).riemannCurvatureNorm (riemannianExp I M p (t • x)) *
        ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) w‖ ≤ B) :
    ‖(leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
      (riemannianExp I M p) (fun y ↦ h.radialParallelEndpoint b y a) x w‖ ≤ B * ‖x‖ * ‖a‖ / 2 := by
  let D := (leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
    (riemannianExp I M p) (fun y ↦ h.radialParallelEndpoint b y a) x w
  let P : TangentSpace I p →ₗᵢ[ℝ] TangentSpace I (riemannianExp I M p x) :=
    { toLinearMap := h.radialParallelEndpoint b x, norm_map' := h.norm_radialParallelEndpoint b hx }
  let e := P.toLinearIsometryEquiv (by simp only [TauCeti.finrank_tangentSpace])
  let L := (innerSL ℝ D).comp e.toContinuousLinearEquiv.toContinuousLinearMap
  have hC : 0 ≤ B * ‖x‖ * ‖a‖ / 2 := by
    have hB₀ := radialCurvatureNorm_mul_expDeriv_bound_nonneg w hB
    positivity
  have hL := L.opNorm_le_bound hC fun c ↦ by
    have hc := h.abs_radialConnectionComponent_one_le_of_riemannCurvatureNorm_mul_le b w a c hB
    rw [h.radialConnectionComponent_one_eq_inner_alongMap b w a c] at hc
    have hL_apply : L c = ⟪h.radialParallelEndpoint b x c, D⟫_ℝ := by
      have he : e c = h.radialParallelEndpoint b x c := by
        simp only [e, LinearIsometry.toLinearIsometryEquiv_apply, P, LinearIsometry.coe_mk]
      have hLc : L c = innerSL ℝ D (e c) := by
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      rw [hLc, he, innerSL_apply_apply, real_inner_comm]
    simpa only [hL_apply, D, Real.norm_eq_abs, div_mul_eq_mul_div] using hc
  simpa only [L, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, innerSL_apply_norm]
    using hL

/-- Separate curvature and exponential differential bounds give the corresponding
unit-time connection component estimate. -/
theorem abs_radialConnectionComponent_one_le {K A : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (leviCivitaConnection I M).riemannCurvatureNorm
      (riemannianExp I M p (t • x)) ≤ K)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) w‖ ≤ A * ‖w‖) :
    |h.radialConnectionComponent b x w a c 1| ≤ K * A * ‖x‖ * ‖w‖ * ‖a‖ * ‖c‖ / 2 := by
  have hbound := h.abs_radialConnectionComponent_one_le_of_riemannCurvatureNorm_mul_le b w a c
    (radialCurvatureNorm_mul_expDeriv_le w hK hA)
  simpa only [mul_right_comm (K * A) ‖w‖ ‖x‖] using hbound

/-- Separate curvature and exponential differential bounds control the norm of the endpoint
covariant derivative in the chosen direction on the normal domain. -/
theorem norm_alongMap_radialParallelEndpoint_le (hx : x ∈ U) {K A : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (leviCivitaConnection I M).riemannCurvatureNorm
      (riemannianExp I M p (t • x)) ≤ K)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • x) w‖ ≤ A * ‖w‖) :
    ‖(leviCivitaConnection I M).alongMap 𝓘(ℝ, TangentSpace I p)
      (riemannianExp I M p) (fun y ↦ h.radialParallelEndpoint b y a) x w‖ ≤
      K * A * ‖x‖ * ‖w‖ * ‖a‖ / 2 := by
  have hbound := h.norm_alongMap_radialParallelEndpoint_le_of_riemannCurvatureNorm_mul_le b w a hx
    (radialCurvatureNorm_mul_expDeriv_le w hK hA)
  simpa only [mul_right_comm (K * A) ‖w‖ ‖x‖] using hbound

end TauCeti.Manifold.IsNormalDomain

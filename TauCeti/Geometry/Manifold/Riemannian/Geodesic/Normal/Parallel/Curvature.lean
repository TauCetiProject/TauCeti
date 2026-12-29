/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AlongCurve
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Parallel.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Curvature components in the radial parallel frame

Transporting tangent vectors from the centre of a normal domain gives smooth curvature
components on its fixed initial tangent space. Their first derivative consists of the intrinsic
covariant derivative of curvature and one connection correction for each of the four slots.
The frame is the actual radial parallel frame constructed from the native transport equation.
Bounds along a normal ray control both the curvature components and their first derivative.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 5.7.
* Formalization references: https://github.com/frenzymath/lean-eval-submissions and
  https://github.com/frenzymath/PoincareConjecture.
-/

public noncomputable section

open Bundle CovariantDerivative Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  {p : M} {U : Set (TangentSpace I p)}
  [I.Boundaryless] [T2Space M]

namespace IsNormalDomain

/-- Real-valued components of the Riemann curvature tensor in the frame obtained by radial
parallel transport from the centre. The four inputs are vectors in the fixed initial tangent
space. Outside the normal domain, the value is totalized by the zero endpoint transport. -/
def radialCurvatureComponent (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    (a u v z x : TangentSpace I p) : ℝ :=
  ⟪h.radialParallelEndpoint b x a,
    (leviCivitaConnection I M).curvatureTensor (riemannianExp I M p x)
      (h.radialParallelEndpoint b x u) (h.radialParallelEndpoint b x v)
      (h.radialParallelEndpoint b x z)⟫_ℝ

/-- A radial-frame curvature component is the native curvature tensor evaluated on the four
radially transported tangent vectors. -/
theorem radialCurvatureComponent_apply (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (a u v z x : TangentSpace I p) :
    h.radialCurvatureComponent b a u v z x =
      ⟪h.radialParallelEndpoint b x a,
        (leviCivitaConnection I M).curvatureTensor (riemannianExp I M p x)
          (h.radialParallelEndpoint b x u) (h.radialParallelEndpoint b x v)
          (h.radialParallelEndpoint b x z)⟫_ℝ := by rfl

section

variable (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))
  (a a' u u' v v' z z' x : TangentSpace I p) (c : ℝ)

/-- Radial curvature is additive in the vector paired with the curvature output. -/
@[simp]
theorem radialCurvatureComponent_add_a :
    h.radialCurvatureComponent b (a + a') u v z x =
      h.radialCurvatureComponent b a u v z x + h.radialCurvatureComponent b a' u v z x := by
  simp [radialCurvatureComponent_apply, inner_add_left]

/-- Radial curvature is additive in the first curvature direction. -/
@[simp]
theorem radialCurvatureComponent_add_u :
    h.radialCurvatureComponent b a (u + u') v z x =
      h.radialCurvatureComponent b a u v z x + h.radialCurvatureComponent b a u' v z x := by
  simp [radialCurvatureComponent_apply, inner_add_right]

/-- Radial curvature is additive in the second curvature direction. -/
@[simp]
theorem radialCurvatureComponent_add_v :
    h.radialCurvatureComponent b a u (v + v') z x =
      h.radialCurvatureComponent b a u v z x + h.radialCurvatureComponent b a u v' z x := by
  simp [radialCurvatureComponent_apply, inner_add_right]

/-- Radial curvature is additive in the vector on which curvature acts. -/
@[simp]
theorem radialCurvatureComponent_add_z :
    h.radialCurvatureComponent b a u v (z + z') x =
      h.radialCurvatureComponent b a u v z x + h.radialCurvatureComponent b a u v z' x := by
  simp [radialCurvatureComponent_apply, inner_add_right]

/-- A real scalar on the vector paired with the curvature output factors out. -/
@[simp]
theorem radialCurvatureComponent_smul_a :
    h.radialCurvatureComponent b (c • a) u v z x = c * h.radialCurvatureComponent b a u v z x := by
  simp [radialCurvatureComponent_apply, real_inner_smul_left]

/-- A real scalar on the first curvature direction factors out. -/
@[simp]
theorem radialCurvatureComponent_smul_u :
    h.radialCurvatureComponent b a (c • u) v z x = c * h.radialCurvatureComponent b a u v z x := by
  simp [radialCurvatureComponent_apply, real_inner_smul_right]

/-- A real scalar on the second curvature direction factors out. -/
@[simp]
theorem radialCurvatureComponent_smul_v :
    h.radialCurvatureComponent b a u (c • v) z x = c * h.radialCurvatureComponent b a u v z x := by
  simp [radialCurvatureComponent_apply, real_inner_smul_right]

/-- A real scalar on the vector on which curvature acts factors out. -/
@[simp]
theorem radialCurvatureComponent_smul_z :
    h.radialCurvatureComponent b a u v (c • z) x = c * h.radialCurvatureComponent b a u v z x := by
  simp [radialCurvatureComponent_apply, real_inner_smul_right]

/-- Pairing the radial curvature output with the zero vector gives zero. -/
@[simp]
theorem radialCurvatureComponent_zero_a : h.radialCurvatureComponent b 0 u v z x = 0 := by
  simp [radialCurvatureComponent_apply]

/-- Radial curvature vanishes when its first curvature direction is zero. -/
@[simp]
theorem radialCurvatureComponent_zero_u : h.radialCurvatureComponent b a 0 v z x = 0 := by
  simp [radialCurvatureComponent_apply]

/-- Radial curvature vanishes when its second curvature direction is zero. -/
@[simp]
theorem radialCurvatureComponent_zero_v : h.radialCurvatureComponent b a u 0 z x = 0 := by
  simp [radialCurvatureComponent_apply]

/-- Acting on the zero vector gives zero radial curvature. -/
@[simp]
theorem radialCurvatureComponent_zero_z : h.radialCurvatureComponent b a u v 0 x = 0 := by
  simp [radialCurvatureComponent_apply]

end

/-- With the four initial vectors fixed, radial curvature components are independent of the
auxiliary orthonormal basis used to construct transport. -/
theorem radialCurvatureComponent_eq (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p))
    {κ : Type*} [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderBot κ]
    (b' : OrthonormalBasis κ ℝ (TangentSpace I p)) (a u v z x : TangentSpace I p) :
    h.radialCurvatureComponent b a u v z x = h.radialCurvatureComponent b' a u v z x := by
  simp only [radialCurvatureComponent_apply, h.radialParallelEndpoint_eq b b']

/-- Actual radial-frame curvature components are smooth on the normal domain. -/
theorem contDiffOn_radialCurvatureComponent (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (a u v z : TangentSpace I p) :
    ContDiffOn ℝ ∞ (h.radialCurvatureComponent b a u v z) U := by
  have hR := (leviCivitaConnection I M).contMDiffOn_curvatureTensor (by simp)
    (h.contMDiffOn_radialParallelEndpoint_apply b u)
    (h.contMDiffOn_radialParallelEndpoint_apply b v)
    (h.contMDiffOn_radialParallelEndpoint_apply b z)
  have hc : ContMDiffOn 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ) ∞
      (h.radialCurvatureComponent b a u v z) U :=
    ContMDiffOn.inner_bundle (IM := 𝓘(ℝ, TangentSpace I p)) (IB := I)
      (F := E) (E := fun x : M ↦ TangentSpace I x)
      (h.contMDiffOn_radialParallelEndpoint_apply b a) hR
  exact hc.contDiffOn

/-- Differentiating actual radial-frame curvature along a parameter curve gives the native
covariant curvature derivative and the four frame-connection corrections. -/
theorem hasDerivAt_radialCurvatureComponent (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (a u v z : TangentSpace I p)
    {η : ℝ → TangentSpace I p} {t : ℝ} (hη : DifferentiableAt ℝ η t) (hηU : η t ∈ U) :
    let γ := fun s ↦ riemannianExp I M p (η s)
    let S := fun c s ↦ h.radialParallelEndpoint b (η s) c
    let D := fun c ↦ (leviCivitaConnection I M).alongCurve γ (S c) t
    HasDerivAt (fun s ↦ h.radialCurvatureComponent b a u v z (η s))
      (⟪D a, (leviCivitaConnection I M).curvatureTensor (γ t) (S u t) (S v t) (S z t)⟫_ℝ +
        ⟪S a t, (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M)
          (γ t) (curveVelocity I γ t) (S u t) (S v t) (S z t)⟫_ℝ +
        ⟪S a t, (leviCivitaConnection I M).curvatureTensor (γ t)
          (D u) (S v t) (S z t)⟫_ℝ +
        ⟪S a t, (leviCivitaConnection I M).curvatureTensor (γ t)
          (S u t) (D v) (S z t)⟫_ℝ +
        ⟪S a t, (leviCivitaConnection I M).curvatureTensor (γ t)
          (S u t) (S v t) (D z)⟫_ℝ) t := by
  dsimp only
  let γ := fun s ↦ riemannianExp I M p (η s)
  let S := fun c s ↦ h.radialParallelEndpoint b (η s) c
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    ((contMDiffAt_riemannianExp (h.subset_expDomain hηU)).mdifferentiableAt
      (by simp)).comp t hη.mdifferentiableAt
  have hS (c : TangentSpace I p) :
      MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
        (fun s ↦ TotalSpace.mk' E (γ s) (S c s)) t :=
    (((h.contMDiffOn_radialParallelEndpoint_apply b c).contMDiffAt
      (h.isOpen.mem_nhds hηU)).mdifferentiableAt (by simp)).comp t hη.mdifferentiableAt
  have hc (c : TangentSpace I p) :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (S c) (γ t)) t :=
    differentiableAt_sectionCoord γ (S c) (hS c)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  have hRc : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ
      (fun s ↦ (leviCivitaConnection I M).curvatureTensor (γ s) (S u s) (S v s) (S z s))
      (γ t)) t := by
    apply differentiableWithinAt_univ.mp
    exact (leviCivitaConnection I M).differentiableWithinAt_sectionCoord_curvatureTensor
      hγ.mdifferentiableWithinAt (hc u).differentiableWithinAt
      (hc v).differentiableWithinAt (hc z).differentiableWithinAt
  have hR := (leviCivitaConnection I M).alongCurveWithin_curvatureTensor
    (s := univ) uniqueDiffWithinAt_univ hγ.mdifferentiableWithinAt
    (hc u).differentiableWithinAt (hc v).differentiableWithinAt (hc z).differentiableWithinAt
  simp only [alongCurveWithin_univ, curveVelocityWithin_univ] at hR
  have hd := (isMetricCompatible_leviCivitaConnection I).hasDerivAt_inner_alongCurve hγ (hc a) hRc
  rw [hR] at hd
  simpa only [radialCurvatureComponent_apply, γ, S, inner_add_right, add_assoc] using hd

/-- Along a radial geodesic all four frame corrections vanish, so differentiating the actual
transported curvature component gives precisely the intrinsic covariant curvature derivative. -/
theorem hasDerivAt_radialCurvatureComponent_radial (h : IsNormalDomain I M p U)
    (b : OrthonormalBasis ι ℝ (TangentSpace I p)) (a u v z : TangentSpace I p)
    {x : TangentSpace I p} {t : ℝ} (ht : t • x ∈ U) :
    let γ := fun s : ℝ ↦ riemannianExp I M p (s • x)
    let S := fun c ↦ h.radialParallelEndpoint b (t • x) c
    HasDerivAt (fun s : ℝ ↦ h.radialCurvatureComponent b a u v z (s • x))
      ⟪S a, (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M)
        (γ t) (curveVelocity I γ t) (S u) (S v) (S z)⟫_ℝ t := by
  have hη : DifferentiableAt ℝ (fun s : ℝ ↦ s • x) t :=
    differentiableAt_id.smul_const x
  have hd := h.hasDerivAt_radialCurvatureComponent b a u v z hη
    ht
  simpa only [h.alongCurve_radialParallelEndpoint_eq_zero b ht,
    inner_zero_left, map_zero, LinearMap.zero_apply, inner_zero_right, zero_add, add_zero]
    using hd

local notation "V" => TangentSpace I p
local notation "∇" => leviCivitaConnection I M

variable (h : IsNormalDomain I M p U) (b : OrthonormalBasis ι ℝ (TangentSpace I p))

/-- The intrinsic curvature norm bounds each evaluation in the radial parallel frame. -/
theorem abs_radialCurvatureComponent_le {x : V} (hx : x ∈ U) {K : ℝ}
    (hK : ∇.riemannCurvatureNorm (riemannianExp I M p x) ≤ K) (a u v z : V) :
    |h.radialCurvatureComponent b a u v z x| ≤ K * ‖a‖ * ‖u‖ * ‖v‖ * ‖z‖ := by
  rw [radialCurvatureComponent_apply]
  simpa only [h.norm_radialParallelEndpoint b hx] using
    ∇.abs_inner_curvatureTensor_le _ hK (h.radialParallelEndpoint b x a)
      (h.radialParallelEndpoint b x u) (h.radialParallelEndpoint b x v)
      (h.radialParallelEndpoint b x z)

private theorem alongCurve_radialEndpoint_add_smul_eq (x w a : V)
    (hx : x + (0 : ℝ) • w ∈ U) :
    ∇.alongCurve (fun s : ℝ ↦ riemannianExp I M p (x + s • w))
      (fun s ↦ h.radialParallelEndpoint b (x + s • w) a) 0 =
      ∇.alongMap 𝓘(ℝ, V) (riemannianExp I M p)
        (fun y ↦ h.radialParallelEndpoint b y a) (x + (0 : ℝ) • w) w := by
  have hs := ((h.contMDiffOn_radialParallelEndpoint_apply b a).contMDiffAt
    (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hd : HasDerivAt (fun s : ℝ ↦ x + s • w) w 0 := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).hasDerivAt_add_smul_zero w
  have heq := ∇.alongMap_curveVelocity (f := riemannianExp I M p)
    (γ := fun s : ℝ ↦ x + s • w) (fun y ↦ h.radialParallelEndpoint b y a)
    hd.differentiableAt.mdifferentiableAt hs
  simpa only [Function.comp_def, curveVelocity_eq_deriv, hd.deriv] using heq.symm

private def radialCurvatureVariation (w a u v z y : V) : ℝ :=
  let q := riemannianExp I M p y
  let P := h.radialParallelEndpoint b y
  let e := mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) y w
  let F (c : V) := ∇.alongMap 𝓘(ℝ, V) (riemannianExp I M p)
    (fun y ↦ h.radialParallelEndpoint b y c) y w
  ⟪P a, ∇.derivCurvatureTensor ∇ q e (P u) (P v) (P z)⟫_ℝ +
    (⟪F a, ∇.curvatureTensor q (P u) (P v) (P z)⟫_ℝ +
    ⟪P a, ∇.curvatureTensor q (F u) (P v) (P z)⟫_ℝ +
    ⟪P a, ∇.curvatureTensor q (P u) (F v) (P z)⟫_ℝ +
    ⟪P a, ∇.curvatureTensor q (P u) (P v) (F z)⟫_ℝ)

private theorem fderiv_radialCurvatureComponent_apply {x : V} (hx : x ∈ U) (w a u v z : V) :
    fderiv ℝ (h.radialCurvatureComponent b a u v z) x w =
      h.radialCurvatureVariation b w a u v z x := by
  have hzero : x + (0 : ℝ) • w = x := by simp
  have hx₀ : x + (0 : ℝ) • w ∈ U := by simpa only [zero_smul, add_zero] using hx
  have hpath : HasDerivAt (fun s : ℝ ↦ x + s • w) w 0 := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) x).hasDerivAt_add_smul_zero w
  have hg₀ : HasDerivAt (fun s : ℝ ↦ h.radialCurvatureComponent b a u v z (x + s • w))
      (h.radialCurvatureVariation b w a u v z (x + (0 : ℝ) • w)) 0 := by
    have hd := h.hasDerivAt_radialCurvatureComponent b a u v z hpath.differentiableAt hx₀
    dsimp only at hd ⊢
    simp only [h.alongCurve_radialEndpoint_add_smul_eq b x w _ hx₀,
      curveVelocity_riemannianExp_add_smul (h.subset_expDomain hx₀)] at hd
    dsimp only [radialCurvatureVariation]
    rw [← add_assoc, ← add_assoc, ← add_assoc,
      add_comm ⟪_, ∇.derivCurvatureTensor ∇ (riemannianExp I M p (x + (0 : ℝ) • w))
        _ _ _ _⟫_ℝ _]
    exact hd
  have hs := (h.contDiffOn_radialCurvatureComponent b a u v z).contDiffAt (h.isOpen.mem_nhds hx)
  rw [hzero] at hg₀
  exact (hs.differentiableAt (by simp)).fderiv_apply_eq_of_hasDerivAt_add_smul hg₀ (by simp)

omit [I.Boundaryless] in
private theorem abs_frameCorrections_le (q : M) {K L : ℝ} (hK : ∇.riemannCurvatureNorm q ≤ K)
    (P F : V → TangentSpace I q) (hP : ∀ c, ‖P c‖ = ‖c‖) (hF : ∀ c, ‖F c‖ ≤ L * ‖c‖)
    (a u v z : V) :
    |⟪F a, ∇.curvatureTensor q (P u) (P v) (P z)⟫_ℝ +
      ⟪P a, ∇.curvatureTensor q (F u) (P v) (P z)⟫_ℝ +
      ⟪P a, ∇.curvatureTensor q (P u) (F v) (P z)⟫_ℝ +
      ⟪P a, ∇.curvatureTensor q (P u) (P v) (F z)⟫_ℝ| ≤
      4 * K * L * ‖a‖ * ‖u‖ * ‖v‖ * ‖z‖ := by
  have hK₀ := (∇.riemannCurvatureNorm_nonneg q).trans hK
  let B := K * L * ‖a‖ * ‖u‖ * ‖v‖ * ‖z‖
  have hbound (a' u' v' z' : TangentSpace I q)
      (hb : K * ‖a'‖ * ‖u'‖ * ‖v'‖ * ‖z'‖ ≤ B) :
      |⟪a', ∇.curvatureTensor q u' v' z'⟫_ℝ| ≤ B :=
    (∇.abs_inner_curvatureTensor_le q hK _ _ _ _).trans hb
  calc
    _ ≤ B + B + B + B := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · apply hbound
            simp only [hP, B]
            calc
              _ ≤ K * (L * ‖a‖) * ‖u‖ * ‖v‖ * ‖z‖ := by gcongr; exact hF a
              _ = _ := by ring
          · apply hbound
            simp only [hP, B]
            calc
              _ ≤ K * ‖a‖ * (L * ‖u‖) * ‖v‖ * ‖z‖ := by gcongr; exact hF u
              _ = _ := by ring
        · apply hbound
          simp only [hP, B]
          calc
            _ ≤ K * ‖a‖ * ‖u‖ * (L * ‖v‖) * ‖z‖ := by gcongr; exact hF v
            _ = _ := by ring
      · apply hbound
        simp only [hP, B]
        calc
          _ ≤ K * ‖a‖ * ‖u‖ * ‖v‖ * (L * ‖z‖) := by gcongr; exact hF z
          _ = _ := by ring
    _ = _ := by dsimp only [B]; ring

/-- Along an affine variation through `x`, differentiating transported curvature costs the
intrinsic derivative and four frame corrections. The exponential differential bound is
required only in the direction of the variation along the segment to `x`. -/
theorem abs_fderiv_radialCurvatureComponent_le {x : V} (hx : x ∈ U) (w a u v z : V)
    {K A D : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∇.riemannCurvatureNorm
      (riemannianExp I M p (t • x)) ≤ K)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) (t • x) w‖ ≤ A * ‖w‖)
    (hD : ∀ d a₁ a₂ a₃ : TangentSpace I (riemannianExp I M p x),
      ‖∇.derivCurvatureTensor ∇ (riemannianExp I M p x) d a₁ a₂ a₃‖ ≤
        D * ‖d‖ * ‖a₁‖ * ‖a₂‖ * ‖a₃‖) :
    |fderiv ℝ (h.radialCurvatureComponent b a u v z) x w| ≤
      (D * A + 2 * K ^ 2 * A * ‖x‖) * ‖w‖ * ‖a‖ * ‖u‖ * ‖v‖ * ‖z‖ := by
  by_cases hw : w = 0
  · simp [hw]
  let : Nontrivial V := nontrivial_of_ne _ _ hw
  have hD₀ := ∇.nonneg_of_norm_derivCurvatureTensor_le (p := p) ∇ hD
  let q := riemannianExp I M p x
  let P := h.radialParallelEndpoint b x
  let e := mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) x w
  have hKx : ∇.riemannCurvatureNorm q ≤ K := by
    simpa only [one_smul, q] using hK 1 (right_mem_Icc.mpr zero_le_one)
  have he : ‖e‖ ≤ A * ‖w‖ := by
    exact (congrArg (fun y : V ↦ ‖mfderiv 𝓘(ℝ, V) I (riemannianExp I M p) y w‖)
      (one_smul ℝ x).symm).trans_le (hA 1 (right_mem_Icc.mpr zero_le_one))
  have hP (c : V) : ‖P c‖ = ‖c‖ := h.norm_radialParallelEndpoint b hx c
  let Dp (c : V) : TangentSpace I q := ∇.alongMap 𝓘(ℝ, V) (riemannianExp I M p)
    (fun y ↦ h.radialParallelEndpoint b y c) x w
  have hDp (c : V) : ‖Dp c‖ ≤ (K * A * ‖x‖ * ‖w‖ / 2) * ‖c‖ := by
    rw [div_mul_eq_mul_div]
    exact h.norm_alongMap_radialParallelEndpoint_le b w c hx hK hA
  rw [h.fderiv_radialCurvatureComponent_apply b hx]
  have hderiv : |⟪P a, ∇.derivCurvatureTensor ∇ q e (P u) (P v) (P z)⟫_ℝ| ≤
      D * A * ‖w‖ * ‖a‖ * ‖u‖ * ‖v‖ * ‖z‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hD e (P u) (P v) (P z)) (norm_nonneg _)).trans ?_
    simp only [hP]
    calc
      _ ≤ ‖a‖ * (D * (A * ‖w‖) * ‖u‖ * ‖v‖ * ‖z‖) := by gcongr
      _ = _ := by ring
  dsimp only [radialCurvatureVariation]
  refine (abs_add_le _ _).trans (add_le_add hderiv
    (abs_frameCorrections_le q hKx P Dp hP hDp a u v z) |>.trans_eq ?_)
  ring

end IsNormalDomain

end TauCeti.Manifold

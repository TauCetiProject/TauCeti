/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Isothermal.Divergence
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.Trace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Boundary isothermal charts from a scalar harmonic height

On a half-disc let the real function `v` solve the scalar isothermal divergence equation,
vanish on the flat boundary and have positive inward derivative at the centre. The covector
`dv ∘ J` integrates to a real potential `u`. The map `u + I v` intertwines `J` and multiplication
by `I`, is real on the flat boundary and has positive determinant at the centre. It gives a
smooth chart with smooth inverse after shrinking. The hypothesis on the scalar function is
the local Dirichlet input to the construction.
-/

public noncomputable section

open Complex ContinuousAlternatingMap Filter Function Metric Set
open scoped ContDiff Gradient Topology

namespace TauCeti.Beltrami

private theorem twoForm_eq_zero_of_one_I {η : ℂ [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ![(1 : ℂ), I] = 0) : η = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply basisOneI.ext_alternating
  intro u hu
  have hne : u 0 ≠ u 1 := fun h ↦ Fin.zero_ne_one (hu h)
  have h01 (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases h01 (u 0) with h0 | h0
  · have h1 : u 1 = 1 := (h01 (u 1)).resolve_left
      fun h ↦ hne (h0.trans h.symm)
    have h : (fun i ↦ basisOneI (u i)) = ![(1 : ℂ), I] := by
      funext i
      fin_cases i <;> simp [h0, h1]
    rw [h]
    exact hη
  · have h1 : u 1 = 0 := (h01 (u 1)).resolve_right
      fun h ↦ hne (h0.trans h.symm)
    have h : (fun i ↦ basisOneI (u i)) = ![(1 : ℂ), I] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext i
      fin_cases i <;> simp [h0, h1]
    rw [h, AlternatingMap.map_swap _ _ Fin.zero_ne_one]
    simp [hη]

/-- Integrate the conjugate covector on the half-disc, using the same radial integral to obtain
a smooth extension of the potential to the full disc. -/
theorem exists_isothermalConjugatePotential {x : ℂ} {r : ℝ} (hr : 0 < r) (hx : x.im = 0)
    {J : ℂ → ℂ →L[ℝ] ℂ} {v : ℂ → ℝ}
    (hJ : ContDiffOn ℝ ∞ J (ball x r)) (hv : ContDiffOn ℝ ∞ v (ball x r))
    (hJalg : ∀ z ∈ ball x r ∩ {z : ℂ | 0 ≤ z.im},
      (∀ w, J z (J z w) = -w) ∧ 0 < (J z 1).im)
    (hdiv : ∀ z ∈ ball x r ∩ {z : ℂ | 0 ≤ z.im},
      LinearMap.trace ℝ ℂ (fderivWithin ℝ (fun y ↦ isothermalEllipticCoefficient (J y) (∇ v y))
        (ball x r ∩ {z : ℂ | 0 ≤ z.im}) z).toLinearMap = 0) :
    ∃ u : ℂ → ℝ, ContDiffOn ℝ ∞ u (ball x r) ∧ u x = 0 ∧
      ∀ z ∈ ball x r ∩ {z : ℂ | 0 ≤ z.im}, fderiv ℝ u z = isothermalConjugateCovector J v z := by
  let S := ball x r ∩ {z : ℂ | 0 ≤ z.im}
  let α := isothermalConjugateCovector J v
  let β := fun z ↦ ofSubsingletonLIE (0 : Fin 1) (α z)
  have hS := (convex_ball x r).inter (convex_halfSpace_ge imCLM.isLinear 0)
  have hSu : UniqueDiffOn ℝ S := isOpen_ball.uniqueDiffOn_inter_setOf_im_nonneg
  have hxS : x ∈ S := ⟨mem_ball_self hr, by simp [hx]⟩
  have hvd : ContDiffOn ℝ ∞ (fderiv ℝ v) (ball x r) :=
    hv.fderiv_of_isOpen isOpen_ball (by simp)
  have hα : ContDiffOn ℝ ∞ α (ball x r) := hvd.clm_comp hJ
  have hβ : ContDiffOn ℝ ∞ β (ball x r) :=
    (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).contDiff.comp_contDiffOn hα
  have hclosed (z : ℂ) (hz : z ∈ S) : extDerivWithin β S z = 0 := by
    have hm := isOpen_ball.mem_nhds hz.1
    have hdiff := (hβ.differentiableOn (by simp) z hz.1).differentiableAt hm
    have he : extDerivWithin β S z = extDeriv β z := by
      rw [extDerivWithin, extDeriv, fderivWithin_eq_fderiv (hSu z hz) hdiff]
    rw [he]
    apply twoForm_eq_zero_of_one_I
    rw [extDeriv_isothermalConjugateCovector_eq_neg_divergenceWithin hz (hSu z hz)
      ((hJ.differentiableOn (by simp) z hz.1).differentiableAt hm)
      ((hvd.differentiableOn (by simp) z hz.1).differentiableAt hm) hJalg, hdiv z hz, neg_zero]
  let P : ℂ → ℂ [⋀^Fin 0]→L[ℝ] ℝ := poincareHomotopy x β
  let e := constOfIsEmptyLIE ℝ ℂ ℝ (Fin 0)
  let u := fun z ↦ e.symm (P z)
  have hP : ContDiffOn ℝ ∞ P (ball x r) :=
    ((convex_ball x r).starConvex (mem_ball_self hr)).contDiffOn_poincareHomotopy isOpen_ball hβ
  have hu : ContDiffOn ℝ ∞ u (ball x r) := e.symm.contDiff.comp_contDiffOn hP
  refine ⟨u, hu, by simp [u, P, poincareHomotopy_self], fun z hz ↦ ?_⟩
  have h := hS.extDerivWithin_poincareHomotopy hSu hxS
    (hβ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞) |>.mono inter_subset_left) hclosed hz
  have hP' : P = fun y ↦ constOfIsEmpty ℝ ℂ (Fin 0) (u y) := by
    funext y
    exact (e.apply_symm_apply (P y)).symm
  change extDerivWithin P S z = β z at h
  rw [hP', extDerivWithin_constOfIsEmpty u (hSu z hz),
    fderivWithin_eq_fderiv (hSu z hz)
      ((hu.differentiableOn (by simp) z hz.1).differentiableAt (isOpen_ball.mem_nhds hz.1))] at h
  exact (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).injective h

/-- The tangential derivative of a smooth height that vanishes on the flat side is zero. -/
private theorem fderiv_apply_one_eq_zero_of_eq_zero_on_real {x : ℂ} {r : ℝ}
    (hx : x.im = 0) (hr : 0 < r) {v : ℂ → ℝ} (hd : DifferentiableAt ℝ v x)
    (hzero : ∀ z ∈ ball x r, z.im = 0 → v z = 0) : fderiv ℝ v x 1 = 0 := by
  let γ : ℝ → ℂ := fun t ↦ x + (t : ℂ)
  have hγ : HasFDerivAt γ ofRealCLM 0 := ofRealCLM.hasFDerivAt.const_add x
  have hdx : HasFDerivAt v (fderiv ℝ v x) (γ 0) := by simpa [γ] using hd.hasFDerivAt
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ ball x r := by
    apply hγ.continuousAt
    exact isOpen_ball.mem_nhds (by simpa [γ] using (mem_ball_self hr : x ∈ ball x r))
  have he : v ∘ γ =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) :=
    hmem.mono fun t ht ↦ hzero (γ t) ht (by simp [γ, hx])
  have h := (hdx.comp 0 hγ).congr_of_eventuallyEq he.symm
  have hh := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (h.unique (hasFDerivAt_const 0 0))
  simpa [ContinuousLinearMap.comp_apply] using hh

private theorem fderiv_complexPotential (u v : ℂ → ℝ) (z : ℂ)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (w : ℂ) :
    fderiv ℝ (fun y ↦ (u y : ℂ) + I * (v y : ℂ)) z w =
      (fderiv ℝ u z w : ℂ) + I * (fderiv ℝ v z w : ℂ) := by
  have hU := ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt
  have hV := (I • ofRealCLM : ℝ →L[ℝ] ℂ).hasFDerivAt.comp z hv.hasFDerivAt
  have h := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) (hU.add hV).fderiv
  exact h

/-- If `du = dv ∘ J` and `J² = -id`, the complex potential intertwines the given structure
and multiplication by `I`. -/
private theorem fderiv_complexPotential_intertwines (u v : ℂ → ℝ) (z : ℂ)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) {J : ℂ →L[ℝ] ℂ}
    (hJ : ∀ w, J (J w) = -w)
    (h : fderiv ℝ u z = (fderiv ℝ v z).comp J) (w : ℂ) :
    fderiv ℝ (fun y ↦ (u y : ℂ) + I * (v y : ℂ)) z (J w) =
      I * fderiv ℝ (fun y ↦ (u y : ℂ) + I * (v y : ℂ)) z w := by
  rw [fderiv_complexPotential u v z hu hv, fderiv_complexPotential u v z hu hv, h]
  simp only [ContinuousLinearMap.comp_apply, hJ, map_neg, ofReal_neg]
  rw [mul_add, ← mul_assoc I I, I_mul_I, neg_one_mul]
  ring

private theorem det_fderiv_complexPotential_pos (u v : ℂ → ℝ) (z : ℂ)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) {J : ℂ →L[ℝ] ℂ}
    (h : fderiv ℝ u z = (fderiv ℝ v z).comp J) (hc : 0 < (J 1).im)
    (ht : fderiv ℝ v z 1 = 0) (hn : 0 < fderiv ℝ v z I) :
    0 < LinearMap.det (fderiv ℝ (fun y ↦ (u y : ℂ) + I * (v y : ℂ)) z).toLinearMap := by
  rw [LinearMap.det_complex]
  change 0 < (fderiv ℝ (fun y ↦ (u y : ℂ) + I * (v y : ℂ)) z 1).re *
    (fderiv ℝ (fun y ↦ (u y : ℂ) + I * (v y : ℂ)) z I).im -
    (fderiv ℝ (fun y ↦ (u y : ℂ) + I * (v y : ℂ)) z I).re *
    (fderiv ℝ (fun y ↦ (u y : ℂ) + I * (v y : ℂ)) z 1).im
  rw [fderiv_complexPotential u v z hu hv, fderiv_complexPotential u v z hu hv]
  have hure : fderiv ℝ u z 1 = (J 1).im * fderiv ℝ v z I := by
    rw [h, ContinuousLinearMap.comp_apply,
      (fderiv ℝ v z).apply_eq_re_smul_one_add_im_smul_I (J 1), ht, smul_zero, zero_add, smul_eq_mul]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, zero_mul,
    one_mul, sub_zero, zero_add, add_zero, ht, hure, mul_zero]
  exact mul_pos (mul_pos hc hn) hn

/-- For a smooth flux, vanishing divergence in the open half-disc gives vanishing divergence
within the half-disc on the flat side as well. -/
private theorem isothermal_divergenceWithin_eq_zero {x : ℂ} {r : ℝ}
    {J : ℂ → ℂ →L[ℝ] ℂ} {v : ℂ → ℝ}
    (hJ : ContDiffOn ℝ ∞ J (ball x r)) (hv : ContDiffOn ℝ ∞ v (ball x r))
    (hdiv : ∀ z ∈ ball x r ∩ {z : ℂ | 0 < z.im},
      LinearMap.trace ℝ ℂ
        (fderiv ℝ (fun y ↦ isothermalEllipticCoefficient (J y) (∇ v y)) z).toLinearMap = 0)
    {z : ℂ} (hz : z ∈ ball x r ∩ {z : ℂ | 0 ≤ z.im}) :
    LinearMap.trace ℝ ℂ (fderivWithin ℝ (fun y ↦ isothermalEllipticCoefficient (J y) (∇ v y))
      (ball x r ∩ {z : ℂ | 0 ≤ z.im}) z).toLinearMap = 0 := by
  let S := ball x r ∩ {z : ℂ | 0 ≤ z.im}
  let F := fun y ↦ isothermalEllipticCoefficient (J y) (∇ v y)
  have hA : ContDiffOn ℝ ∞ (fun y ↦ isothermalEllipticCoefficient (J y)) (ball x r) :=
    (hJ.clm_comp contDiffOn_const).neg
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ v) (ball x r) := hv.fderiv_of_isOpen isOpen_ball (by simp)
  have hgrad : ContDiffOn ℝ ∞ (∇ v) (ball x r) :=
    (InnerProductSpace.toDual ℝ ℂ).symm.contDiff.comp_contDiffOn hD
  have hF : ContDiffOn ℝ ∞ F (ball x r) := hA.clm_apply hgrad
  have hFd := (hF.differentiableOn (by simp) z hz.1).differentiableAt
    (isOpen_ball.mem_nhds hz.1)
  rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffOn_inter_setOf_im_nonneg z hz) hFd]
  let d := fun c ↦ LinearMap.trace ℝ ℂ (fderiv ℝ F c).toLinearMap
  have hd : ContinuousOn d S :=
    continuous_trace.comp_continuousOn ((hF.continuousOn_fderiv_of_isOpen isOpen_ball
      (by simp)).mono inter_subset_left)
  have hd0 : EqOn d 0 (interior S) := by
    intro y hy
    rw [interior_inter_setOf_im_nonneg isOpen_ball] at hy
    exact hdiv y hy
  exact hd0.of_subset_closure hd continuousOn_const interior_subset
    (subset_closure_interior_inter_setOf_im_nonneg isOpen_ball) hz

private theorem height_nonneg_iff_of_inward_pos {v : ℂ → ℝ} {x : ℂ} {r : ℝ} (hx : x.im = 0)
    (hv : ∀ z ∈ ball x r, DifferentiableAt ℝ v z)
    (hzero : ∀ z ∈ ball x r, z.im = 0 → v z = 0)
    (hpos : ∀ z ∈ ball x r, 0 < fderiv ℝ v z I) {z : ℂ} (hz : z ∈ ball x r) :
    0 ≤ v z ↔ 0 ≤ z.im := by
  let L : ℝ →L[ℝ] ℂ := I • ofRealCLM
  let e : ℝ →ᵃ[ℝ] ℂ := L.toLinearMap.toAffineMap + AffineMap.const ℝ ℝ (z.re : ℂ)
  have he (t : ℝ) : e t = (z.re : ℂ) + (t : ℂ) * I := by
    change I * (t : ℂ) + (z.re : ℂ) = _
    ring
  have he0 : e 0 = (z.re : ℂ) := by simp [he]
  have hei : e z.im = z := by rw [he, Complex.re_add_im]
  let D := e ⁻¹' ball x r
  have hD : Convex ℝ D := (convex_ball x r).affine_preimage e
  have h0 : 0 ∈ D := by
    change e 0 ∈ ball x r
    rw [he0, mem_ball, dist_eq_norm]
    have h : (z.re : ℂ) - x = ((z - x).re : ℂ) := by
      apply Complex.ext <;> simp [hx]
    rw [h, norm_real, Real.norm_eq_abs]
    exact (abs_re_le_norm (z - x)).trans_lt (by simpa only [dist_eq_norm] using mem_ball.1 hz)
  have hzi : z.im ∈ D := by
    change e z.im ∈ ball x r
    rwa [hei]
  have hd (t : ℝ) (ht : t ∈ D) : HasFDerivAt (v ∘ e) ((fderiv ℝ v (e t)).comp L) t := by
    have hE : HasFDerivAt e L t := by
      have h : HasFDerivAt (fun p : ℝ ↦ L p + (z.re : ℂ)) L t :=
        L.hasFDerivAt.add_const _
      exact h.congr_of_eventuallyEq (.of_forall fun p ↦ by rw [he]; simp [L, mul_comm, add_comm])
    exact (hv _ ht).hasFDerivAt.comp t hE
  have hM : StrictMonoOn (v ∘ e) D := strictMonoOn_of_deriv_pos hD
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [(hd t (interior_subset ht)).hasDerivAt.deriv]
      change 0 < fderiv ℝ v (e t) (I * (1 : ℂ))
      have ht' : t ∈ D := interior_subset ht
      simpa only [mul_one] using hpos _ ht'
  have hv0 : v (e 0) = 0 := hzero _ h0 (by simp [he0])
  simpa only [Function.comp_apply, hv0, hei] using hM.le_iff_le h0 hzi

/-- Near a flat-side point where the normal derivative is positive, the height determines the
same closed side as the imaginary coordinate. -/
private theorem exists_ball_height_nonneg_iff {v : ℂ → ℝ} {x : ℂ} {r : ℝ} (hx : x.im = 0)
    (hr : 0 < r) (hv : ContDiffOn ℝ ∞ v (ball x r))
    (hzero : ∀ z ∈ ball x r, z.im = 0 → v z = 0) (hn : 0 < fderiv ℝ v x I) :
    ∃ R > 0, ball x R ⊆ ball x r ∧ ∀ z ∈ ball x R, 0 ≤ v z ↔ 0 ≤ z.im := by
  let a := fun z ↦ fderiv ℝ v z I
  have hxB : x ∈ ball x r := mem_ball_self hr
  have hd : ContinuousAt (fderiv ℝ v) x :=
    (hv.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).continuousAt
      (isOpen_ball.mem_nhds hxB)
  have ha : ContinuousAt a x := (ContinuousLinearMap.apply ℝ ℝ I).continuous.continuousAt.comp hd
  have hN : ball x r ∩ {z | 0 < a z} ∈ 𝓝 x :=
    inter_mem (isOpen_ball.mem_nhds hxB) (ha (Ioi_mem_nhds hn))
  obtain ⟨R, hR, hR'⟩ := Metric.mem_nhds_iff.1 hN
  have hsub : ball x R ⊆ ball x r := hR'.trans inter_subset_left
  exact ⟨R, hR, hsub, fun z hz ↦ height_nonneg_iff_of_inward_pos hx
    (fun y hy ↦ (hv.differentiableOn (by simp) y (hsub hy)).differentiableAt
      (isOpen_ball.mem_nhds (hsub hy))) (fun y hy ↦ hzero y (hsub hy))
    (fun y hy ↦ (hR' hy).2) hz⟩

/-- A smooth isothermal harmonic height with zero flat boundary values and positive inward
derivative gives a smooth isothermal chart near the real centre of the half-disc. -/
theorem exists_boundary_isothermal_chart_of_divergence_eq_zero {x : ℂ} {r : ℝ}
    (hr : 0 < r) (hx : x.im = 0) {J : ℂ → ℂ →L[ℝ] ℂ} {v : ℂ → ℝ}
    (hJ : ContDiffOn ℝ ∞ J (ball x r)) (hv : ContDiffOn ℝ ∞ v (ball x r))
    (hJalg : ∀ z ∈ ball x r ∩ {z : ℂ | 0 ≤ z.im},
      (∀ w, J z (J z w) = -w) ∧ 0 < (J z 1).im)
    (hdiv : ∀ z ∈ ball x r ∩ {z : ℂ | 0 < z.im},
      LinearMap.trace ℝ ℂ
        (fderiv ℝ (fun y ↦ isothermalEllipticCoefficient (J y) (∇ v y)) z).toLinearMap = 0)
    (hzero : ∀ z ∈ ball x r, z.im = 0 → v z = 0) (hn : 0 < fderiv ℝ v x I) :
    ∃ (u : ℂ → ℝ) (Θ : OpenPartialHomeomorph ℂ ℂ),
      ContDiffOn ℝ ∞ u (ball x r) ∧ Θ x = 0 ∧ x ∈ Θ.source ∧ Θ.source ⊆ ball x r ∧
      (∀ z, Θ z = (u z : ℂ) + I * (v z : ℂ)) ∧
      ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target ∧
      0 < LinearMap.det (fderiv ℝ Θ x).toLinearMap ∧
      (∀ z ∈ Θ.source ∩ {z : ℂ | 0 ≤ z.im}, ∀ w, fderiv ℝ Θ z (J z w) = I * fderiv ℝ Θ z w) ∧
      (∀ z ∈ Θ.source, z.im = 0 → (Θ z).im = 0) ∧
      ∀ z ∈ Θ.source, 0 ≤ (Θ z).im ↔ 0 ≤ z.im := by
  obtain ⟨u, hu, hux, hdu⟩ := exists_isothermalConjugatePotential hr hx hJ hv hJalg
    (fun _ hz ↦ isothermal_divergenceWithin_eq_zero hJ hv hdiv hz)
  let g : ℂ → ℂ := fun z ↦ (u z : ℂ) + I * (v z : ℂ)
  have hg : ContDiffOn ℝ ∞ g (ball x r) :=
    (ofRealCLM.contDiff.comp_contDiffOn hu).add
      ((I • ofRealCLM : ℝ →L[ℝ] ℂ).contDiff.comp_contDiffOn hv)
  have hxB : x ∈ ball x r := mem_ball_self hr
  have hxH : x ∈ ball x r ∩ {z : ℂ | 0 ≤ z.im} := ⟨hxB, by simp [hx]⟩
  have hud (z : ℂ) (hz : z ∈ ball x r) : DifferentiableAt ℝ u z :=
    (hu.differentiableOn (by simp) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hvd (z : ℂ) (hz : z ∈ ball x r) : DifferentiableAt ℝ v z :=
    (hv.differentiableOn (by simp) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have hdet : 0 < LinearMap.det (fderiv ℝ g x).toLinearMap :=
    det_fderiv_complexPotential_pos u v x (hud _ hxB) (hvd _ hxB) (hdu _ hxH)
      (hJalg _ hxH).2 (fderiv_apply_one_eq_zero_of_eq_zero_on_real hx hr (hvd _ hxB) hzero) hn
  obtain ⟨R, hR, hRB, hside⟩ := exists_ball_height_nonneg_iff hx hr hv hzero hn
  let e := (LinearMap.equivOfDetNeZero _ hdet.ne').toContinuousLinearEquiv
  obtain ⟨Θ, hΘ, hxΘ, hΘR, hsymm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph (hg.mono hRB) isOpen_ball (mem_ball_self hR)
      (by simp) (e := e) rfl
  have hΘB := hΘR.trans hRB
  refine ⟨u, Θ, hu, ?_, hxΘ, hΘB, fun z ↦ congrFun hΘ z, hΘ ▸ hg.mono hΘB, hsymm,
    hΘ ▸ hdet, ?_, ?_, ?_⟩
  · rw [hΘ]
    simp [g, hux, hzero x hxB hx]
  · intro z hz w
    rw [hΘ]
    have hzH : z ∈ ball x r ∩ {z : ℂ | 0 ≤ z.im} := ⟨hΘB hz.1, hz.2⟩
    exact fderiv_complexPotential_intertwines u v z (hud _ hzH.1) (hvd _ hzH.1)
      (hJalg _ hzH).1 (hdu _ hzH) w
  · intro z hz hz0
    rw [hΘ]
    simp [g, hzero z (hΘB hz) hz0]
  · intro z hz
    rw [hΘ]
    simpa [g, Complex.mul_im] using hside z (hΘR hz)

end TauCeti.Beltrami

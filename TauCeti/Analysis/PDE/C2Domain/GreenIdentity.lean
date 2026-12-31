/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.Sobolev.Fractional.Boundary
public import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.Basic
import TauCeti.Analysis.BoundedVariation.LipschitzDomain.C2Domain
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Gradient.Affine
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.InteriorCone
import TauCeti.Analysis.Sobolev.LipschitzDomain.C2Domain.NormalEstimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Growth
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.Bochner.Set
import TauCeti.Topology.MetricSpace.Bounded

/-!
# Green's second identity on a bounded `C²` domain

Let `Ω ⊆ ℝ × E`, `dim E ≥ 1`, be a bounded `C²` domain with outer unit normal `ν` and surface
measure `σ`. The divergence theorem for the field `f ∇g - g ∇f` gives Green's second identity

`∫_Ω (f Δg - g Δf) = ∫_{∂Ω} (f ∂g/∂ν - g ∂f/∂ν) dσ`

for functions of class `C²` near the closure of `Ω`
(`Set.IsC2Domain.setIntegral_mul_laplacian_sub_mul_laplacian`).

In potential theory one of the functions, `u`, is harmonic in `Ω` and only continuous up to the
boundary, and its normal derivative exists as a uniform limit along the normals,

`⟪ν x, ∇u(x - h ν x)⟫ → g x` as `h → 0⁺`, uniformly for `x ∈ ∂Ω`.

The tangential derivatives of such a function can be unbounded near the boundary. The identity
still holds with `g` in place of `∂u/∂ν`: for `ψ` of class `C²` near the closure of `Ω`,

`∫_{∂Ω} (g ψ - u ∂ψ/∂ν) dσ = -∫_Ω u Δψ`

(`Set.IsC2Domain.integral_mul_sub_mul_inner_gradient`).

The textbook proof applies the classical identity on the parallel domains and transports the
integrals over the parallel surfaces `{x - h ν x}` back to `∂Ω`. Here we translate `u` instead, so
that no other surface occurs. By a partition of unity, `ψ` may be supported near one point of the
closure of `Ω`. Near a boundary point `x₀`, put `v = ν x₀`; the translates `u_t(y) = u(y - t v)` are
harmonic near the part of the closure of `Ω` in the support of `ψ`, so the classical identity holds
for `ψ` and `u_t`. As `t → 0⁺`, `u_t → u` uniformly. The normal derivatives converge as well: a
point `z = y - t v`, `y ∈ ∂Ω`, lies on the normal line at a nearest boundary point `y'`, whence
`⟪ν y', ∇u(z)⟫` is close to `g y'`. The error `⟪ν y - ν y', ∇u(z)⟫` tends to `0`, since
`|ν y - ν y'| = O(t)`, while `t |∇u(z)|` is at most a multiple of the oscillation of `u` on a ball
of radius proportional to `t`, by the interior gradient estimate for harmonic functions.

## Main results

* `Set.IsC2Domain.setIntegral_mul_laplacian_sub_mul_laplacian`: Green's second identity.
* `Set.IsC2Domain.integral_mul_sub_mul_inner_gradient`: Green's second identity for a harmonic
  function that has a normal derivative on the boundary in the sense of uniform limits.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, §6.1 (Green's theorems) and
  Theorem 6.13 (normal derivatives as uniform limits along the normals).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology TauCeti
open scoped Gradient Laplacian RealInnerProductSpace

namespace Set.IsC2Domain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set (WithLp 2 (ℝ × E))} {f g u ψ : WithLp 2 (ℝ × E) → ℝ}

/-! ### The normal derivatives of the translates -/

variable [FiniteDimensional ℝ E]

/-- Let `ball z r ⊆ Ω`, where the harmonic function `u` oscillates by at most `η`, and let `y`, `y'`
be boundary points with `‖y - y'‖ ≤ k r`. Then changing the normal from `ν y` to `ν y'` changes the
normal derivative of `u` at `z` by at most a multiple of `η`. The factor `r` in the variation of the
normal compensates the factor `r⁻¹` in the gradient estimate. -/
private theorem abs_inner_outerUnitNormal_sub_gradient_le (hu : HarmonicOnNhd u Ω) {L : ℝ}
    (hL : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
      ‖Ω.outerUnitNormal x - Ω.outerUnitNormal y‖ ≤ L * ‖x - y‖)
    {y y' z : WithLp 2 (ℝ × E)} (hy : y ∈ frontier Ω) (hy' : y' ∈ frontier Ω) {k r η : ℝ}
    (hr : 0 < r) (hyy' : ‖y - y'‖ ≤ k * r) (hball : ball z r ⊆ Ω)
    (hη : ∀ w ∈ ball z r, |u w - u z| ≤ η) :
    |⟪Ω.outerUnitNormal y - Ω.outerUnitNormal y', ∇ u z⟫| ≤
      |L| * k * (2 * (2 ^ finrank ℝ (WithLp 2 (ℝ × E)) * finrank ℝ (WithLp 2 (ℝ × E)))) * η := by
  have hν : ‖Ω.outerUnitNormal y - Ω.outerUnitNormal y'‖ ≤ |L| * (k * r) :=
    (hL y hy y' hy').trans (by gcongr; exact le_abs_self L)
  have hr2 : 2 * (r / 2) = r := by ring
  have hgrad : ‖∇ u z‖ ≤
      2 ^ finrank ℝ (WithLp 2 (ℝ × E)) * finrank ℝ (WithLp 2 (ℝ × E)) / (r / 2) * η := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    exact HarmonicOnNhd.norm_fderiv_le_of_norm_sub_le (c := u z) (by rw [hr2]; exact hu.mono hball)
      (by rw [hr2]; exact hη) (half_pos hr)
  calc _ ≤ ‖Ω.outerUnitNormal y - Ω.outerUnitNormal y'‖ * ‖∇ u z‖ := abs_real_inner_le_norm _ _
    _ ≤ |L| * (k * r) * (2 ^ finrank ℝ (WithLp 2 (ℝ × E)) * finrank ℝ (WithLp 2 (ℝ × E)) /
          (r / 2) * η) :=
        mul_le_mul hν hgrad (norm_nonneg _) ((norm_nonneg _).trans hν)
    _ = _ := by field_simp

/-- **The normal derivatives of the translates.** If the normal derivatives of the harmonic
function `u` converge to `g` uniformly along the normal lines, then on a part `U` of the boundary
from which `-v` leads into `Ω` the derivatives `∂u(· - t v)/∂ν` converge to `g` uniformly.

The point `y - t v` is `y' - h ν(y')` for a nearest boundary point `y'`, where `h ≤ t ‖v‖`, so the
derivative of `u` there in the direction `ν y'` is close to `g y'`, hence to `g y`. -/
private theorem tendstoUniformlyOn_inner_gradient_sub_smul (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hu : HarmonicOnNhd u Ω) (huc : ContinuousOn u (closure Ω))
    (hg : TendstoUniformlyOn (fun (h : ℝ) x ↦ ⟪Ω.outerUnitNormal x,
      ∇ u (x - h • Ω.outerUnitNormal x)⟫) g (𝓝[>] 0) (frontier Ω))
    (hgc : ContinuousOn g (frontier Ω)) {v : WithLp 2 (ℝ × E)} {c : ℝ} (hc : 0 < c)
    {U : Set (WithLp 2 (ℝ × E))}
    (hU : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ closure Ω ∩ U, closedBall (y - t • v) (c * t) ⊆ Ω) :
    TendstoUniformlyOn (fun (t : ℝ) x ↦ ⟪Ω.outerUnitNormal x, ∇ u (x - t • v)⟫) g (𝓝[>] 0)
      (frontier Ω ∩ U) := by
  have hcf : IsCompact (frontier Ω) := hb.isCompact_frontier
  obtain ⟨L, hL⟩ := hΩ.exists_abs_inner_outerUnitNormal_le_of_isCompact_frontier hcf
  rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
  intro ε hε
  -- The change of the normal costs at most `C η` if `u` oscillates by at most `η` near `y - t v`.
  set C : ℝ := |L| * (2 * ‖v‖ / c) *
    (2 * (2 ^ finrank ℝ (WithLp 2 (ℝ × E)) * finrank ℝ (WithLp 2 (ℝ × E))))
  obtain ⟨η, hη, hCη⟩ : ∃ η > 0, C * η < ε / 3 := exists_pos_mul_lt (by positivity) C
  obtain ⟨δ₁, hδ₁, hδg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hg (ε / 3) (by positivity))
  obtain ⟨δ₂, hδ₂, hgδ⟩ := Metric.uniformContinuousOn_iff.1
    (hcf.uniformContinuousOn_of_continuous hgc) (ε / 3) (by positivity)
  obtain ⟨δ₃, hδ₃, huδ⟩ := Metric.uniformContinuousOn_iff.1
    (hb.isCompact_closure.uniformContinuousOn_of_continuous huc) η hη
  have hsmall (k : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), k * t < δ :=
    nhdsWithin_le_nhds (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds hδ))
  filter_upwards [hU, hsmall ‖v‖ hδ₁, hsmall (2 * ‖v‖) hδ₂, hsmall c hδ₃, self_mem_nhdsWithin]
    with t htU ht₁ ht₂ ht₃ (ht : 0 < t) y ⟨hy, hyU⟩
  set z := y - t • v
  have hball : closedBall z (c * t) ⊆ Ω := htU y ⟨frontier_subset_closure hy, hyU⟩
  have hct : 0 < c * t := by positivity
  have hz : z ∈ Ω := hball (mem_closedBall_self hct.le)
  have hyΩ : y ∉ Ω := (hΩ.isOpen.frontier_eq ▸ hy).2
  obtain ⟨y', hy', hdist, hnear⟩ := hΩ.exists_mem_frontier_eq_sub_infDist_smul_outerUnitNormal hz
    (fun h ↦ hyΩ (h ▸ mem_univ y))
  have hzy : dist z y = ‖v‖ * t := by simp [z, norm_smul, abs_of_pos ht, mul_comm]
  have hh : infDist z Ωᶜ ≤ ‖v‖ * t := hzy ▸ infDist_le_dist_of_mem hyΩ
  have hh0 : 0 < infDist z Ωᶜ :=
    hdist ▸ dist_pos.2 fun h ↦ (hΩ.isOpen.frontier_eq ▸ hy').2 (h ▸ hz)
  have hyy' : dist y' y ≤ 2 * ‖v‖ * t := by linarith [dist_triangle y' z y]
  have h₁ : |g y' - ⟪Ω.outerUnitNormal y', ∇ u z⟫| < ε / 3 := by
    have h := hδg (show infDist z Ωᶜ ∈ Ioo 0 δ₁ from ⟨hh0, hh.trans_lt ht₁⟩) y' hy'
    rwa [← hnear, Real.dist_eq] at h
  have h₂ : |g y' - g y| < ε / 3 := hgδ y' hy' y hy (hyy'.trans_lt ht₂)
  have h₃ : |⟪Ω.outerUnitNormal y - Ω.outerUnitNormal y', ∇ u z⟫| ≤ C * η :=
    abs_inner_outerUnitNormal_sub_gradient_le hu (fun x hx y hy ↦ (hL x hx y hy).2) hy hy' hct
      (by rw [← dist_eq_norm, dist_comm]; exact hyy'.trans_eq (by field_simp))
      (ball_subset_closedBall.trans hball) fun w hw ↦
        (huδ w (subset_closure (hball (ball_subset_closedBall hw))) z (subset_closure hz)
          ((mem_ball.1 hw).trans ht₃)).le
  rw [inner_sub_left, abs_le] at h₃
  rw [abs_lt] at h₁ h₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

variable [MeasurableSpace E] [BorelSpace E]

/-! ### The classical identity -/

/-- **Green's second identity on a bounded `C²` domain**, for `f` of class `C²` near the closure of
`Ω` and `g` of class `C²` near the part of the closure in the support of `f`:
`∫_Ω (f Δg - g Δf) = ∫_{∂Ω} (f ∂g/∂ν - g ∂f/∂ν) dσ`. -/
theorem setIntegral_mul_laplacian_sub_mul_laplacian [Nontrivial E] (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 f x)
    (hg : ∀ x ∈ closure Ω ∩ tsupport f, ContDiffAt ℝ 2 g x) :
    ∫ x in Ω, (f x * Δ g x - g x * Δ f x) =
      ∫ x, (f x * ⟪Ω.outerUnitNormal x, ∇ g x⟫ - g x * ⟪Ω.outerUnitNormal x, ∇ f x⟫)
        ∂boundaryMeasure Ω := by
  -- Off the support of `f` the field `f ∇g - g ∇f` vanishes near the point.
  have hoff (x) (hx : x ∉ tsupport f) : (fun y ↦ f y • ∇ g y - g y • ∇ f y) =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy, gradient_of_notMem_tsupport hy]
  have h := hΩ.setIntegral_trace_fderiv_eq_integral_inner_outerUnitNormal hb
    (φ := fun y ↦ f y • ∇ g y - g y • ∇ f y) fun x hx ↦ by
      by_cases hxf : x ∈ tsupport f
      · exact (hf x hx).smul_gradient_sub_smul_gradient (hg x ⟨hx, hxf⟩) le_rfl
      · exact contDiffAt_const.congr_of_eventuallyEq (hoff x hxf)
  calc _ = ∫ x in Ω, LinearMap.trace ℝ _ (fderiv ℝ (fun y ↦ f y • ∇ g y - g y • ∇ f y) x :
        WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) := by
        refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
        by_cases hxf : x ∈ tsupport f
        · exact (trace_fderiv_smul_gradient_sub_smul_gradient (hf x (subset_closure hx))
            (hg x ⟨subset_closure hx, hxf⟩)).symm
        · simp [(hoff x hxf).fderiv_eq, image_eq_zero_of_notMem_tsupport hxf,
            laplacian_of_notMem_tsupport hxf]
    _ = _ := by
        rw [h]
        congr 1 with x
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (∇ g x),
          real_inner_comm (∇ f x)]

/-! ### Green's second identity up to the boundary -/

section Localized

variable {v : WithLp 2 (ℝ × E)} {w : WithLp 2 (ℝ × E) → ℝ}

/-- The volume integrals in Green's identity for `w` and the translates `u(· - t v)` converge, if
near the support of `w` the translates are continuous and converge uniformly to `u`. -/
private theorem tendsto_setIntegral_comp_sub_smul_mul_laplacian (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (huc : ContinuousOn u (closure Ω))
    (hw : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 w x)
    (hut : TendstoUniformlyOn (fun (t : ℝ) y ↦ u (y - t • v)) u (𝓝[>] 0)
      (closure Ω ∩ tsupport w))
    (hcont : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ closure Ω ∩ tsupport w,
      ContinuousAt (fun y ↦ u (y - t • v)) y) :
    Tendsto (fun t : ℝ ↦ ∫ x in Ω, u (x - t • v) * Δ w x) (𝓝[>] 0)
      (𝓝 (∫ x in Ω, u x * Δ w x)) := by
  -- The integrands vanish off the compact set `K`, where they converge uniformly.
  set K := closure Ω ∩ tsupport w
  have hK : IsCompact K := hb.isCompact_closure.inter_right (isClosed_tsupport w)
  have hw₂ : ContinuousOn (Δ w) K := fun x hx ↦
    (hw x hx.1).continuousAt_laplacian.continuousWithinAt
  have hKΩ (φ : WithLp 2 (ℝ × E) → ℝ) : ∫ x in K, φ x * Δ w x ∂volume.restrict Ω =
      ∫ x in Ω, φ x * Δ w x := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx hxK
    rw [laplacian_of_notMem_tsupport fun h ↦ hxK ⟨subset_closure hx, h⟩, mul_zero]
  simp only [← hKΩ]
  refine TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn hK hK.measurableSet
    (hcont.mono fun t ht ↦ ContinuousOn.mul (fun x hx ↦ (ht x hx).continuousWithinAt) hw₂)
    (TendstoLocallyUniformlyOn.tendstoUniformlyOn ?_ hK)
  exact hut.tendstoLocallyUniformlyOn.fun_mul₀
    TendstoUniformlyOn.const_left.tendstoLocallyUniformlyOn (huc.mono inter_subset_left) hw₂

/-- The boundary integrals in Green's identity for `w` and the translates `u(· - t v)` converge, if
near the support of `w` the translates are `C²` and converge uniformly to `u`, and their normal
derivatives converge uniformly to `g`. -/
private theorem tendsto_integral_inner_gradient_comp_sub_smul_mul (hΩ : Ω.IsC2Domain)
    (hc : IsCompact (frontier Ω)) (huc : ContinuousOn u (frontier Ω))
    (hgc : ContinuousOn g (frontier Ω)) (hw : ∀ x ∈ frontier Ω, ContDiffAt ℝ 2 w x)
    (hut : TendstoUniformlyOn (fun (t : ℝ) y ↦ u (y - t • v)) u (𝓝[>] 0)
      (frontier Ω ∩ tsupport w))
    (hnt : TendstoUniformlyOn (fun (t : ℝ) x ↦ ⟪Ω.outerUnitNormal x, ∇ u (x - t • v)⟫) g (𝓝[>] 0)
      (frontier Ω ∩ tsupport w))
    (hC2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ frontier Ω ∩ tsupport w,
      ContDiffAt ℝ 2 (fun y ↦ u (y - t • v)) y) :
    Tendsto (fun t : ℝ ↦ ∫ x, (⟪Ω.outerUnitNormal x, ∇ u (x - t • v)⟫ * w x -
      u (x - t • v) * ⟪Ω.outerUnitNormal x, ∇ w x⟫) ∂boundaryMeasure Ω) (𝓝[>] 0)
      (𝓝 (∫ x, (g x * w x - u x * ⟪Ω.outerUnitNormal x, ∇ w x⟫) ∂boundaryMeasure Ω)) := by
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hc
  -- The integrands vanish off the compact set `K`, where they converge uniformly.
  set K := frontier Ω ∩ tsupport w
  have hK : IsCompact K := hc.inter_right (isClosed_tsupport w)
  have hν : ContinuousOn Ω.outerUnitNormal K :=
    hΩ.continuousOn_outerUnitNormal.mono inter_subset_left
  have hw₀ : ContinuousOn w K := fun x hx ↦ (hw x hx.1).continuousAt.continuousWithinAt
  have hw₁ : ContinuousOn (fun x ↦ ⟪Ω.outerUnitNormal x, ∇ w x⟫) K := hν.inner fun x hx ↦
    ((hw x hx.1).gradient_right (m := 1) le_rfl).continuousAt.continuousWithinAt
  have hKσ (φ₀ φ₁ : WithLp 2 (ℝ × E) → ℝ) :
      ∫ x in K, (φ₀ x * w x - φ₁ x * ⟪Ω.outerUnitNormal x, ∇ w x⟫) ∂boundaryMeasure Ω =
        ∫ x, (φ₀ x * w x - φ₁ x * ⟪Ω.outerUnitNormal x, ∇ w x⟫) ∂boundaryMeasure Ω := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (boundaryMeasure_compl_frontier Ω)]
      with x hx hxK
    have hxw : x ∉ tsupport w := fun h ↦ hxK ⟨not_not.1 hx, h⟩
    simp [image_eq_zero_of_notMem_tsupport hxw, gradient_of_notMem_tsupport hxw]
  simp only [← hKσ]
  refine TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn hK hK.measurableSet ?_
    ((TendstoLocallyUniformlyOn.fun_sub ?_ ?_).tendstoUniformlyOn hK)
  · filter_upwards [hC2] with t ht
    refine ((hν.inner fun x hx ↦ ?_).mul hw₀).sub
      (ContinuousOn.mul (fun x hx ↦ (ht x hx).continuousAt.continuousWithinAt) hw₁)
    have h := ((ht x hx).gradient_right (m := 1) le_rfl).continuousAt.continuousWithinAt (s := K)
    rwa [funext (gradient_comp_sub u (t • v))] at h
  · exact hnt.tendstoLocallyUniformlyOn.fun_mul₀
      TendstoUniformlyOn.const_left.tendstoLocallyUniformlyOn (hgc.mono inter_subset_left) hw₀
  · exact hut.tendstoLocallyUniformlyOn.fun_mul₀
      TendstoUniformlyOn.const_left.tendstoLocallyUniformlyOn (huc.mono inter_subset_left) hw₁

/-- **Green's second identity for a cut-off function.** The identity
`Set.IsC2Domain.integral_mul_sub_mul_inner_gradient` for `w` supported in a set `U` from which `-v`
leads into `Ω`: it is the limit `t → 0` of the classical identity for `w` and `u(· - t v)`. -/
private theorem integral_mul_sub_mul_inner_gradient_of_tsupport_subset [Nontrivial E]
    (hΩ : Ω.IsC2Domain) (hb : Bornology.IsBounded Ω) (hu : HarmonicOnNhd u Ω)
    (huc : ContinuousOn u (closure Ω))
    (hg : TendstoUniformlyOn (fun (h : ℝ) x ↦ ⟪Ω.outerUnitNormal x,
      ∇ u (x - h • Ω.outerUnitNormal x)⟫) g (𝓝[>] 0) (frontier Ω))
    (hgc : ContinuousOn g (frontier Ω)) {c : ℝ} (hc : 0 < c) {U : Set (WithLp 2 (ℝ × E))}
    (hU : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ closure Ω ∩ U, closedBall (y - t • v) (c * t) ⊆ Ω)
    (hw : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 w x) (hwU : tsupport w ⊆ U) :
    ∫ x, (g x * w x - u x * ⟪Ω.outerUnitNormal x, ∇ w x⟫) ∂boundaryMeasure Ω =
      -∫ x in Ω, u x * Δ w x := by
  have hfc : frontier Ω ⊆ closure Ω := frontier_subset_closure
  have hsub := inter_subset_inter_left (tsupport w) hfc
  -- The translates `u(· - t v)` are harmonic near the support of `w` and converge uniformly to `u`.
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ closure Ω ∩ tsupport w, y - t • v ∈ Ω := by
    filter_upwards [hU, self_mem_nhdsWithin] with t ht (ht0 : 0 < t) y hy
    exact ht y ⟨hy.1, hwU hy.2⟩ (mem_closedBall_self (by positivity))
  have hharm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ closure Ω ∩ tsupport w,
      HarmonicAt (fun y ↦ u (y - t • v)) y :=
    hmem.mono fun t ht y hy ↦ harmonicAt_comp_sub_right_iff.2 (hu _ (ht y hy))
  have hut : TendstoUniformlyOn (fun (t : ℝ) y ↦ u (y - t • v)) u (𝓝[>] 0)
      (closure Ω ∩ tsupport w) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, huδ⟩ := Metric.uniformContinuousOn_iff.1
      (hb.isCompact_closure.uniformContinuousOn_of_continuous huc) ε hε
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t • v‖ < δ := nhdsWithin_le_nhds
      (((by fun_prop : Continuous fun t : ℝ ↦ ‖t • v‖).tendsto' 0 0 (by simp)).eventually
        (gt_mem_nhds hδ))
    filter_upwards [hmem, hsmall] with t ht htδ y hy
    exact huδ y hy.1 _ (subset_closure (ht y hy)) (by simpa using htδ)
  have hvol := hΩ.tendsto_setIntegral_comp_sub_smul_mul_laplacian hb huc hw hut
    (hharm.mono fun t ht y hy ↦ (ht y hy).1.continuousAt)
  have hbdry := hΩ.tendsto_integral_inner_gradient_comp_sub_smul_mul hb.isCompact_frontier
    (huc.mono hfc) hgc (fun x hx ↦ hw x (hfc hx)) (hut.mono hsub)
    ((hΩ.tendstoUniformlyOn_inner_gradient_sub_smul hb hu huc hg hgc hc hU).mono
      (inter_subset_inter_right (frontier Ω) hwU))
    (hharm.mono fun t ht y hy ↦ (ht y (hsub hy)).1)
  -- The classical identity for `w` and the translates.
  refine tendsto_nhds_unique (hbdry.congr' ?_) hvol.neg
  filter_upwards [hharm] with t ht
  have h := hΩ.setIntegral_mul_laplacian_sub_mul_laplacian hb hw fun x hx ↦ (ht x hx).1
  simp only [gradient_comp_sub, mul_comm (w _)] at h
  rw [← h, ← integral_neg]
  refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
  by_cases hxw : x ∈ tsupport w
  · simp [(ht x ⟨subset_closure hx, hxw⟩).2.eq_of_nhds]
  · simp [image_eq_zero_of_notMem_tsupport hxw]

end Localized

/-- **Green's second identity up to the boundary** for a harmonic function. Let `Ω` be a bounded
`C²` domain and `u` harmonic in `Ω` and continuous on the closure of `Ω`, whose normal derivatives
`⟪ν x, ∇u(x - h ν x)⟫` converge, as `h → 0⁺`, to `g x` uniformly for `x ∈ ∂Ω`. Then for every `ψ`
of class `C²` near the closure of `Ω`,

`∫_{∂Ω} (g ψ - u ∂ψ/∂ν) dσ = -∫_Ω u Δψ`.

No derivative of `u` need extend continuously to the boundary. -/
theorem integral_mul_sub_mul_inner_gradient [Nontrivial E] (hΩ : Ω.IsC2Domain)
    (hb : Bornology.IsBounded Ω) (hu : HarmonicOnNhd u Ω) (huc : ContinuousOn u (closure Ω))
    (hg : TendstoUniformlyOn (fun (h : ℝ) x ↦ ⟪Ω.outerUnitNormal x,
      ∇ u (x - h • Ω.outerUnitNormal x)⟫) g (𝓝[>] 0) (frontier Ω))
    (hψ : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 ψ x) :
    ∫ x, (g x * ψ x - u x * ⟪Ω.outerUnitNormal x, ∇ ψ x⟫) ∂boundaryMeasure Ω =
      -∫ x in Ω, u x * Δ ψ x := by
  have hcf : IsCompact (frontier Ω) := hb.isCompact_frontier
  have hcc : IsCompact (closure Ω) := hb.isCompact_closure
  have hfc : frontier Ω ⊆ closure Ω := frontier_subset_closure
  have hgc : ContinuousOn g (frontier Ω) := hΩ.continuousOn_of_tendstoUniformlyOn_inner_gradient
    (fun x hx ↦ ((hu x hx).1.gradient_right (m := 1) le_rfl).continuousAt.continuousWithinAt) hg
  have := (hΩ.isLipschitzDomainWith one_pos).isFiniteMeasure_boundaryMeasure hcf
  -- Split `ψ` by a smooth partition of unity subordinate to the neighbourhoods of the local step.
  choose v c U hc hUo hxU hU using hΩ.exists_eventually_forall_closedBall_sub_smul_subset
  obtain ⟨s, w, hw', hsum⟩ :=
    hcc.exists_contDiffAt_tsupport_subset_finset_sum_eventuallyEq (n := 2) hUo
      (fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩) hψ
  have hw (i x) (hx : x ∈ closure Ω) : ContDiffAt ℝ 2 (w i) x := (hw' i).2.2 x hx
  have hlocal (i) := hΩ.integral_mul_sub_mul_inner_gradient_of_tsupport_subset hb hu
    huc hg hgc (hc i) (hU i) (hw i) (hw' i).2.1
  have hσ := boundaryMeasure_compl_frontier Ω
  calc _ = ∫ x, ∑ i ∈ s, (g x * w i x -
        u x * ⟪Ω.outerUnitNormal x, ∇ (w i) x⟫) ∂boundaryMeasure Ω := by
        refine integral_congr_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hσ] with x hx
        have hxc := hfc (not_not.1 hx)
        have hgrad : ⟪Ω.outerUnitNormal x, ∇ ψ x⟫ =
            ∑ i ∈ s, ⟪Ω.outerUnitNormal x, ∇ (w i) x⟫ := by
          simp only [inner_gradient_right, conj_trivial]
          rw [← (hsum x hxc).fderiv_eq, fderiv_fun_sum fun i _ ↦
            (hw i x hxc).differentiableAt two_ne_zero, sum_apply]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hgrad,
          (hsum x hxc).eq_of_nhds]
    _ = ∑ i ∈ s, -∫ x in Ω, u x * Δ (w i) x := by
        rw [integral_finsetSum _ fun i _ ↦ ?_]
        · exact Finset.sum_congr rfl fun i _ ↦ hlocal i
        refine integrable_of_continuousOn_of_measure_compl_eq_zero hcf hσ
          ((hgc.mul fun x hx ↦ (hw i x (hfc hx)).continuousAt.continuousWithinAt).sub
            ((huc.mono hfc).mul (hΩ.continuousOn_outerUnitNormal.inner fun x hx ↦
              ((hw i x (hfc hx)).gradient_right (m := 1)
                le_rfl).continuousAt.continuousWithinAt)))
    _ = _ := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ ↦ ?_]
        · congr 1
          refine setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ ?_
          have hxc := subset_closure hx
          rw [← Finset.mul_sum, ← laplacian_fun_sum fun i _ ↦ hw i x hxc,
            (laplacian_congr_nhds (hsum x hxc)).eq_of_nhds]
        exact ((huc.mul fun x hx ↦ (hw i x hx).continuousAt_laplacian.continuousWithinAt)
          |>.integrableOn_compact hcc).mono_set subset_closure

end Set.IsC2Domain

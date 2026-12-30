/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.FlatChart
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Calculus.FDeriv.Puncture
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Holomorphic
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.Complex.TotallyReal.TamingPrimitive
import TauCeti.Geometry.Manifold.SmoothEmbedding.Parametrization
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.CurvedDecay
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Boundary.EpsilonRegularity
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.BoundaryPuncture
import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity.CurvedBoundary

/-!
# Removal of boundary punctures at a curved totally real boundary

Let `J` be a `C^(ℓ+1)` field of endomorphisms with `J² = -1` on an open subset `Ω` of a
finite-dimensional real normed space `W`, with `2 ≤ ℓ`, let `K ⊆ Ω` be compact, and let `f : N → W`
be a smooth embedding with closed image `L`, for instance of a compact manifold, whose tangent
spaces at the points of `L ∩ K` are maximal totally real for `J`. Let `u` be a `C³` solution of
`∂ₜu = J(u) ∂ₛu` on a punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, `x₀` real, with
values in `K`, the real axis mapped into `L`, and finite energy. Then `u` has a limit `q ∈ L` at the
puncture, and filling in `q` gives a `C^ℓ` solution near `x₀`, up to the real axis
(`TauCeti.exists_contDiffOn_update_inter_of_finite_energy_of_isMaximalTotallyReal`). In the
coordinate `w = -z⁻¹` the same holds at the end of a finite-energy half-plane
(`TauCeti.exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy_of_isMaximalTotallyReal`).
This is what turns the finite-energy half-planes obtained by rescaling at a boundary point into
holomorphic discs with boundary on `L`.

Neither a symplectic form nor a compatibility of `J` with a metric is assumed.

**Proof.** The curve is not assumed to stay near one point of `L`, so no single chart straightens
the boundary condition, and the point is to show that `u` converges.

* By ε-regularity up to the boundary
  (`TauCeti.exists_pos_exists_pos_forall_sq_mul_norm_fderivWithin_one_sq_le_mul_setIntegral`), a
  point `z` at distance `d` from the puncture has `d² ‖∂ₛu(z)‖² ≤ C E(2d)`, where `E(r)` is the
  energy of the half-disc of radius `r`. So `d ‖du(z)‖ → 0`, the images of the half-circles about
  the puncture shrink, and `u(z)` approaches `L ∩ K`.
* Near `L ∩ K` a one-form vanishing along `L` has exterior derivative taming `J`
  (`TauCeti.exists_tamingPrimitive`), and Stokes' formula gives `E(r) ≤ A r^(2α)` for some `α > 0`
  (`TauCeti.integral_norm_fderivWithin_one_sq_inter_ball_le_rpow_of_infDist`).
* Together these give `‖du(z)‖ ≤ B |z - x₀| ^ (α - 1)`
  (`TauCeti.exists_pos_norm_fderivWithin_le_rpow_of_flatChart`), which is integrable along the real
  axis. So `u` has a limit along the axis, and hence at the puncture
  (`TauCeti.exists_tendsto_of_finite_energy_of_flatChart`).
* At a curve which converges, one chart suffices
  (`TauCeti.exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy`).

The first three steps use only that `L` is closed and has a flat chart at each point of `L ∩ K`
(`TauCeti.IsTotallyRealFlatChart`).

## Main results

* `TauCeti.exists_pos_norm_fderivWithin_le_rpow_of_flatChart`: pointwise decay of the derivative.
* `TauCeti.exists_tendsto_of_finite_energy_of_flatChart`: convergence at the puncture.
* `TauCeti.exists_contDiffOn_update_inter_of_finite_energy_of_isMaximalTotallyReal`: removal of a
  finite-energy boundary puncture.
* `TauCeti.exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy_of_isMaximalTotallyReal`:
  removal of the singularity at the end of a finite-energy half-plane.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.5 (removal of singularities, including boundary
  punctures with totally real boundary conditions).
-/

public section

open Complex Filter Manifold MeasureTheory Metric Module Set Topology
open scoped ContDiff

namespace TauCeti

section FlatCharts

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {J : W → W →L[ℝ] W} {L K Ω : Set W} {u : ℂ → W} {x₀ : ℂ} {R : ℝ}

/-- Near a boundary puncture, small energy on the half-disc of radius `2d` bounds `d² ‖∂ₛu(z)‖²` by
a multiple of that energy, `d` being the distance of `z` to the puncture: the disc of radius `d`
about `z` misses the puncture. -/
private theorem exists_pos_sq_norm_fderivWithin_one_le_energy_of_flatChart (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 2 J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
    (hchart : ∀ p ∈ L ∩ K, ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart 2 J L e)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ δ > 0, ∃ C > 0, ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ (R / 2) \ {x₀}),
      (∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ (2 * ‖z - x₀‖),
        ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2) < δ →
      ‖z - x₀‖ ^ 2 * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2 ≤
        C * ∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ (2 * ‖z - x₀‖),
          ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 := by
  obtain ⟨δ, hδ, C, hC, h⟩ :=
    exists_pos_exists_pos_forall_sq_mul_norm_fderivWithin_one_sq_le_mul_setIntegral hΩ hJ hK hKΩ
      hsq hL hchart
  refine ⟨δ, hδ, C, hC, fun z hz hE ↦ ?_⟩
  have hzR : ‖z - x₀‖ < R / 2 := by simpa only [mem_ball, dist_eq_norm] using hz.2.1
  have hsub₂ : ball z ‖z - x₀‖ ⊆ ball x₀ (2 * ‖z - x₀‖) :=
    ball_subset_ball' (by rw [dist_eq_norm]; linarith)
  have houter : ball x₀ (2 * ‖z - x₀‖) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hsub : ball z ‖z - x₀‖ ⊆ ball x₀ R \ {x₀} := fun y hy ↦
    ⟨houter (hsub₂ hy), fun hyx ↦ by
      rw [mem_singleton_iff.1 hyx, mem_ball, dist_comm, dist_eq_norm] at hy
      exact lt_irrefl _ hy⟩
  have hint := henergy.mono_set (inter_subset_inter_right {z : ℂ | 0 ≤ z.im} houter)
  have hle : ∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball z ‖z - x₀‖,
      ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 ≤
        ∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ (2 * ‖z - x₀‖),
          ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun y hy ↦ ⟨hy.1, hsub₂ hy.2⟩)
  exact (h hz.1 (norm_nonneg _) (hu.mono (inter_subset_inter_right _ hsub))
    (fun y hy ↦ hCR y ⟨hy.1, hsub hy.2⟩) (fun y hy ↦ huL y (hsub hy))
    (huK.mono_left (inter_subset_inter_right _ hsub))
    (hint.mono_set (inter_subset_inter_right _ hsub₂)) (hle.trans_lt hE)).trans
      (mul_le_mul_of_nonneg_left hle hC.le)

omit [FiniteDimensional ℝ W] in
/-- If `|z - x₀| ‖du(z)‖ → 0` at a boundary puncture `x₀`, the images of the half-circles about `x₀`
shrink, so a curve in a compact set `K` with boundary on `L` enters every thickening of `L ∩ K` near
the puncture. -/
private theorem exists_pos_mapsTo_thickening_of_tendsto (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hK : IsCompact K) (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (hd : Tendsto (fun z ↦ ‖z - x₀‖ * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖)
      (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, r ≤ R ∧ MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ r \ {x₀})) (thickening δ (L ∩ K)) := by
  have hdiam := tendsto_diam_image_inter_sphere_nhdsGT_zero_of_tendsto hx₀
    (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x₀ hR)] with z hz hzR
      exact (differentiableWithinAt_inter
        ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hzR, hz.2⟩)).1
          ((hu.differentiableOn (by norm_num)) z ⟨hz.1, hzR, hz.2⟩))
    hd
  obtain ⟨r, hr, hdiam⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hdiam.eventually (gt_mem_nhds hδ))
  refine ⟨min r R, lt_min hr hR, min_le_right _ _, fun z hz ↦ ?_⟩
  set ρ := ‖z - x₀‖
  have hρ : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 hz.2.2)
  have hρr : ρ < min r R := by simpa only [mem_ball, dist_eq_norm] using hz.2.1
  -- Compare `u z` with the value at the point `x₀ + ρ` of the axis on the same half-circle.
  have hS : {z : ℂ | 0 ≤ z.im} ∩ sphere x₀ ρ ⊆ {z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}) :=
    fun y hy ↦ ⟨hy.1, by
      rw [mem_ball, mem_sphere.1 hy.2]
      exact hρr.trans_le (min_le_right _ _), ne_of_mem_sphere hy.2 hρ.ne'⟩
  have hx : x₀ + (ρ : ℂ) ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere x₀ ρ :=
    ⟨by simp [hx₀], by simp [abs_of_pos hρ]⟩
  have hzS : z ∈ {z : ℂ | 0 ≤ z.im} ∩ sphere x₀ ρ := ⟨hz.1, by simp [ρ]⟩
  refine mem_thickening_iff.2 ⟨u (x₀ + ρ), ⟨huL _ (hS hx).2 (by simp [hx₀]), huK (hS hx)⟩, ?_⟩
  exact (dist_le_diam_of_mem (hK.isBounded.subset (huK.mono_left hS).image_subset)
    (mem_image_of_mem u hzS) (mem_image_of_mem u hx)).trans_lt
      (hdiam ⟨hρ, hρr.trans_le (min_le_left _ _)⟩)

/-- **Pointwise decay at a boundary puncture on a totally real submanifold.** Let `J` be a `C²`
field of endomorphisms with `J² = -1` on an open subset `Ω` of a finite-dimensional real normed
space, `K ⊆ Ω` compact, and `L` a closed set with a flat chart at each point of `L ∩ K`. Let `u` be
a `C³` solution of `∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`,
`x₀` real, with derivatives within the closed upper half-plane, mapping the real axis into `L` and
the punctured half-disc into `K`, of finite energy `∫ ‖∂ₛu‖²`. Then `‖du(z)‖ ≤ B |z - x₀| ^ (α - 1)`
near the puncture, for some `α > 0`. -/
theorem exists_pos_norm_fderivWithin_le_rpow_of_flatChart (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 2 J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
    (hchart : ∀ p ∈ L ∩ K, ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart 2 J L e) (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ ε > 0, ε ≤ R ∧ ∃ B α : ℝ, 0 < α ∧ ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ ε \ {x₀}),
      ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖ ≤ B * ‖z - x₀‖ ^ (α - 1) := by
  obtain ⟨δ, hδ, C, hC, hmean⟩ := exists_pos_sq_norm_fderivWithin_one_le_energy_of_flatChart hΩ hJ
    hK hKΩ hsq hL hchart hu hCR huL huK henergy
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKΩ)
  set M := max M₀ 0
  have hM (z : ℂ) (hz : z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) : ‖J (u z)‖ ≤ M :=
    (hM₀ _ (huK hz)).trans (le_max_left _ _)
  have : 0 ≤ M := le_max_right _ _
  -- The half-circles about the puncture shrink, so near the puncture `u` lies in the thickening of
  -- `L ∩ K` on which a primitive `β` vanishing along `L` tames `J`.
  have hd := tendsto_norm_sub_mul_norm_fderivWithin_nhdsWithin_of_apply_I_eq hR hCR hM
    (tendsto_norm_sub_mul_norm_fderivWithin_one_nhdsWithin_of_sq_le hδ hR henergy hmean)
  obtain ⟨β, hβ, ⟨a, ha, hβL⟩, η, hη, -, c, hc, htame⟩ := exists_tamingPrimitive (ℓ := 2)
    (by norm_num) (hK.inter_left hL) inter_subset_left hΩ (inter_subset_right.trans hKΩ)
    hJ.continuousOn hchart
  obtain ⟨r, hr, hrR, hmaps⟩ := exists_pos_mapsTo_thickening_of_tendsto hx₀ hR hK hu huL huK hd hη
  have hsub : ball x₀ r \ {x₀} ⊆ ball x₀ R \ {x₀} := sdiff_subset_sdiff_left (ball_subset_ball hrR)
  have hsub' := inter_subset_inter_right {z : ℂ | 0 ≤ z.im} hsub
  -- Stokes' formula with `β` gives power decay of the energy.
  set E : ℝ → ℝ := fun s ↦
    ∫ y in {z : ℂ | 0 ≤ z.im} ∩ ball x₀ s, ‖fderivWithin ℝ u {z | 0 ≤ z.im} y 1‖ ^ 2
  set α := c / (Real.pi * (a + 1) * (1 + M) ^ 2) / 2
  have hα : 0 < α := by positivity
  have hpower (s : ℝ) (hs : s ∈ Ioo 0 (r / 2)) :
      E s ≤ E (r / 2) / (r / 2) ^ (2 * α) * s ^ (2 * α) := by
    have h := integral_norm_fderivWithin_one_sq_inter_ball_le_rpow_of_infDist
      isOpen_thickening hβ.contDiffOn (by positivity : 0 ≤ a + 1)
      (fun q _ ↦ (hβL q).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) infDist_nonneg))
      hx₀ ((hu.mono hsub').of_le (by norm_num)) hmaps (fun z hz ↦ hCR z (hsub' hz))
      (fun z hz v ↦ htame _ (thickening_subset_cthickening _ _ (hmaps hz)) v)
      (fun z hz ↦ hM z (hsub' hz)) (fun z hz ↦ huL z (hsub hz))
      (henergy.mono_set (inter_subset_inter_right _ (ball_subset_ball hrR)))
      hs.1 hs.2.le (by linarith : r / 2 < r)
    rw [show c / (Real.pi * (a + 1) * (1 + M) ^ 2) = 2 * α by ring,
      Real.div_rpow hs.1.le (by positivity)] at h
    exact h.trans_eq (by ring)
  obtain ⟨ε, hε, hεr, B, hB⟩ :=
    Real.exists_pos_le_sqrt_mul_rpow_sub_one_of_le_mul_rpow hr hC.le hα hδ hpower
  refine ⟨ε, hε, by linarith, (1 + M) * √B, α, hα, fun z hz ↦ ?_⟩
  have hzε : ‖z - x₀‖ < ε := by simpa only [mem_ball, dist_eq_norm] using hz.2.1
  obtain ⟨hE, hz1⟩ := hB _ ⟨norm_pos_iff.2 (sub_ne_zero.2 hz.2.2), hzε⟩
  have hzR : z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}) :=
    ⟨hz.1, ball_subset_ball (by linarith) hz.2.1, hz.2.2⟩
  rw [mul_assoc]
  exact (fderivWithin ℝ u {z | 0 ≤ z.im} z).norm_le_of_apply_I_eq (hCR z hzR) (hM z hzR)
    (hz1 _ (hmean z ⟨hz.1, ball_subset_ball (by linarith) hz.2.1, hz.2.2⟩ hE))

/-- **Convergence at a finite-energy boundary puncture.** Under the hypotheses of
`TauCeti.exists_pos_norm_fderivWithin_le_rpow_of_flatChart`, the solution `u` tends to a point of
`L ∩ K` at the puncture, within the closed upper half-plane. -/
theorem exists_tendsto_of_finite_energy_of_flatChart (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 2 J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
    (hchart : ∀ p ∈ L ∩ K, ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart 2 J L e) (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ q ∈ L ∩ K, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) := by
  obtain ⟨ε, hε, hεR, B, α, hα, hB⟩ := exists_pos_norm_fderivWithin_le_rpow_of_flatChart hΩ hJ hK
    hKΩ hsq hL hchart hx₀ hR hu hCR huL huK henergy
  have hdiff (z : ℂ) (hz : z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ ε \ {x₀})) :
      DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} z := by
    have hzR : z ∈ ball x₀ R \ {x₀} := ⟨ball_subset_ball hεR hz.2.1, hz.2.2⟩
    exact (differentiableWithinAt_inter
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hzR)).1
        ((hu.differentiableOn (by norm_num)) z ⟨hz.1, hzR⟩)
  -- The derivative decays like `|z - x₀| ^ (α - 1)`, so `|z - x₀| ‖du(z)‖ → 0`.
  have hd : Tendsto (fun z ↦ ‖z - x₀‖ * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖)
      (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 0) := by
    have hlim : Tendsto (fun z ↦ B * ‖z - x₀‖ ^ α) (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 0) := by
      have h := ((continuous_sub_right x₀).norm.rpow_const fun _ ↦ .inr hα.le).const_mul B
      exact (h.tendsto' x₀ 0 (by simp [Real.zero_rpow hα.ne'])).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun z ↦ by positivity) ?_ hlim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x₀ hε)] with z hz hzε
    have hpos : 0 < ‖z - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz.2)
    calc ‖z - x₀‖ * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖
        ≤ ‖z - x₀‖ * (B * ‖z - x₀‖ ^ (α - 1)) := by gcongr; exact hB z ⟨hz.1, hzε, hz.2⟩
      _ = B * ‖z - x₀‖ ^ α := by
        rw [Real.rpow_sub_one hpos.ne']
        field_simp
  have hrad := integrableOn_deriv_radial_of_norm_fderivWithin_le_rpow (v := 1) hα (by simp)
    (fun t _ ↦ by simp [hx₀]) hdiff hB
  obtain ⟨q, hq, -⟩ := exists_continuousOn_update_inter_of_integrableOn_radial_deriv_of_tendsto
    hx₀ hε hdiff (by simpa using hrad) hd
  refine ⟨q, ?_, hq⟩
  -- The limit is attained along the real axis, where `u` takes values in the closed set `L ∩ K`.
  have haxis : Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝[>] 0) (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_ofReal).tendsto' 0 x₀ (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨by simp [hx₀], by simpa using ht.out.ne'⟩
  refine (hL.inter hK.isClosed).mem_of_tendsto (hq.comp haxis) ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht' : x₀ + (t : ℂ) ∈ ball x₀ R \ {x₀} :=
    ⟨by simpa [abs_of_pos ht.1] using ht.2, by simpa using ht.1.ne'⟩
  exact ⟨huL _ ht' (by simp [hx₀]), huK ⟨by simp [hx₀], ht'⟩⟩

end FlatCharts

section Embedding

variable {E H N W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I' : ModelWithCorners ℝ E H} [I'.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I' ∞ N] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {f : N → W} {J : W → W →L[ℝ] W} {K Ω : Set W} {u : ℂ → W} {ℓ : ℕ∞}

/-- **Removal of boundary punctures at a curved totally real boundary.** Let `f` be a smooth
embedding with closed image, as of a compact manifold, of a manifold without boundary into a
finite-dimensional real normed space `W`. Let `J` be a `C^(ℓ+1)` field of endomorphisms, `2 ≤ ℓ`,
with `J² = -1` on an open set `Ω` containing a compact set `K`, such that the tangent spaces of the
submanifold at its points in `K` are maximal totally real for `J`. Let `u` be a `C³` solution of
`∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, `x₀` real, with
derivatives within the closed upper half-plane, mapping the real axis into the submanifold and the
punctured half-disc into `K`, of finite energy `∫ ‖∂ₛu‖²`.

Then `u` has a limit `q` at the puncture, a point of the submanifold in `K`, and on some smaller
half-disc `{0 ≤ im z} ∩ B_r(x₀)` the filling `Function.update u x₀ q` is `C^ℓ`, up to the real axis
and at the puncture, and solves the Cauchy–Riemann equation at each of its points. -/
theorem exists_contDiffOn_update_inter_of_finite_energy_of_isMaximalTotallyReal (hℓ : 2 ≤ ℓ)
    (hf : IsSmoothEmbedding I' 𝓘(ℝ, W) ∞ f) (hfc : IsClosed (range f)) (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ (ℓ + 1) J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w)
    (htr : ∀ x, f x ∈ K →
      IsMaximalTotallyReal (J (f x)).toLinearMap (mfderiv I' 𝓘(ℝ, W) f x).range)
    {x₀ : ℂ} {R : ℝ} (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range f)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ q ∈ range f ∩ K, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) ∧ ∃ r > 0, r ≤ R ∧
      ContDiffOn ℝ ℓ (Function.update u x₀ q) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ r) ∧
      ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r,
        fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z I =
          J (Function.update u x₀ q z)
            (fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z 1) := by
  have h3 : ((2 : ℕ∞) : WithTop ℕ∞) + 1 ≤ ℓ + 1 := by gcongr
  obtain ⟨q, hq, hlim⟩ := exists_tendsto_of_finite_energy_of_flatChart hΩ
    (hJ.of_le ((WithTop.coe_le_coe.2 hℓ).trans le_self_add)) hK hKΩ hsq hfc
    (fun p ⟨⟨x, hx⟩, hpK⟩ ↦ by
      subst hx
      obtain ⟨e, hxe, -, he⟩ := exists_isTotallyRealFlatChart_range (ℓ := 2) hf hΩ (hKΩ hpK)
        (hJ.of_le h3) hsq (htr x hpK)
      exact ⟨e, hxe, he⟩) hx₀ hR hu hCR huL huK henergy
  refine ⟨q, hq, hlim, ?_⟩
  obtain ⟨⟨x, rfl⟩, hxK⟩ := hq
  -- Near `f x` the image of `f` is parametrized by a map `γ` of a Euclidean space, and `u` maps a
  -- small punctured half-disc into that part of the target.
  obtain ⟨γ, x₁, hγx, hγ, hemb, hinj, hrange, O, hO, hxO, hγO⟩ :=
    hf.exists_contDiff_euclideanSpace x
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhdsWithin_iff.1
    (hlim (inter_mem (hO.mem_nhds hxO) (hΩ.mem_nhds (hKΩ hxK))))
  have hsub : ball x₀ (min ε R) ⊆ ball x₀ R := ball_subset_ball (min_le_right _ _)
  have hsub' : ball x₀ (min ε R) \ {x₀} ⊆ ball x₀ R \ {x₀} := sdiff_subset_sdiff_left hsub
  have huγ (z : ℂ) (hz : z ∈ ball x₀ (min ε R) \ {x₀}) (hz0 : z.im = 0) :
      u z ∈ γ '' (γ ⁻¹' Ω) := by
    have hzO := hεO ⟨ball_subset_ball (min_le_left _ _) hz.1, hz0.ge, hz.2⟩
    obtain ⟨⟨t, ht⟩, -⟩ : u z ∈ range γ ∩ O := hγO ▸ ⟨huL z (hsub' hz) hz0, hzO.1⟩
    exact ⟨t, mem_preimage.2 (by rw [ht]; exact hzO.2), ht⟩
  rw [← hγx] at hlim ⊢
  obtain ⟨r, hr, hrR, h⟩ := exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy
    (U := γ ⁻¹' Ω) hℓ (hΩ.preimage hγ.continuous) hΩ (hγx ▸ hKΩ hxK : γ x₁ ∈ Ω)
    (hγ.of_le (WithTop.coe_le_coe.2 (le_top : ℓ + 2 ≤ ⊤))).contDiffOn hJ (mapsTo_preimage _ _) hsq
    hinj (by rw [hrange, hγx]; exact htr x hxK) (hemb.isInducing.comp .subtypeVal)
    (lt_min hε hR) hx₀ (hu.mono (inter_subset_inter_right _ hsub'))
    (fun z hz ↦ hCR z ⟨hz.1, hsub' hz.2⟩) huγ
    (henergy.mono_set (inter_subset_inter_right _ hsub)) hlim
  exact ⟨r, hr, hrR.trans (min_le_right _ _), h⟩

/-- **Removal of the singularity at the end of a half-plane with curved totally real boundary.** Let
`f`, `J` and `K` be as in
`TauCeti.exists_contDiffOn_update_inter_of_finite_energy_of_isMaximalTotallyReal`, and let `u` be a
`C³` solution of `∂ₜu = J(u) ∂ₛu` on the part `{0 ≤ im z} ∩ {‖z‖ > R}` of the closed upper
half-plane outside a disc, mapping the real axis into the submanifold and the whole set into `K`, of
finite energy. Then `u` has a limit `q` at infinity within the closed upper half-plane, a point of
the submanifold in `K`, and the map `w ↦ u (-w⁻¹)`, filled with `q` at `0`, is a `C^ℓ` solution of
the Cauchy–Riemann equation on some half-disc `{0 ≤ im w} ∩ B_r(0)`. -/
theorem exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy_of_isMaximalTotallyReal
    (hℓ : 2 ≤ ℓ) (hf : IsSmoothEmbedding I' 𝓘(ℝ, W) ∞ f) (hfc : IsClosed (range f))
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ (ℓ + 1) J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w)
    (htr : ∀ x, f x ∈ K →
      IsMaximalTotallyReal (J (f x)).toLinearMap (mfderiv I' 𝓘(ℝ, W) f x).range)
    {R : ℝ} (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ,
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, z.im = 0 → u z ∈ range f)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ)) :
    ∃ q ∈ range f ∩ K, Tendsto u (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 q) ∧ ∃ r > 0,
      ContDiffOn ℝ ℓ (Function.update (fun w ↦ u (-w⁻¹)) 0 q)
        ({z : ℂ | 0 ≤ z.im} ∩ ball 0 r) ∧
      ∀ w ∈ {z : ℂ | 0 ≤ z.im} ∩ ball 0 r,
        fderivWithin ℝ (Function.update (fun w ↦ u (-w⁻¹)) 0 q) {z | 0 ≤ z.im} w I =
          J (Function.update (fun w ↦ u (-w⁻¹)) 0 q w)
            (fderivWithin ℝ (Function.update (fun w ↦ u (-w⁻¹)) 0 q) {z | 0 ≤ z.im} w 1) := by
  -- Enlarging `R`, assume that it is positive.
  wlog hR : 0 < R generalizing R
  · have hS := inter_subset_inter_right {z : ℂ | 0 ≤ z.im} (compl_subset_compl.2
      (closedBall_subset_closedBall (x := (0 : ℂ)) (by linarith : R ≤ 1)))
    exact this (hu.mono hS) (fun z hz ↦ hCR z (hS hz))
      (fun z hz hz0 ↦ huL z (hS ⟨hz0.ge, hz⟩).2 hz0) (huK.mono_left hS)
      (henergy.mono_set hS) one_pos
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKΩ)
  have hDS := mapsTo_neg_inv_inter_ball_diff_singleton R
  -- The inverted map is a finite-energy boundary puncture at `0`.
  obtain ⟨q, hq, hlim, r, hr, -, h⟩ :=
    exists_contDiffOn_update_inter_of_finite_energy_of_isMaximalTotallyReal hℓ hf hfc hΩ hJ hK hKΩ
      hsq htr zero_im (inv_pos.2 hR) hu.comp_neg_inv_inter_ball_diff_singleton
      (fun w hw ↦ fderivWithin_comp_neg_inv_apply_I_eq hw.2.2
        ((hu.differentiableOn (by norm_num)).differentiableWithinAt_setOf_im_nonneg_neg_inv hw)
        (fun _ hz ↦ im_neg_inv_nonneg.2 hz) (uniqueDiffOn_setOfPred_le_im 0 w hw.1)
        (hCR _ (hDS hw)) (hsq _ (hKΩ (huK (hDS hw)))))
      (fun w hw hw0 ↦ huL _ (hDS ⟨hw0.ge, hw⟩).2 (by simp [Complex.inv_im, hw0])) (huK.comp hDS)
      (integrableOn_norm_fderivWithin_comp_neg_inv_apply_one_sq (hu.of_le (by norm_num)) hCR
        (fun z hz ↦ hM _ (huK hz)) henergy)
  refine ⟨q, hq, ?_, r, hr, h⟩
  rw [← Metric.cobounded_eq_cocompact]
  exact (hlim.comp tendsto_neg_inv_cobounded).congr fun z ↦ by simp

end Embedding

end TauCeti

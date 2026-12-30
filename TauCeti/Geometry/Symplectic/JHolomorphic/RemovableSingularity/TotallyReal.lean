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
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.FDeriv.CircleMap
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Calculus.FDeriv.Puncture
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.UpperHalfPlane.Holomorphic
import TauCeti.Geometry.Manifold.Complex.TotallyReal.TamingPrimitive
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
  (`TauCeti.IsTotallyRealFlatChart.exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy`).

The proof uses only that `L` is closed and has a flat chart at each point of `L ∩ K`
(`TauCeti.IsTotallyRealFlatChart`), and both results are stated in this generality, in
`TauCeti.exists_contDiffOn_update_inter_of_finite_energy_of_flatChart` and
`TauCeti.exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy_of_flatChart`.

## Main results

* `TauCeti.exists_pos_norm_fderivWithin_le_rpow_of_flatChart`: pointwise decay of the derivative.
* `TauCeti.exists_tendsto_of_finite_energy_of_flatChart`: convergence at the puncture.
* `TauCeti.exists_contDiffOn_update_inter_of_finite_energy_of_flatChart`: removal of a finite-energy
  boundary puncture for a closed set with flat charts.
* `TauCeti.exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy_of_flatChart`: removal of
  the singularity at the end of a finite-energy half-plane for a closed set with flat charts.
* `TauCeti.exists_contDiffOn_update_inter_of_finite_energy_of_isMaximalTotallyReal`: removal of a
  finite-energy boundary puncture for the closed image of a smooth embedding.
* `TauCeti.exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy_of_isMaximalTotallyReal`:
  removal of the singularity at the end of a finite-energy half-plane for the closed image of a
  smooth embedding.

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
    (hsq : ∀ y ∈ K, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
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

/-- At a finite-energy boundary puncture the derivative blows up strictly slower than inverse
distance: `|z - x₀| ‖du(z)‖ → 0`. -/
private theorem tendsto_norm_sub_mul_norm_fderivWithin_nhdsWithin_of_flatChart (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 2 J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ K, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
    (hchart : ∀ p ∈ L ∩ K, ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart 2 J L e) (hR : 0 < R)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    Tendsto (fun z ↦ ‖z - x₀‖ * ‖fderivWithin ℝ u {z | 0 ≤ z.im} z‖)
      (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 0) := by
  obtain ⟨δ, hδ, C, -, hmean⟩ := exists_pos_sq_norm_fderivWithin_one_le_energy_of_flatChart hΩ hJ
    hK hKΩ hsq hL hchart hu hCR huL huK henergy
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKΩ)
  exact tendsto_norm_sub_mul_norm_fderivWithin_nhdsWithin_of_apply_I_eq hR hCR
    (fun z hz ↦ hM _ (huK hz))
    (tendsto_norm_sub_mul_norm_fderivWithin_one_nhdsWithin_of_sq_le hδ hR henergy hmean)

/-- **Pointwise decay at a boundary puncture on a totally real submanifold.** Let `J` be a `C²`
field of endomorphisms on an open subset `Ω` of a finite-dimensional real normed space, `K ⊆ Ω`
compact with `J² = -1` on `K`, and `L` a closed set with a flat chart at each point of `L ∩ K`. Let
`u` be a `C³` solution of `∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc
`{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, `x₀` real, with derivatives within the closed upper half-plane,
mapping the real axis into `L` and the punctured half-disc into `K`, of finite energy `∫ ‖∂ₛu‖²`.
Then `‖du(z)‖ ≤ B |z - x₀| ^ (α - 1)` near the puncture, for some `α > 0`. -/
theorem exists_pos_norm_fderivWithin_le_rpow_of_flatChart (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 2 J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ K, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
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
  have hd := tendsto_norm_sub_mul_norm_fderivWithin_nhdsWithin_of_flatChart hΩ hJ hK hKΩ hsq hL
    hchart hR hu hCR huL huK henergy
  obtain ⟨β, hβ, ⟨a, ha, hβL⟩, η, hη, -, c, hc, htame⟩ := exists_tamingPrimitive (ℓ := 2)
    (by norm_num) (hK.inter_left hL) inter_subset_left hΩ (inter_subset_right.trans hKΩ)
    hJ.continuousOn hchart
  obtain ⟨r, hr, hrR, hmaps⟩ := exists_pos_mapsTo_thickening_inter_of_tendsto hx₀ hR
    (fun _ ↦ hu.differentiableWithinAt_of_inter (by norm_num)
      (isOpen_ball.sdiff isClosed_singleton)) huL huK hd hη
  have hsub : ball x₀ r \ {x₀} ⊆ ball x₀ R \ {x₀} := sdiff_subset_sdiff_left (ball_subset_ball hrR)
  have hsub' := inter_subset_inter_right {z : ℂ | 0 ≤ z.im} hsub
  -- Stokes' formula with `β` gives power decay of the energy, hence of the derivative.
  set α := c / (Real.pi * (a + 1) * (1 + M) ^ 2) / 2
  have hα : c / (Real.pi * (a + 1) * (1 + M) ^ 2) = 2 * α := by ring
  obtain ⟨ε, hε, hεr, B, -, hB⟩ := exists_pos_norm_fderivWithin_le_rpow_of_sq_le hδ hC.le
    (half_pos hr) (by positivity : 0 < α) ‹0 ≤ M› hr (fun z hz ↦ hCR z (hsub' hz))
    (fun z hz ↦ hM z (hsub' hz))
    (fun z hz ↦ hmean z ⟨hz.1, ball_subset_ball (by linarith) hz.2.1, hz.2.2⟩)
    fun s hs ↦ hα ▸ integral_norm_fderivWithin_one_sq_inter_ball_le_rpow_of_infDist
      isOpen_thickening hβ.contDiffOn (by positivity : 0 ≤ a + 1)
      (fun q _ ↦ (hβL q).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) infDist_nonneg))
      hx₀ ((hu.mono hsub').of_le (by norm_num)) hmaps (fun z hz ↦ hCR z (hsub' hz))
      (fun z hz v ↦ htame _ (thickening_subset_cthickening _ _ (hmaps hz)) v)
      (fun z hz ↦ hM z (hsub' hz)) (fun z hz ↦ huL z (hsub hz))
      (henergy.mono_set (inter_subset_inter_right _ (ball_subset_ball hrR)))
      hs.1 hs.2.le (half_lt_self hr)
  exact ⟨ε, hε, hεr.le.trans hrR, B, α, by positivity, hB⟩

/-- **Convergence at a finite-energy boundary puncture.** Under the hypotheses of
`TauCeti.exists_pos_norm_fderivWithin_le_rpow_of_flatChart`, the solution `u` tends to a point of
`L ∩ K` at the puncture, within the closed upper half-plane. -/
theorem exists_tendsto_of_finite_energy_of_flatChart (hΩ : IsOpen Ω)
    (hJ : ContDiffOn ℝ 2 J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ K, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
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
      DifferentiableWithinAt ℝ u {z | 0 ≤ z.im} z :=
    hu.differentiableWithinAt_of_inter (by norm_num) (isOpen_ball.sdiff isClosed_singleton)
      ⟨hz.1, ball_subset_ball hεR hz.2.1, hz.2.2⟩
  have hrad := integrableOn_deriv_radial_of_norm_fderivWithin_le_rpow (v := 1) hα (by simp)
    (fun t _ ↦ by simp [hx₀]) hdiff hB
  obtain ⟨q, hq, -⟩ := exists_continuousOn_update_inter_of_integrableOn_radial_deriv_of_tendsto
    hx₀ hε hdiff (by simpa using hrad)
    (tendsto_norm_sub_mul_norm_fderivWithin_nhdsWithin_of_flatChart hΩ hJ hK hKΩ hsq hL hchart hR hu
      hCR huL huK henergy)
  -- On the real axis `u` takes values in the closed set `L ∩ K`.
  exact ⟨q, mem_of_tendsto_nhdsWithin_setOf_im_nonneg_diff_singleton hx₀ hR hq
    (hL.inter hK.isClosed) fun z hz hz0 ↦ ⟨huL z hz hz0, huK ⟨hz0.ge, hz⟩⟩, hq⟩

/-- **Removal of boundary punctures on a set with flat charts.** Let `J` be a `C^ℓ` field of
endomorphisms, `2 ≤ ℓ`, with `J² = -1` on an open subset `Ω` of a finite-dimensional real normed
space, `K ⊆ Ω` compact, and `L` a closed set with a flat chart of class `C^(ℓ+1)` at each point of
`L ∩ K`. Let `u` be a finite-energy `C³` solution of `∂ₜu = J(u) ∂ₛu` on the punctured closed
half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, `x₀` real, with derivatives within the closed upper
half-plane, mapping the real axis into `L` and the punctured half-disc into `K`. Then `u` has a
limit `q ∈ L ∩ K` at the puncture, and on some smaller half-disc `{0 ≤ im z} ∩ B_r(x₀)` the filling
`Function.update u x₀ q` is `C^ℓ`, up to the real axis and at the puncture, and solves the
Cauchy–Riemann equation at each of its points. -/
theorem exists_contDiffOn_update_inter_of_finite_energy_of_flatChart {ℓ : ℕ∞} (hℓ : 2 ≤ ℓ)
    (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ ℓ J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
    (hchart : ∀ p ∈ L ∩ K, ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart ℓ J L e) (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ q ∈ L ∩ K, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) ∧ ∃ r > 0, r ≤ R ∧
      ContDiffOn ℝ ℓ (Function.update u x₀ q) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ r) ∧
      ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r,
        fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z I =
          J (Function.update u x₀ q z)
            (fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z 1) := by
  obtain ⟨q, hq, hlim⟩ := exists_tendsto_of_finite_energy_of_flatChart hΩ
    (hJ.of_le (WithTop.coe_le_coe.2 hℓ)) hK hKΩ (fun y hy ↦ hsq y (hKΩ hy)) hL
    (fun p hp ↦ (hchart p hp).imp fun _ he ↦ ⟨he.1, he.2.of_le hℓ⟩) hx₀ hR hu hCR huL huK henergy
  -- Near the puncture one flat chart at `q`, with target in `Ω`, suffices.
  obtain ⟨e, hqe, he⟩ := hchart q hq
  have hΩe : (e.symm.restrOpen Ω hΩ).symm.target ⊆ Ω := fun y hy ↦
    (show y ∈ e.target ∧ y ∈ Ω by simpa using hy).2
  exact ⟨q, hq, hlim, (he.restrTarget hΩ rfl
    ).exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy hℓ (hJ.mono hΩe)
      (fun y hy ↦ hsq y (hΩe hy)) (by simpa using ⟨hqe, hKΩ hq.2⟩) hq.1 hR hx₀ hu hCR huL henergy
      hlim⟩

/-- **Removal of the singularity at the end of a half-plane, on a set with flat charts.** Let `J`,
`K` and `L` be as in `TauCeti.exists_contDiffOn_update_inter_of_finite_energy_of_flatChart`, and let
`u` be a `C³` solution of `∂ₜu = J(u) ∂ₛu` on the part `{0 ≤ im z} ∩ {‖z‖ > R}` of the closed upper
half-plane outside a disc, mapping the real axis into `L` and the whole set into `K`, of finite
energy. Then `u` has a limit `q ∈ L ∩ K` at infinity within the closed upper half-plane, and the map
`w ↦ u (-w⁻¹)`, filled with `q` at `0`, is a `C^ℓ` solution of the Cauchy–Riemann equation on some
half-disc `{0 ≤ im w} ∩ B_r(0)`. -/
theorem exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy_of_flatChart {ℓ : ℕ∞}
    (hℓ : 2 ≤ ℓ) (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ ℓ J Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hL : IsClosed L)
    (hchart : ∀ p ∈ L ∩ K, ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart ℓ J L e)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ,
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, z.im = 0 → u z ∈ L)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ) K)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ (closedBall 0 R)ᶜ)) :
    ∃ q ∈ L ∩ K, Tendsto u (cocompact ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 q) ∧ ∃ r > 0,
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
    exists_contDiffOn_update_inter_of_finite_energy_of_flatChart hℓ hΩ hJ hK hKΩ hsq hL hchart
      zero_im (inv_pos.2 hR) hu.comp_neg_inv_inter_ball_diff_singleton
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

end FlatCharts

section Embedding

variable {E H N W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I' : ModelWithCorners ℝ E H} [I'.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I' ∞ N] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {f : N → W} {J : W → W →L[ℝ] W} {K Ω : Set W} {u : ℂ → W} {ℓ : ℕ∞}

/-- The image of a smooth embedding has a flat chart at each of its points in `K` where its tangent
space is maximal totally real. -/
private theorem forall_exists_isTotallyRealFlatChart_range
    (hf : IsSmoothEmbedding I' 𝓘(ℝ, W) ∞ f) (hΩ : IsOpen Ω) (hJ : ContDiffOn ℝ (ℓ + 1) J Ω)
    (hKΩ : K ⊆ Ω) (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w)
    (htr : ∀ x, f x ∈ K →
      IsMaximalTotallyReal (J (f x)).toLinearMap (mfderiv I' 𝓘(ℝ, W) f x).range) :
    ∀ p ∈ range f ∩ K, ∃ e : OpenPartialHomeomorph (WithLp 2
      (EuclideanSpace ℝ (Fin (finrank ℝ E)) × EuclideanSpace ℝ (Fin (finrank ℝ E)))) W,
      p ∈ e.target ∧ IsTotallyRealFlatChart ℓ J (range f) e := by
  rintro _ ⟨⟨x, rfl⟩, hxK⟩
  obtain ⟨e, hxe, -, he⟩ := exists_isTotallyRealFlatChart_range hf hΩ (hKΩ hxK) hJ hsq (htr x hxK)
  exact ⟨e, hxe, he⟩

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
  exact exists_contDiffOn_update_inter_of_finite_energy_of_flatChart
    (V := EuclideanSpace ℝ (Fin (finrank ℝ E))) hℓ hΩ (hJ.of_le le_self_add) hK hKΩ hsq hfc
    (forall_exists_isTotallyRealFlatChart_range hf hΩ hJ hKΩ hsq htr) hx₀ hR hu hCR huL huK henergy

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
  exact exists_contDiffOn_update_comp_neg_inv_inter_of_finite_energy_of_flatChart
    (V := EuclideanSpace ℝ (Fin (finrank ℝ E))) hℓ hΩ (hJ.of_le le_self_add) hK hKΩ hsq hfc
    (forall_exists_isTotallyRealFlatChart_range hf hΩ hJ hKΩ hsq htr) hu hCR huL huK henergy

end Embedding

end TauCeti

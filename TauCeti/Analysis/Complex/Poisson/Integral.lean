/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Basic
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.MeasureTheory.Integral.Circle.Average
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.Topology.Circle.AddCircle

/-!
# The planar Poisson integral: harmonicity and boundary values

The Poisson average of integrable real boundary data is harmonic in the disk. For continuous
boundary data, it converges to the prescribed value as the interior point approaches the boundary.
Together these facts solve the planar Dirichlet problem on a disk: extended by the data on the
circle, the Poisson integral is continuous on the closed disk
(`TauCeti.continuousOn_piecewise_planarPoissonIntegral`), so the boundary values are recovered
uniformly (`TauCeti.exists_dist_planarPoissonIntegral_lt`), in particular along a uniform radial
dilation of the circle (`TauCeti.exists_dist_planarPoissonIntegral_add_smul_sub_lt`). At the
center the Poisson integral is the circle average of the data
(`TauCeti.planarPoissonIntegral_self`), and along the parametrization of the circle it is
`(2π)⁻¹` times the integral over one period of the kernel times the data
(`TauCeti.planarPoissonIntegral_eq_integral`). Poisson integrals of dominated, almost everywhere
convergent boundary data converge off the circle
(`TauCeti.tendsto_planarPoissonIntegral_of_dominated`).

The Poisson integral is the real part of Mathlib's analytic Herglotz–Riesz integral, on a circle
of any center
(`TauCeti.planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul`). Parametrizing
the unit circle by `AddCircle.toCircle`, the Poisson kernel of a pole inside the unit disk is a
continuous function on the additive circle with normalized Haar integral one, and the integral of
the Herglotz–Riesz kernel against an integrable function on the additive circle is holomorphic in
the pole off the unit circle
(`MeasureTheory.Integrable.differentiableOn_integral_herglotzRieszKernel_toCircle_smul`).
See L. C. Evans, *Partial Differential Equations*, Section 2.2.4.
-/

public section

noncomputable section

namespace TauCeti

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped Interval Topology

/-- The Poisson average of real boundary data on the circle of radius `R` centered at `c`.
For integrable data it is harmonic at points off the circle. -/
def planarPoissonIntegral (g : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  circleAverage (poissonKernel c w • g) c R

/-- The Poisson integral agrees with the usual circle average of the Poisson kernel times the
boundary data. -/
theorem planarPoissonIntegral_def (g : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) :
    planarPoissonIntegral g c R w = circleAverage (poissonKernel c w • g) c R := by
  rw [planarPoissonIntegral]

/-- The Poisson integral of zero boundary data is zero. -/
@[simp] theorem planarPoissonIntegral_zero (c : ℂ) (R : ℝ) (w : ℂ) :
    planarPoissonIntegral (fun _ ↦ 0) c R w = 0 := by
  have h : poissonKernel c w • (fun _ : ℂ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    ext z
    simp
  rw [planarPoissonIntegral_def, h]
  exact circleAverage_const (0 : ℝ) c R

/-- The Poisson integral is additive in circle-integrable boundary data away from the circle. -/
theorem planarPoissonIntegral_add {g₁ g₂ : ℂ → ℝ} {c : ℂ} {R : ℝ} {w : ℂ}
    (hg₁ : CircleIntegrable g₁ c R) (hg₂ : CircleIntegrable g₂ c R)
    (hw : w ∉ sphere c |R|) :
    planarPoissonIntegral (g₁ + g₂) c R w =
      planarPoissonIntegral g₁ c R w + planarPoissonIntegral g₂ c R w := by
  have hK := continuousOn_poissonKernel (c := c) hw
  rw [planarPoissonIntegral_def, planarPoissonIntegral_def, planarPoissonIntegral_def]
  convert circleAverage_add (hg₁.continuousOn_smul hK) (hg₂.continuousOn_smul hK) using 1
  congr 1
  ext z
  simp [Pi.mul_apply, mul_add]

/-- The Poisson integral commutes with real scalar multiplication. -/
@[simp] theorem planarPoissonIntegral_smul (a : ℝ) (g : ℂ → ℝ) (c : ℂ) (R : ℝ)
    (w : ℂ) : planarPoissonIntegral (a • g) c R w =
      a • planarPoissonIntegral g c R w := by
  simpa [planarPoissonIntegral_def, smul_comm] using
    (circleAverage_smul (a := a) (f := poissonKernel c w • g) (c := c) (R := R))

/-- Boundary data agreeing on the circle have the same Poisson integral. -/
theorem planarPoissonIntegral_congr_sphere {g₁ g₂ : ℂ → ℝ} {c : ℂ} {R : ℝ} {w : ℂ}
    (h : Set.EqOn g₁ g₂ (sphere c |R|)) :
    planarPoissonIntegral g₁ c R w = planarPoissonIntegral g₂ c R w := by
  rw [planarPoissonIntegral_def, planarPoissonIntegral_def]
  exact circleAverage_congr_sphere (fun z hz ↦ by simp [h hz])

/-- The Poisson integral is the real part of the Herglotz–Riesz integral of the boundary data,
at every point off the circle. -/
theorem planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul {g : ℂ → ℝ} {c w : ℂ}
    {R : ℝ} (hg : CircleIntegrable g c R) (hw : w ∉ sphere c |R|) :
    planarPoissonIntegral g c R w =
      (circleAverage (fun ζ ↦ herglotzRieszKernel c w ζ • (g ζ : ℂ)) c R).re := by
  have hgc : CircleIntegrable (fun ζ ↦ (g ζ : ℂ)) c R := hg.ofReal
  have hK : CircleIntegrable (fun ζ ↦ herglotzRieszKernel c w ζ • (g ζ : ℂ)) c R :=
    hgc.continuousOn_smul (continuousOn_herglotzRieszKernel_sphere hw)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hK, planarPoissonIntegral_def]
  congr 1
  ext ζ
  simp [poissonKernel_eq_re_herglotzRieszKernel, Complex.mul_re]

/-- The planar Poisson integral of circle-integrable data is harmonic away from the circle,
in particular throughout the open disk. -/
theorem harmonicOnNhd_planarPoissonIntegral {g : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hg : CircleIntegrable g c R) :
    HarmonicOnNhd (planarPoissonIntegral g c R) (sphere c |R|)ᶜ := by
  have hgc : CircleIntegrable (fun ζ ↦ (g ζ : ℂ)) c R := hg.ofReal
  have hU : IsOpen (sphere c |R|)ᶜ := isClosed_sphere.isOpen_compl
  have hF : DifferentiableOn ℂ
      (fun w ↦ circleAverage (fun ζ ↦ herglotzRieszKernel c w ζ • (g ζ : ℂ)) c R)
      (sphere c |R|)ᶜ := fun w hw ↦
    (hgc.hasDerivAt_circleAverage_herglotzRieszKernel_smul hw).differentiableAt
      |>.differentiableWithinAt
  intro w hw
  have heq : planarPoissonIntegral g c R =ᶠ[𝓝 w]
      fun z ↦ (circleAverage (fun ζ ↦ herglotzRieszKernel c z ζ • (g ζ : ℂ)) c R).re := by
    filter_upwards [hU.mem_nhds hw] with z hz
    exact planarPoissonIntegral_eq_re_circleAverage_herglotzRieszKernel_smul hg hz
  exact (harmonicAt_congr_nhds heq).2 (hF.analyticAt (hU.mem_nhds hw)).harmonicAt_re

/-- The Poisson integral preserves constant boundary data at every point inside the disk. In
particular, the Poisson kernel has circle average one there. -/
@[simp] theorem planarPoissonIntegral_const {c : ℂ} {R : ℝ} {w : ℂ}
    (hw : w ∈ ball c |R|) (a : ℝ) :
    planarPoissonIntegral (fun _ : ℂ ↦ a) c R w = a := by
  have hc : HarmonicOnNhd (fun _ : ℂ ↦ a) (closedBall c |R|) :=
    fun _ _ ↦ harmonicAt_const a
  rw [planarPoissonIntegral_def]
  simpa only [circleAverage_abs_radius] using hc.circleAverage_poissonKernel_smul hw

/-- The Poisson kernel has circle average one at every point inside the disk. -/
@[simp] theorem circleAverage_poissonKernel {c : ℂ} {R : ℝ} {w : ℂ} (hw : w ∈ ball c |R|) :
    circleAverage (poissonKernel c w) c R = 1 := by
  have hK : poissonKernel c w • (fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel c w := by
    ext y
    simp
  simpa only [planarPoissonIntegral_def, hK] using planarPoissonIntegral_const hw 1

/-- At the center of a circle of nonzero radius, the Poisson integral is the circle average of the
boundary data. -/
@[simp] theorem planarPoissonIntegral_self (g : ℂ → ℝ) (c : ℂ) {R : ℝ} (hR : R ≠ 0) :
    planarPoissonIntegral g c R c = circleAverage g c R := by
  rw [planarPoissonIntegral_def]
  refine circleAverage_congr_sphere fun z hz ↦ ?_
  have hz : ‖z - c‖ ≠ 0 := by
    rw [← dist_eq_norm, mem_sphere.1 hz]
    exact abs_ne_zero.2 hR
  simp [poissonKernel_def, div_self (pow_ne_zero 2 hz)]

/-- For a pole in the closed unit disk, the circle Poisson kernel equals its norm. -/
theorem norm_poissonKernel_toCircle {T : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (t : AddCircle T) :
    ‖poissonKernel 0 w (AddCircle.toCircle t)‖ = poissonKernel 0 w (AddCircle.toCircle t) :=
  Real.norm_of_nonneg (poissonKernel_nonneg (by simpa using hw))

/-- A real pole gives an even Poisson density on the additive circle. -/
@[simp] theorem _root_.Real.poissonKernel_toCircle_neg (ρ : ℝ) {T : ℝ} (t : AddCircle T) :
    poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle (-t)) =
      poissonKernel 0 (ρ : ℂ) (AddCircle.toCircle t) := by
  have hn : ‖(AddCircle.toCircle (-t) : ℂ) - (ρ : ℂ)‖ =
      ‖(AddCircle.toCircle t : ℂ) - (ρ : ℂ)‖ := by
    rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, ← Complex.conj_ofReal ρ,
      ← map_sub, Complex.norm_conj]
    simp only [Complex.conj_ofReal]
  simp only [poissonKernel_def, sub_zero, Circle.norm_coe, hn]

/-- Rotating the pole of the circle Poisson kernel by `toCircle x` rotates its argument back: the
kernel at pole `w * toCircle x` and point `toCircle s` is the kernel at pole `w` and point
`toCircle (s - x)`. -/
theorem _root_.Complex.poissonKernel_mul_toCircle (w : ℂ) {T : ℝ} (x s : AddCircle T) :
    poissonKernel 0 (w * AddCircle.toCircle x) (AddCircle.toCircle s) =
      poissonKernel 0 w (AddCircle.toCircle (s - x)) := by
  have hsub : (AddCircle.toCircle s : ℂ) - w * AddCircle.toCircle x =
      ((AddCircle.toCircle (s - x) : ℂ) - w) * AddCircle.toCircle x := by
    rw [sub_mul, ← Circle.coe_mul, ← AddCircle.toCircle_add, sub_add_cancel]
  simp only [poissonKernel_def, sub_zero, hsub, norm_mul, Circle.norm_coe, mul_one]

/-- For a pole inside the unit disk, the Poisson kernel parametrized by `AddCircle.toCircle` is
continuous on the additive circle. -/
theorem continuous_poissonKernel_toCircle {T : ℝ} {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous fun t : AddCircle T ↦ poissonKernel 0 w (AddCircle.toCircle t) :=
  (continuousOn_poissonKernel (s := sphere 0 1) (by simpa using hw.ne)).comp_continuous
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle) fun t ↦ by simp

/-- For a pole inside the unit disk, the Poisson kernel parametrized by `AddCircle.toCircle` has
normalized Haar integral one. -/
theorem integral_poissonKernel_toCircle {T : ℝ} [Fact (0 < T)] {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ t : AddCircle T, poissonKernel 0 w (AddCircle.toCircle t) ∂AddCircle.haarAddCircle = 1 := by
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := T) (poissonKernel 0 w) 0 1
  simp only [ofReal_one, one_mul, add_zero] at h
  rw [h, circleAverage_poissonKernel (by simpa using hw)]

/-- For `|r| ≠ 1` the Herglotz–Riesz kernel `(1 + z) / (1 - z)` is continuous on `|z| = |r|`. -/
theorem continuous_herglotzRieszKernel_mul_toCircle_one {T r : ℝ} (hr : |r| ≠ 1) :
    Continuous fun s : AddCircle T ↦
      herglotzRieszKernel 0 (r * AddCircle.toCircle s) 1 := by
  have hz : Continuous fun s : AddCircle T ↦ (r : ℂ) * AddCircle.toCircle s :=
    continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
  simp only [herglotzRieszKernel_def, sub_zero]
  refine (continuous_const.add hz).div (continuous_const.sub hz) fun s ↦ sub_ne_zero.2 fun h ↦ hr ?_
  simpa using (congrArg norm h).symm

/-- **The Herglotz–Riesz integral of an integrable function is holomorphic.** For integrable `f` on
the additive circle of positive period `T`, with values in a complex normed space, the integral of
the Herglotz–Riesz kernel with pole `w` against `f` is a holomorphic function of `w` off the unit
circle. -/
theorem _root_.MeasureTheory.Integrable.differentiableOn_integral_herglotzRieszKernel_toCircle_smul
    {T : ℝ} [Fact (0 < T)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : AddCircle T → E}
    (hf : Integrable f AddCircle.haarAddCircle) :
    DifferentiableOn ℂ (fun w ↦ ∫ t : AddCircle T,
      herglotzRieszKernel 0 w (AddCircle.toCircle t) • f t ∂AddCircle.haarAddCircle)
      (sphere 0 1)ᶜ := by
  have h := differentiableOn_circleAverage_herglotzRieszKernel_smul
    hf.circleIntegrable_comp_mul_arg
  rw [abs_one] at h
  refine h.congr fun w _ ↦ ?_
  rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := T)]
  simp only [ofReal_one, one_mul, add_zero,
    AddCircle.coe_mul_arg_toCircle (Fact.out : 0 < T).ne']

/-- Inside the disk, subtracting a constant from the Poisson integral subtracts it from the
boundary data under the kernel. -/
theorem planarPoissonIntegral_sub_const {g : ℂ → ℝ} {c : ℂ} {R : ℝ} {w : ℂ}
    (hg : CircleIntegrable g c R) (hw : w ∈ ball c |R|) (a : ℝ) :
    planarPoissonIntegral g c R w - a =
      circleAverage (fun y ↦ poissonKernel c w y * (g y - a)) c R := by
  have hK := continuousOn_poissonKernel (c := c) (Set.disjoint_right.mp sphere_disjoint_ball hw)
  have hgK : CircleIntegrable (poissonKernel c w • g) c R := hg.continuousOn_smul hK
  have haK : CircleIntegrable (poissonKernel c w • fun _ : ℂ ↦ a) c R :=
    continuousOn_const.circleIntegrable'.continuousOn_smul hK
  conv_lhs => rw [← planarPoissonIntegral_const hw a]
  rw [planarPoissonIntegral_def, planarPoissonIntegral_def, ← circleAverage_sub hgK haK]
  congr 1
  ext y
  simp [mul_sub]

/-- The Poisson integral is `(2π)⁻¹` times the integral over one period of the Poisson kernel times
the boundary data, along the parametrization `θ ↦ circleMap c R θ` of the circle. -/
theorem planarPoissonIntegral_eq_integral (g : ℂ → ℝ) (c : ℂ) (R : ℝ) (w : ℂ) :
    planarPoissonIntegral g c R w = (2 * π)⁻¹ *
      ∫ θ in Ioc 0 (2 * π), poissonKernel c w (circleMap c R θ) * g (circleMap c R θ) := by
  rw [planarPoissonIntegral_def, circleAverage_def, intervalIntegral.integral_of_le two_pi_pos.le]
  simp only [smul_eq_mul, Pi.mul_apply]

/-- Inside the disk, over one period, `2π` times the excess of the Poisson integral of
circle-integrable data over a constant `a` is the integral of the Poisson kernel times the excess
of the data over `a`. -/
theorem two_pi_mul_planarPoissonIntegral_sub_const {g : ℂ → ℝ} {c : ℂ} {R : ℝ} {w : ℂ}
    (hg : CircleIntegrable g c R) (hw : w ∈ ball c |R|) (a : ℝ) :
    2 * π * (planarPoissonIntegral g c R w - a) =
      ∫ θ in Ioc 0 (2 * π), poissonKernel c w (circleMap c R θ) * (g (circleMap c R θ) - a) := by
  rw [planarPoissonIntegral_sub_const hg hw a, circleAverage_def,
    intervalIntegral.integral_of_le two_pi_pos.le, smul_eq_mul, mul_inv_cancel_left₀ two_pi_pos.ne']

/-- The Poisson integral preserves order between circle-integrable boundary data in the disk. -/
theorem planarPoissonIntegral_mono {g₁ g₂ : ℂ → ℝ} {c : ℂ} {R : ℝ} {w : ℂ}
    (hg₁ : CircleIntegrable g₁ c R) (hg₂ : CircleIntegrable g₂ c R)
    (hw : w ∈ ball c |R|)
    (hle : ∀ z ∈ sphere c |R|, g₁ z ≤ g₂ z) :
    planarPoissonIntegral g₁ c R w ≤ planarPoissonIntegral g₂ c R w := by
  have hK := continuousOn_poissonKernel (c := c) (Set.disjoint_right.mp sphere_disjoint_ball hw)
  have hpoint : ∀ z ∈ sphere c |R|,
      (poissonKernel c w • g₁) z ≤ (poissonKernel c w • g₂) z := by
    intro z hz
    exact mul_le_mul_of_nonneg_left (hle z hz)
      (poissonKernel_nonneg ((mem_ball_iff_norm.1 hw).le.trans (mem_sphere_iff_norm.1 hz).ge))
  rw [planarPoissonIntegral_def, planarPoissonIntegral_def]
  exact circleAverage_mono (hg₁.continuousOn_smul hK) (hg₂.continuousOn_smul hK) hpoint

/-- Nonnegative boundary data have a nonnegative Poisson integral in the disk. -/
theorem planarPoissonIntegral_nonneg {g : ℂ → ℝ} {c : ℂ} {R : ℝ} {w : ℂ}
    (hw : w ∈ ball c |R|) (hnonneg : ∀ z ∈ sphere c |R|, 0 ≤ g z) :
    0 ≤ planarPoissonIntegral g c R w := by
  have hpoint : ∀ z ∈ sphere c |R|, (0 : ℝ) ≤ (poissonKernel c w • g) z := by
    intro z hz
    exact mul_nonneg
      (poissonKernel_nonneg ((mem_ball_iff_norm.1 hw).le.trans (mem_sphere_iff_norm.1 hz).ge))
      (hnonneg z hz)
  simpa [planarPoissonIntegral_def] using circleAverage_nonneg_of_nonneg hpoint

/-- **Dominated convergence for the Poisson integral.** If boundary data `g i`, measurable along
the parametrization `θ ↦ circleMap c R θ` of the circle over one period, are bounded there almost
everywhere by a circle-integrable `bound` and converge almost everywhere to `g₀`, then their
Poisson integrals converge to that of `g₀` at every point off the circle. -/
theorem tendsto_planarPoissonIntegral_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {g : ι → ℂ → ℝ} {g₀ bound : ℂ → ℝ} {c z : ℂ} {R : ℝ}
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun θ ↦ g i (circleMap c R θ))
      (volume.restrict (Ioc 0 (2 * π))))
    (hbound : ∀ᶠ i in l, ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)),
      ‖g i (circleMap c R θ)‖ ≤ bound (circleMap c R θ))
    (hint : CircleIntegrable bound c R)
    (hlim : ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)),
      Tendsto (fun i ↦ g i (circleMap c R θ)) l (𝓝 (g₀ (circleMap c R θ))))
    (hz : z ∉ sphere c |R|) :
    Tendsto (fun i ↦ planarPoissonIntegral (g i) c R z) l
      (𝓝 (planarPoissonIntegral g₀ c R z)) := by
  have hI : Ι 0 (2 * π) = Ioc 0 (2 * π) := uIoc_of_le two_pi_pos.le
  -- The Poisson kernel with pole `z` is continuous, hence bounded, on the circle.
  have hK : Continuous fun θ ↦ poissonKernel c z (circleMap c R θ) :=
    (continuousOn_poissonKernel hz).comp_continuous (continuous_circleMap c R)
      (circleMap_mem_sphere' c R)
  obtain ⟨K, hKb⟩ := (isCompact_sphere c |R|).exists_bound_of_continuousOn
    (continuousOn_poissonKernel (c := c) hz)
  have hconv : Tendsto (fun i ↦ ∫ θ in 0..2 * π,
      poissonKernel c z (circleMap c R θ) * g i (circleMap c R θ)) l
      (𝓝 (∫ θ in 0..2 * π, poissonKernel c z (circleMap c R θ) * g₀ (circleMap c R θ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun θ ↦ K * bound (circleMap c R θ)) ?_ ?_
      (((circleIntegrable_def _ c R).1 hint).const_mul K) ?_
    · filter_upwards [hmeas] with i hi
      rw [hI]
      exact hK.aestronglyMeasurable.mul hi
    · filter_upwards [hbound] with i hi
      rw [hI, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hi] with θ hθ
      rw [norm_mul]
      exact mul_le_mul (hKb _ (circleMap_mem_sphere' c R θ)) hθ (norm_nonneg _)
        ((norm_nonneg _).trans (hKb _ (circleMap_mem_sphere' c R θ)))
    · rw [hI, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hlim] with θ hθ
      exact hθ.const_mul _
  simpa only [planarPoissonIntegral_def, circleAverage_def, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul] using hconv.const_smul (2 * π)⁻¹

/-- The approximate-identity estimate behind boundary recovery: on the arc where the data are
`eps`-close to `g z`, the integrand is controlled by the kernel times `eps`; on the remaining arc,
at distance at least `delta` from `z`, the far-field kernel bound and a global bound `C` on the
data apply. -/
private theorem abs_poissonKernel_mul_sub_le {g : ℂ → ℝ} {c w y z : ℂ} {R C eps delta : ℝ}
    (hdelta : 0 < delta) (heps : 0 ≤ eps) (hw : w ∈ ball c |R|) (hy : y ∈ sphere c |R|)
    (hwz : dist w z ≤ delta / 2) (hC : |g y - g z| ≤ C)
    (hnear : dist y z < delta → |g y - g z| < eps) :
    |poissonKernel c w y * (g y - g z)| ≤
      eps * poissonKernel c w y + (R ^ 2 - ‖w - c‖ ^ 2) / (delta / 2) ^ 2 * C := by
  have hK : 0 ≤ poissonKernel c w y :=
    poissonKernel_nonneg ((mem_ball_iff_norm.1 hw).le.trans (mem_sphere_iff_norm.1 hy).ge)
  have hB : 0 ≤ (R ^ 2 - ‖w - c‖ ^ 2) / (delta / 2) ^ 2 := by
    have hwc : ‖w - c‖ < |R| := mem_ball_iff_norm.mp hw
    exact div_nonneg (by nlinarith [norm_nonneg (w - c), sq_abs R]) (sq_nonneg _)
  rw [abs_mul, abs_of_nonneg hK]
  by_cases hyz : dist y z < delta
  · rw [mul_comm eps]
    exact (mul_le_mul_of_nonneg_left (hnear hyz).le hK).trans
      (le_add_of_nonneg_right (mul_nonneg hB ((abs_nonneg _).trans hC)))
  · have hKle : poissonKernel c w y ≤ (R ^ 2 - ‖w - c‖ ^ 2) / (delta / 2) ^ 2 :=
      poissonKernel_le_of_le_dist (half_pos hdelta) (ball_subset_closedBall hw) hy (by
        linarith [dist_triangle y w z, dist_comm y w])
    exact (mul_le_mul hKle hC (abs_nonneg _) hB).trans
      (le_add_of_nonneg_left (mul_nonneg heps hK))

/-- The Poisson integral of continuous boundary data converges to the prescribed value when its
argument approaches a boundary point through the open disk. -/
theorem tendsto_planarPoissonIntegral {g : ℂ → ℝ} {c z : ℂ} {R : ℝ}
    (hg : ContinuousOn g (sphere c |R|)) (hz : z ∈ sphere c |R|) :
    Tendsto (planarPoissonIntegral g c R) (nhdsWithin z (ball c |R|)) (nhds (g z)) := by
  -- Compactness of the boundary gives both a global bound and a uniform local estimate for `g`.
  obtain ⟨C, hC⟩ := (isCompact_sphere c |R|).exists_bound_of_continuousOn
    (hg.sub continuousOn_const)
  have hgunif := (isCompact_sphere c |R|).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at hgunif
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨delta, hdelta, hdelta_g⟩ := hgunif (eps / 2) (half_pos heps)
  -- This far-field bound tends to zero as the pole approaches the boundary point.
  let B : ℂ → ℝ := fun w ↦ (R ^ 2 - ‖w - c‖ ^ 2) / (delta / 2) ^ 2
  have hBz : B z = 0 := by
    have hznorm : ‖z - c‖ = |R| := by simpa [mem_sphere, dist_eq_norm] using hz
    simp [B, hznorm]
  have hBlim : Tendsto (fun w ↦ B w * C) (nhdsWithin z (ball c |R|)) (nhds 0) := by
    have hcont : Continuous (fun w ↦ B w * C) := by
      dsimp [B]
      fun_prop
    simpa [hBz] using (hcont.tendsto z).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ w in nhdsWithin z (ball c |R|), B w * C < eps / 2 :=
    hBlim.eventually_lt_const (half_pos heps)
  have hnear : ∀ᶠ w in nhdsWithin z (ball c |R|), dist w z ≤ delta / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds z (half_pos hdelta))
  filter_upwards [self_mem_nhdsWithin, hsmall, hnear] with w hw hwsmall hwnear
  have hK := continuousOn_poissonKernel (c := c) (Set.disjoint_right.mp sphere_disjoint_ball hw)
  have hdiff_i : CircleIntegrable (fun y ↦ poissonKernel c w y * (g y - g z)) c R :=
    (hK.mul (hg.sub continuousOn_const)).circleIntegrable'
  -- Positivity and mass one turn the pointwise majorant into the required integral estimate.
  rw [Real.dist_eq, planarPoissonIntegral_sub_const hg.circleIntegrable' hw]
  calc
    |circleAverage (fun y ↦ poissonKernel c w y * (g y - g z)) c R| ≤
        circleAverage (fun y ↦ |poissonKernel c w y * (g y - g z)|) c R :=
      abs_circleAverage_le_circleAverage_abs
    _ ≤ circleAverage (fun y ↦ eps / 2 * poissonKernel c w y + B w * C) c R :=
      circleAverage_mono hdiff_i.fun_abs (by fun_prop) fun y hy ↦
        abs_poissonKernel_mul_sub_le hdelta (half_pos heps).le hw hy hwnear
          (by simpa using hC y hy) (by simpa [Real.dist_eq] using hdelta_g y hy z hz)
    _ = eps / 2 + B w * C := by
      have hmass := circleAverage_fun_smul (a := eps / 2) (f := poissonKernel c w) (c := c) (R := R)
      simp only [smul_eq_mul, circleAverage_poissonKernel hw, mul_one] at hmass
      rw [circleAverage_fun_add (by fun_prop) (by fun_prop), circleAverage_const, hmass]
    _ < eps := by linarith

/-- The Poisson integral of continuous boundary data, extended by the data on the circle, is
continuous on the closed disk. This is the solution of the Dirichlet problem on the disk. -/
theorem continuousOn_piecewise_planarPoissonIntegral {g : ℂ → ℝ} {c : ℂ} {R : ℝ}
    [∀ w, Decidable (w ∈ ball c |R|)] (hg : ContinuousOn g (sphere c |R|)) :
    ContinuousOn ((ball c |R|).piecewise (planarPoissonIntegral g c R) g) (closedBall c |R|) := by
  have hcompl : closedBall c |R| ∩ (ball c |R|)ᶜ = sphere c |R| := by
    rw [← sdiff_eq, closedBall_sdiff_ball]
  have hfront (w : ℂ) (hw : w ∈ closedBall c |R| ∩ frontier (ball c |R|)) :
      w ∈ sphere c |R| ∧ (ball c |R|).piecewise (planarPoissonIntegral g c R) g w = g w := by
    have hws : w ∈ sphere c |R| := frontier_ball_subset_sphere hw.2
    exact ⟨hws, Set.piecewise_eq_of_notMem _ _ _ (Set.disjoint_left.mp sphere_disjoint_ball hws)⟩
  refine ContinuousOn.piecewise' (fun w hw ↦ ?_) (fun w hw ↦ ?_) ?_ ?_
  · rw [(hfront w hw).2, inter_eq_right.2 ball_subset_closedBall]
    exact tendsto_planarPoissonIntegral hg (hfront w hw).1
  · rw [(hfront w hw).2, hcompl]
    exact hg w (hfront w hw).1
  · rw [inter_eq_right.2 ball_subset_closedBall]
    exact fun w hw ↦ (harmonicOnNhd_planarPoissonIntegral hg.circleIntegrable' w
      (Set.disjoint_right.mp sphere_disjoint_ball hw)).1.continuousAt.continuousWithinAt
  · rwa [hcompl]

/-- **Uniform boundary recovery.** For continuous boundary data `g`, the Poisson integral at a
point `w` of the open disk is uniformly close to `g ζ` for every point `ζ` of the circle near
`w`. -/
theorem exists_dist_planarPoissonIntegral_lt {g : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hg : ContinuousOn g (sphere c |R|)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w ∈ ball c |R|, ∀ ζ ∈ sphere c |R|, dist w ζ < δ →
      dist (planarPoissonIntegral g c R w) (g ζ) < ε := by
  classical
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall c |R|).uniformContinuousOn_of_continuous
      (continuousOn_piecewise_planarPoissonIntegral hg)) ε hε
  refine ⟨δ, hδ, fun w hw ζ hζ hwζ ↦ ?_⟩
  have h := hδε w (ball_subset_closedBall hw) ζ (sphere_subset_closedBall hζ) hwζ
  rwa [Set.piecewise_eq_of_mem _ _ _ hw,
    Set.piecewise_eq_of_notMem _ _ _ (Set.disjoint_left.mp sphere_disjoint_ball hζ)] at h

/-- **Uniform radial boundary recovery.** For continuous boundary data `g` on a circle of nonzero
radius, some dilation factor `r < 1` makes the Poisson integral at `c + r • (ζ - c)` uniformly
close to `g ζ` for every point `ζ` of the circle. -/
theorem exists_dist_planarPoissonIntegral_add_smul_sub_lt {g : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : R ≠ 0) (hg : ContinuousOn g (sphere c |R|)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ ζ ∈ sphere c |R|,
      dist (planarPoissonIntegral g c R (c + r • (ζ - c))) (g ζ) < ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_dist_planarPoissonIntegral_lt hg hε
  have hR' : 0 < |R| := abs_pos.2 hR
  set r := max (1 / 2) (1 - δ / (2 * |R|))
  have hr0 : 0 < r := lt_max_of_lt_left one_half_pos
  have hr1 : r < 1 := max_lt (by norm_num) (by have := div_pos hδ (mul_pos two_pos hR'); linarith)
  refine ⟨r, ⟨hr0, hr1⟩, fun ζ hζ ↦ ?_⟩
  have hζc : ‖ζ - c‖ = |R| := mem_sphere_iff_norm.1 hζ
  refine hδε _ ?_ ζ hζ ?_
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr0.le, hζc]
    exact mul_lt_of_lt_one_left hR' hr1
  · have hsub : c + r • (ζ - c) - ζ = -((1 - r) • (ζ - c)) := by
      rw [sub_smul, one_smul]
      abel
    rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), hζc]
    have hle : 1 - δ / (2 * |R|) ≤ r := le_max_right _ _
    have hδR : δ / (2 * |R|) * |R| = δ / 2 := by field_simp
    nlinarith

end TauCeti

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.BoundaryConcentration
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral

/-!
# The Poisson integral of the Euclidean unit ball and the Dirichlet problem

For boundary data `g` on the unit sphere `S` of `ℝⁿ`, the **Poisson integral**

`P[g](x) = ∫_S K(x, y) g(y) dσ(y)`

averages `g` against the Poisson kernel `K = TauCeti.ballPoissonKernel` of the unit ball, with
respect to the surface measure `σ = volume.toSphere` on `S`.  It is the candidate solution of the
Dirichlet problem `Δu = 0` in the ball, `u = g` on `S`.

This file proves that the Poisson kernel has **mass one**: `∫_S K(x, y) dσ(y) = 1` for every
pole `x` in the open ball (`n ≠ 0`).  For `x = r θ` with `‖θ‖ = 1` and a boundary point `y`, the
distances `‖r θ - y‖` and `‖r y - θ‖` agree, so `K(x, y) = K(r y, θ)`; the integral over `y` is
then the sphere integral of the function `K(·, θ)`, harmonic on the closed ball of radius
`r < 1`, and the mean-value property evaluates it as `σ(S) K(0, θ) = 1`.

With positivity of the kernel and its far-field bound, mass one makes the Poisson kernel an
approximate identity on the sphere: the Poisson integral of continuous boundary data tends to
`g z` as its argument tends to a boundary point `z` from inside the ball
(`TauCeti.tendsto_ballPoissonIntegral`).

The Poisson integral of integrable data is harmonic off the sphere: the kernel `K(·, y)` is
harmonic away from `y` and smooth jointly in `(x, y)` off the diagonal, so the Laplacian may be
taken under the integral sign (`TauCeti.harmonicOnNhd_integral_smul_of_contDiffOn`).  Together with
boundary attainment this solves the Dirichlet problem `Δu = 0` in the ball, `u = g` on the sphere,
for continuous data.  Since harmonicity is invariant under isometries and homotheties, the same
holds on every ball of a finite-dimensional real inner product space.  In nonzero dimension the
solution is unique by the maximum principle, so every function harmonic in the unit ball and
continuous on its closure is there the Poisson integral of its boundary values.  For `n = 0` the
sphere is empty, the ball is a point, and every constant is a solution.

## Main declarations

* `TauCeti.integral_ballPoissonKernel`: for `n ≠ 0`, the Poisson kernel of the ball has mass one.
* `TauCeti.ballPoissonIntegral`: the Poisson integral of boundary data on the unit sphere.
* `TauCeti.ballPoissonIntegral_const`, `TauCeti.ballPoissonIntegral_add`,
  `TauCeti.ballPoissonIntegral_smul`, `TauCeti.ballPoissonIntegral_mono`,
  `TauCeti.ballPoissonIntegral_mono_ae`: in the open ball the Poisson integral is a positive linear
  operator on integrable data; for `n ≠ 0` it preserves constants.
* `TauCeti.abs_ballPoissonIntegral_le`: the maximum principle, `|P[g]| ≤ C` in the open ball for
  `|g| ≤ C`, when `n ≠ 0`.
* `TauCeti.ballPoissonIntegral_apply_zero`: at the centre the Poisson integral is the average over
  the sphere.
* `TauCeti.tendsto_ballPoissonIntegral_of_tendsto_lintegral`: at a point off the sphere the
  Poisson integral is continuous for `L¹` convergence of the boundary data.
* `TauCeti.tendsto_ballPoissonIntegral_of_dominated`: the same for dominated almost-everywhere
  convergence of the boundary data.
* `TauCeti.tendsto_ballPoissonIntegral`: the Poisson integral of continuous boundary data attains
  the boundary values.
* `TauCeti.harmonicOnNhd_ballPoissonIntegral`: the Poisson integral is harmonic off the sphere.
* `TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq`: existence of a solution of the
  Dirichlet problem on the unit ball for continuous boundary data, given by the Poisson integral.
* `TauCeti.eqOn_ballPoissonIntegral_of_harmonicOnNhd`: for `n ≠ 0`, the Poisson representation of a
  function harmonic in the unit ball and continuous on its closure.
* `TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere`: existence of a solution
  of the Dirichlet problem on every ball of a finite-dimensional real inner product space, by an
  isometry and a homothety.

## References

The boundary argument and operator API are adapted from the planar formalization in
`TauCeti/Analysis/Complex/Poisson/Integral.lean`.

* L. C. Evans, *Partial Differential Equations*, Section 2.2.4, Theorem 15.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.5, Theorem 2.6.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter

open scoped RealInnerProductSpace Topology

variable {n : ℕ}

/-- **The Poisson kernel of the ball has mass one.**  For a pole `x` in the open unit ball of
`ℝⁿ`, `n ≠ 0`, the Poisson kernel `K(x, ·)` integrates to one against the surface measure of the
unit sphere. -/
@[simp]
theorem integral_ballPoissonKernel (hn : n ≠ 0) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ballPoissonKernel n x y ∂volume.toSphere =
      1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    infer_instance
  set r := ‖x‖
  obtain ⟨θ, hθ, hxθ⟩ : ∃ θ : EuclideanSpace ℝ (Fin n), ‖θ‖ = 1 ∧ x = r • θ := by
    rcases eq_or_ne x 0 with rfl | h0
    · obtain ⟨θ, hθ⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
      exact ⟨θ, hθ, by simp [r]⟩
    · exact ⟨r⁻¹ • x, by simp [r, norm_smul, h0], by simp [r, smul_smul, h0]⟩
  -- Exchanging the roles of the directions `θ` and `y` turns `K(x, y)` into `K(r y, θ)`.
  have hswap (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      ballPoissonKernel n x y =
        ballPoissonKernel n (0 + r • (y : EuclideanSpace ℝ (Fin n))) θ := by
    rw [zero_add, ← ballPoissonKernel_smul_comm (hθ.trans (norm_eq_of_mem_sphere y).symm), ← hxθ]
  have hu : HarmonicOnNhd (fun z ↦ ballPoissonKernel n z θ)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := fun z hz ↦ by
    refine harmonicAt_ballPoissonKernel_left hθ fun hzθ ↦ ?_
    rw [mem_closedBall_zero_iff, hzθ, hθ] at hz
    exact hx.not_ge hz
  have hω := volume_real_unitBall_pos n
  rw [integral_congr_ae (ae_of_all _ hswap), hu.integral_toSphere_eq (norm_nonneg x),
    Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, ballPoissonKernel_def]
  simp only [norm_zero, zero_sub, norm_neg, hθ, one_pow, smul_eq_mul]
  field_simp
  norm_num

/-- The Poisson kernel with any pole times integrable boundary data is integrable on the
sphere. -/
theorem integrable_ballPoissonKernel_mul {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg : Integrable g volume.toSphere) {x : EuclideanSpace ℝ (Fin n)} :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ ballPoissonKernel n x y * g y)
      volume.toSphere := by
  have hK := continuous_ballPoissonKernel_on_sphere x
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact hg.bdd_mul hK.aestronglyMeasurable (ae_of_all _ fun y ↦ hC y (mem_univ y))

/-- The Poisson integral of boundary data `g` on the unit sphere of `ℝⁿ`,

`P[g](x) = ∫_S K(x, y) g(y) dσ(y)`,

where `K` is the Poisson kernel of the unit ball and `σ` is the surface measure of the unit
sphere `S`.  For continuous `g` it tends to `g z` at each boundary point `z`
(`TauCeti.tendsto_ballPoissonIntegral`). -/
def ballPoissonIntegral (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ballPoissonKernel n x y * g y ∂volume.toSphere

/-- The defining formula for the Poisson integral of the ball. -/
theorem ballPoissonIntegral_def (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ballPoissonIntegral g x =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ballPoissonKernel n x y * g y
        ∂volume.toSphere := by
  rw [ballPoissonIntegral]

/-- The Poisson integral of non-integrable boundary data is the junk value zero.  On the sphere
the kernel vanishes; off the sphere the kernel is continuous and nowhere zero, so the integrand is
not integrable either. -/
@[simp]
theorem ballPoissonIntegral_eq_zero_of_not_integrable
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : ¬Integrable g volume.toSphere)
    (x : EuclideanSpace ℝ (Fin n)) : ballPoissonIntegral g x = 0 := by
  by_cases hx : ‖x‖ = 1
  · simp [ballPoissonIntegral_def, hx]
  refine integral_undef fun hint ↦ hg ?_
  have hK := continuous_ballPoissonKernel_on_sphere x
  have hne (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ballPoissonKernel n x y ≠ 0 := by
    have hy : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
    have hn : 0 < n := pos_of_ne_euclideanSpace (norm_ne_zero_iff.mp (hy ▸ one_ne_zero))
    have hsub : x - y ≠ 0 := fun h ↦ hx (by rw [sub_eq_zero.mp h]; exact hy)
    have hx' : 1 - ‖x‖ ^ 2 ≠ 0 := fun h ↦ hx (by nlinarith [norm_nonneg x])
    have hω := volume_real_unitBall_pos n
    rw [ballPoissonKernel_def]
    have := norm_pos_iff.mpr hsub
    positivity
  have hinv : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (ballPoissonKernel n x y)⁻¹ := hK.inv₀ hne
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hinv.continuousOn
  have h := hint.bdd_mul hinv.aestronglyMeasurable (ae_of_all _ fun y ↦ hC y (mem_univ y))
  simpa only [← mul_assoc, inv_mul_cancel₀ (hne _), one_mul] using h

/-- **The Poisson integral is harmonic.**  For boundary data `g` on the unit sphere of `ℝⁿ`, the
Poisson integral `P[g]` is harmonic off the sphere, in particular throughout the open unit ball. If
`g` is not integrable, `P[g]` is the junk value zero there. -/
theorem harmonicOnNhd_ballPoissonIntegral {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} :
    HarmonicOnNhd (ballPoissonIntegral g) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
  by_cases hg : Integrable g volume.toSphere
  swap
  · have hzero : ballPoissonIntegral g = fun _ ↦ 0 :=
      funext (ballPoissonIntegral_eq_zero_of_not_integrable hg)
    rw [hzero]
    exact harmonicOnNhd_const 0
  have hU : ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ,
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (x, (y : EuclideanSpace ℝ (Fin n))) ∈
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | p.1 ≠ p.2} :=
    fun x hx y hxy ↦ hx (by
      have hxy' : x = (y : EuclideanSpace ℝ (Fin n)) := by simpa only using hxy
      rw [hxy']
      exact y.property)
  have h := harmonicOnNhd_integral_smul_of_contDiffOn hg continuous_subtypeVal
    (isOpen_ne_fun continuous_fst continuous_snd) contDiffOn_ballPoissonKernel
    isClosed_sphere.isOpen_compl hU fun y ↦
      (harmonicOnNhd_ballPoissonKernel_left (norm_eq_of_mem_sphere y)).mono
        fun x hx ↦ hU x hx y
  have hP : ballPoissonIntegral g = fun x ↦
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ballPoissonKernel n x y * g y
        ∂volume.toSphere := funext (ballPoissonIntegral_def g)
  rw [hP]
  simpa only [smul_eq_mul, mul_comm (g _)] using h

/-- The Poisson integral of zero boundary data is zero. -/
@[simp] theorem ballPoissonIntegral_zero (x : EuclideanSpace ℝ (Fin n)) :
    ballPoissonIntegral (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ 0) x = 0 := by
  simp [ballPoissonIntegral_def]

/-- The Poisson integral is additive in integrable boundary data at every pole. -/
theorem ballPoissonIntegral_add {g₁ g₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg₁ : Integrable g₁ volume.toSphere) (hg₂ : Integrable g₂ volume.toSphere)
    {x : EuclideanSpace ℝ (Fin n)} :
    ballPoissonIntegral (g₁ + g₂) x = ballPoissonIntegral g₁ x + ballPoissonIntegral g₂ x := by
  simp only [ballPoissonIntegral_def, Pi.add_apply, mul_add]
  exact integral_add (integrable_ballPoissonKernel_mul hg₁)
    (integrable_ballPoissonKernel_mul hg₂)

/-- The Poisson integral commutes with real scalar multiplication of the boundary data. -/
@[simp] theorem ballPoissonIntegral_smul (a : ℝ) (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ballPoissonIntegral (a • g) x = a • ballPoissonIntegral g x := by
  simp only [ballPoissonIntegral_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a,
    integral_const_mul]

/-- **Continuity of the Poisson integral at an interior point for `L¹` boundary data.** If
`gᵢ → g` in `L¹` of the unit sphere, then `P[gᵢ](x) → P[g](x)` at every `x`: off the sphere the
Poisson kernel `K(x, ·)` is bounded on the sphere. -/
theorem tendsto_ballPoissonIntegral_of_tendsto_lintegral {ι : Type*} {l : Filter ι}
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {g₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg : ∀ i, Integrable (g i) volume.toSphere) (hg₀ : Integrable g₀ volume.toSphere)
    (h : Tendsto (fun i ↦ ∫⁻ y, ‖g i y - g₀ y‖ₑ ∂volume.toSphere) l (𝓝 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun i ↦ ballPoissonIntegral (g i) x) l (𝓝 (ballPoissonIntegral g₀ x)) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_ballPoissonKernel_on_sphere x).continuousOn
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal C * ∫⁻ y, ‖g i y - g₀ y‖ₑ ∂volume.toSphere) l
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr ENNReal.ofReal_ne_top)
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) fun i ↦ ?_
  rw [eDist_eq_eNorm_sub, ballPoissonIntegral_def, ballPoissonIntegral_def,
    ← integral_sub (integrable_ballPoissonKernel_mul (hg i))
      (integrable_ballPoissonKernel_mul hg₀)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y ↦ ?_
  rw [← mul_sub, eNorm_mul]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC y (mem_univ y))

/-- **Dominated convergence for the Poisson integral.** If the boundary data converge almost
everywhere on the unit sphere and are dominated there by an integrable function, then
`P[gᵢ](x) → P[g](x)` at every `x`: the Poisson kernel `K(x, ·)` is bounded on the sphere. This
covers monotone approximation of upper semicontinuous boundary data by continuous ones. -/
theorem tendsto_ballPoissonIntegral_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {g : ι → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {g₀ bound : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (g i) volume.toSphere)
    (hbound : ∀ᶠ i in l, ∀ᵐ y ∂volume.toSphere, ‖g i y‖ ≤ bound y)
    (hint : Integrable bound volume.toSphere)
    (hlim : ∀ᵐ y ∂volume.toSphere, Tendsto (fun i ↦ g i y) l (𝓝 (g₀ y)))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun i ↦ ballPoissonIntegral (g i) x) l (𝓝 (ballPoissonIntegral g₀ x)) := by
  simp only [ballPoissonIntegral_def]
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_ballPoissonKernel_on_sphere x).continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ C * bound y) ?_ ?_
    (hint.const_mul C) ?_
  · filter_upwards [hmeas] with i hi
    exact (continuous_ballPoissonKernel_on_sphere _).aestronglyMeasurable.mul hi
  · filter_upwards [hbound] with i hi
    filter_upwards [hi] with y hy
    rw [norm_mul]
    exact mul_le_mul (hC y (mem_univ y)) hy (norm_nonneg _)
      ((norm_nonneg _).trans (hC y (mem_univ y)))
  · filter_upwards [hlim] with y hy
    exact hy.const_mul _

/-- For `n ≠ 0`, the Poisson integral preserves constant boundary data at every point of the open
unit ball. -/
@[simp] theorem ballPoissonIntegral_const (hn : n ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < 1) (a : ℝ) :
    ballPoissonIntegral (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ a) x = a := by
  rw [ballPoissonIntegral_def, integral_mul_const, integral_ballPoissonKernel hn hx, one_mul]

/-- At the centre of the unit ball the Poisson kernel is constant on the sphere, so the Poisson
integral there is the average of the boundary data over the unit sphere. For `n = 0` the sphere is
empty and both sides are `0`. -/
@[simp low]
theorem ballPoissonIntegral_apply_zero (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ballPoissonIntegral g 0 = ⨍ y, g y ∂volume.toSphere := by
  have hK (y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ballPoissonKernel n 0 y =
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
    simp [ballPoissonKernel_def, norm_eq_of_mem_sphere y]
  rw [ballPoissonIntegral_def, average_eq, smul_eq_mul, volume.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin]
  simp only [hK, integral_const_mul]

/-- In the open unit ball, for `n ≠ 0` and integrable boundary data, subtracting a constant from the
Poisson integral subtracts it from the boundary data under the kernel. -/
theorem ballPoissonIntegral_sub_const (hn : n ≠ 0)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Integrable g volume.toSphere)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) (a : ℝ) :
    ballPoissonIntegral g x - a =
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ballPoissonKernel n x y * (g y - a)
        ∂volume.toSphere := by
  conv_lhs => rw [← ballPoissonIntegral_const hn hx a]
  simp only [ballPoissonIntegral_def, mul_sub]
  exact (integral_sub (integrable_ballPoissonKernel_mul hg)
    (integrable_ballPoissonKernel_mul (integrable_const a))).symm

/-- The Poisson integral preserves almost-everywhere order between integrable boundary data in
the open unit ball. -/
theorem ballPoissonIntegral_mono_ae {g₁ g₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg₁ : Integrable g₁ volume.toSphere) (hg₂ : Integrable g₂ volume.toSphere)
    (hle : g₁ ≤ᵐ[volume.toSphere] g₂) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    ballPoissonIntegral g₁ x ≤ ballPoissonIntegral g₂ x :=
  integral_mono_ae (integrable_ballPoissonKernel_mul hg₁)
    (integrable_ballPoissonKernel_mul hg₂) (hle.mono fun y hy ↦
      mul_le_mul_of_nonneg_left hy (ballPoissonKernel_pos_on_sphere x hx y).le)

/-- The Poisson integral preserves order between integrable boundary data in the open unit
ball. -/
theorem ballPoissonIntegral_mono {g₁ g₂ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg₁ : Integrable g₁ volume.toSphere) (hg₂ : Integrable g₂ volume.toSphere)
    (hle : g₁ ≤ g₂) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    ballPoissonIntegral g₁ x ≤ ballPoissonIntegral g₂ x :=
  ballPoissonIntegral_mono_ae hg₁ hg₂ (ae_of_all _ hle) hx

/-- Nonnegative boundary data have a nonnegative Poisson integral in the open unit ball. -/
theorem ballPoissonIntegral_nonneg {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg : 0 ≤ g) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    0 ≤ ballPoissonIntegral g x :=
  integral_nonneg fun y ↦ mul_nonneg (ballPoissonKernel_pos_on_sphere x hx y).le (hg y)

/-- **Maximum principle.** For `n ≠ 0`, the Poisson integral of boundary data bounded by `C` in
absolute value almost everywhere on the sphere is bounded by `C` in absolute value in the open unit
ball. -/
theorem abs_ballPoissonIntegral_le (hn : n ≠ 0)
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} {C : ℝ}
    (hC : ∀ᵐ y ∂volume.toSphere, |g y| ≤ C) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    |ballPoissonIntegral g x| ≤ C := by
  rw [← ballPoissonIntegral_const hn hx C, ballPoissonIntegral_def, ballPoissonIntegral_def,
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    (integrable_ballPoissonKernel_mul (integrable_const C)) (hC.mono fun y hy ↦ ?_)
  have hK := ballPoissonKernel_pos_on_sphere x hx y
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hK]
  gcongr

/-- The pointwise estimate behind boundary recovery: where the data are `ε`-close to `g z`, the
integrand is at most `ε` times the kernel; elsewhere, at distance at least `δ` from `z`, the
far-field kernel bound and a global bound `C` on the data apply. -/
private theorem abs_ballPoissonKernel_mul_sub_le {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {C ε δ : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hx : ‖x‖ < 1)
    (hxz : dist x z ≤ δ / 2) (hC : |g y - g z| ≤ C)
    (hnear : dist y z < δ → |g y - g z| < ε) :
    |ballPoissonKernel n x y * (g y - g z)| ≤
      ε * ballPoissonKernel n x y +
        (1 - ‖x‖ ^ 2) /
          ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (δ / 2) ^ n) * C := by
  have hK : 0 ≤ ballPoissonKernel n x y := (ballPoissonKernel_pos_on_sphere x hx y).le
  have hB : 0 ≤ (1 - ‖x‖ ^ 2) /
      ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (δ / 2) ^ n) :=
    div_nonneg (by nlinarith [norm_nonneg x])
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg) (by positivity))
  rw [abs_mul, abs_of_nonneg hK]
  by_cases hyz : dist y z < δ
  · rw [mul_comm ε]
    exact (mul_le_mul_of_nonneg_left (hnear hyz).le hK).trans
      (le_add_of_nonneg_right (mul_nonneg hB ((abs_nonneg _).trans hC)))
  · have hKle := ballPoissonKernel_le_of_dist_le_half_of_le_dist hδ hx.le hxz
      (y := y) (by rw [← Subtype.dist_eq]; exact not_lt.mp hyz)
    exact (mul_le_mul hKle hC (abs_nonneg _) hB).trans
      (le_add_of_nonneg_left (mul_nonneg hε hK))

/-- **The Poisson integral attains continuous boundary values.**  For continuous data `g` on the
unit sphere of `ℝⁿ` and a point `z` of the sphere, the Poisson integral `P[g](x)` tends to `g z`
as `x` tends to `z` through the open unit ball. -/
theorem tendsto_ballPoissonIntegral {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hg : Continuous g) (z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Tendsto (ballPoissonIntegral g) (𝓝[ball 0 1] (z : EuclideanSpace ℝ (Fin n)))
      (𝓝 (g z)) := by
  have hn : n ≠ 0 := by
    rintro rfl
    have hz := norm_eq_of_mem_sphere z
    simp [Subsingleton.elim (z : EuclideanSpace ℝ (Fin 0)) 0] at hz
  have hgi : Integrable g volume.toSphere :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  -- Compactness of the sphere gives a global bound and uniform continuity of `g`.
  obtain ⟨C, hC⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (hg.sub continuous_const).continuousOn
  have hgunif := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := hgunif (ε / 2) (half_pos hε)
  -- The far-field contribution `B x * C * σ(S)` tends to zero at the boundary point `z`.
  set σ := volume.toSphere.real (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 - ‖x‖ ^ 2) /
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (δ / 2) ^ n)
  have hBlim : Tendsto (fun x ↦ B x * C * σ) (𝓝[ball 0 1] (z : EuclideanSpace ℝ (Fin n)))
      (𝓝 0) := by
    have hcont : Continuous (fun x ↦ B x * C * σ) := by
      dsimp [B]
      fun_prop
    have hBz : B z * C * σ = 0 := by simp [B, norm_eq_of_mem_sphere z]
    simpa only [hBz] using (hcont.tendsto (z : EuclideanSpace ℝ (Fin n))).mono_left
      nhdsWithin_le_nhds
  have hsmall : ∀ᶠ x in 𝓝[ball 0 1] (z : EuclideanSpace ℝ (Fin n)), B x * C * σ < ε / 2 :=
    hBlim.eventually_lt_const (half_pos hε)
  have hnear : ∀ᶠ x in 𝓝[ball 0 1] (z : EuclideanSpace ℝ (Fin n)),
      dist x (z : EuclideanSpace ℝ (Fin n)) ≤ δ / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds _ (half_pos hδ))
  filter_upwards [self_mem_nhdsWithin, hsmall, hnear] with x hx hxsmall hxnear
  rw [mem_ball_zero_iff] at hx
  have hKi := integrableOn_univ.mp (integrableOn_ballPoissonKernel x univ)
  -- Positivity and mass one turn the pointwise majorant into the required integral estimate.
  rw [Real.dist_eq, ballPoissonIntegral_sub_const hn hgi hx]
  calc |∫ y, ballPoissonKernel n x y * (g y - g z) ∂volume.toSphere|
      ≤ ∫ y, |ballPoissonKernel n x y * (g y - g z)| ∂volume.toSphere :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, (ε / 2 * ballPoissonKernel n x y + B x * C) ∂volume.toSphere :=
        integral_mono (integrable_ballPoissonKernel_mul (hgi.sub (integrable_const _))).abs
          ((hKi.const_mul _).add (integrable_const _)) fun y ↦
          abs_ballPoissonKernel_mul_sub_le hδ (half_pos hε).le hx hxnear (by simpa using hC y)
            fun hyz ↦ by simpa [Real.dist_eq] using hδg hyz
    _ = ε / 2 + B x * C * σ := by
        rw [integral_add (hKi.const_mul _) (integrable_const _), integral_const_mul,
          integral_ballPoissonKernel hn hx, integral_const, smul_eq_mul]
        ring
    _ < ε := by linarith

/-- **The Dirichlet problem on the unit ball.**  For continuous data `g` on the unit sphere of
`ℝⁿ` there is a function harmonic in the open unit ball, continuous on the closed ball, and equal
to `g` on the sphere: the Poisson integral of `g` inside the ball, extended by `g` on the sphere.
For `n ≠ 0`, uniqueness on the closed ball is the maximum principle
`TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier`. -/
theorem exists_harmonicOnNhd_ball_continuousOn_closedBall_eq
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hg : Continuous g) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, HarmonicOnNhd u (ball 0 1) ∧
      ContinuousOn u (closedBall 0 1) ∧
        (∀ z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u z = g z) ∧
          EqOn u (ballPoissonIntegral g) (ball 0 1) := by
  classical
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 then g ⟨x, hx⟩ else ballPoissonIntegral g x
  have hball : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, x ∉ sphere 0 1 := fun x hx hs ↦
    (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hs)
  have hu : EqOn u (ballPoissonIntegral g) (ball 0 1) := fun x hx ↦ dite_eq_right (hball x hx)
  have hP : HarmonicOnNhd (ballPoissonIntegral g) (ball 0 1) :=
    harmonicOnNhd_ballPoissonIntegral.mono hball
  have huP : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, u =ᶠ[𝓝 x] ballPoissonIntegral g :=
    fun x hx ↦ Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) hu
  refine ⟨u, fun x hx ↦ (harmonicAt_congr_nhds (huP x hx)).2 (hP x hx), ?_,
    fun z ↦ dite_eq_left z.property, hu⟩
  rw [← ball_union_sphere]
  intro x hx
  rcases hx with hx | hx
  · exact ((hP x hx).1.continuousAt.congr (huP x hx).symm).continuousWithinAt
  · -- At a boundary point, approach from inside the ball and along the sphere separately.
    have hux : u x = g ⟨x, hx⟩ := dite_eq_left hx
    refine continuousWithinAt_union.2 ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, hux]
      exact (tendsto_ballPoissonIntegral hg ⟨x, hx⟩).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hu hy).symm)
    · have hres : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).domRestrict u = g :=
        funext fun z ↦ dite_eq_left z.property
      exact (continuousOn_iff_continuous_domRestrict.2 (hres ▸ hg)) x hx

/-- **Poisson representation of harmonic functions on the unit ball.**  A function continuous on
the closed unit ball of `ℝⁿ`, `n ≠ 0`, and harmonic in the open ball is the Poisson integral of its
boundary values there. -/
theorem eqOn_ballPoissonIntegral_of_harmonicOnNhd (hn : n ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hc : ContinuousOn u (closedBall 0 1))
    (hu : HarmonicOnNhd u (ball 0 1)) :
    EqOn u (ballPoissonIntegral fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ u y)
      (ball 0 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨v, hv, hvc, hvu, hvP⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eq
    (hc.comp_continuous continuous_subtypeVal fun y ↦ sphere_subset_closedBall y.property)
  -- By the maximum principle, `u` agrees with the Poisson solution `v` of its boundary values.
  have huv := eqOn_of_harmonicOnNhd_of_eqOn_frontier (isCompact_closedBall 0 1) hc hvc
    (by rwa [interior_closedBall _ one_ne_zero]) (by rwa [interior_closedBall _ one_ne_zero])
    fun x hx ↦ by
      rw [frontier_closedBall _ one_ne_zero] at hx
      exact (hvu ⟨x, hx⟩).symm
  exact fun x hx ↦ (huv (ball_subset_closedBall hx)).trans (hvP hx)

section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Dirichlet problem on a ball.**  In a finite-dimensional real inner product space, for
data `g` continuous on the sphere `sphere c r`, there is a function harmonic in the open ball
`ball c r`, continuous on the closed ball, and equal to `g` on the sphere.  For `0 < r` it is the
unit-ball solution `TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq`, transported
along an isometry of `E` with `ℝⁿ` and the homothety `y ↦ c + r • y`; for `r ≤ 0` the open ball
is empty and the closed ball is contained in the sphere, so `g` itself is a solution. -/
theorem exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere {c : E} {r : ℝ}
    {g : E → ℝ} (hg : ContinuousOn g (sphere c r)) :
    ∃ u : E → ℝ, HarmonicOnNhd u (ball c r) ∧ ContinuousOn u (closedBall c r) ∧
      EqOn u g (sphere c r) := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨g, fun x hx ↦ absurd hx (by simp [ball_eq_empty.2 hr]), hg.mono fun x hx ↦ ?_,
      eqOn_refl g _⟩
    exact mem_sphere.2 (le_antisymm (mem_closedBall.1 hx) (hr.trans dist_nonneg))
  let e := (stdOrthonormalBasis ℝ E).repr
  -- `φ` maps the unit sphere of `ℝⁿ` onto `sphere c r`, and `ψ` is its inverse.
  let φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → E := fun y ↦ c + r • e.symm y
  let ψ : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun x ↦ e (r⁻¹ • (x - c))
  have hφψ : ∀ x, φ (ψ x) = x := fun x ↦ by simp [φ, ψ, smul_smul, hr.ne']
  have hnorm : ∀ x, ‖ψ x‖ = r⁻¹ * dist x c := fun x ↦ by
    simp only [ψ, LinearIsometryEquiv.norm_map, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hr, dist_eq_norm]
  have hφs : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
      φ y ∈ sphere c r := fun y ↦ by
    simp [φ, norm_smul, abs_of_pos hr, norm_eq_of_mem_sphere y]
  have hφc : Continuous φ := continuous_const.add (continuous_const.smul e.symm.continuous)
  have hgφ : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ↦
      g (φ y) := hg.comp_continuous (hφc.comp continuous_subtypeVal) hφs
  obtain ⟨u₀, hu₀, hu₀c, hu₀g, -⟩ :=
    exists_harmonicOnNhd_ball_continuousOn_closedBall_eq hgφ
  have hψc : Continuous ψ :=
    e.continuous.comp (continuous_const.smul (continuous_id.sub continuous_const))
  refine ⟨u₀ ∘ ψ, ?_, hu₀c.comp hψc.continuousOn fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h := (harmonicOnNhd_comp_inv_smul_sub_ball_iff e c hr 1).2 hu₀
    rwa [mul_one] at h
  · rw [mem_closedBall_zero_iff, hnorm]
    exact inv_mul_le_one_of_le₀ (mem_closedBall.1 hx) hr.le
  · have hψs : ψ x ∈ sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 := by
      rw [mem_sphere_zero_iff_norm, hnorm, mem_sphere.1 hx, inv_mul_cancel₀ hr.ne']
    simpa [hφψ] using hu₀g ⟨ψ x, hψs⟩

end Ball

end TauCeti

end

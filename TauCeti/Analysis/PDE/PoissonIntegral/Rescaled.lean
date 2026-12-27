/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Basic

/-!
# The Poisson integral of a Euclidean ball of any centre and radius

For a ball `B(c, R)` of `ℝⁿ`, `0 < R`, and boundary data `g`, the **Poisson integral**

`P_{c,R}[g](x) = ∫_S K(R⁻¹ • (x - c), θ) g(c + R • θ) dσ(θ)`

is the Poisson integral `TauCeti.ballPoissonIntegral` of the unit ball, read in the coordinates
`x ↦ R⁻¹ • (x - c)`. Here `K = TauCeti.ballPoissonKernel` and `σ = volume.toSphere` is the surface
measure of the unit sphere `S`, which parametrizes `sphere c R` by `θ ↦ c + R • θ`; this is the
parametrization in which Tau Ceti states sphere means, as in
`InnerProductSpace.HarmonicOnNhd.integral_toSphere_eq`. In the variable `y = c + R • θ` the kernel
against `σ` is `R ^ (n - 2) (R² - ‖x - c‖²) / (n ωₙ ‖x - y‖ⁿ)`, where `ωₙ` is the volume of the
unit ball (`TauCeti.rescaledBallPoissonIntegral_eq_integral`): the classical kernel
`(R² - ‖x - c‖²) / (n ωₙ R ‖x - y‖ⁿ)` against the surface measure of `sphere c R`, times the
Jacobian `R ^ (n - 1)` of `θ ↦ c + R • θ`.

The boundary data are a function on the whole space, of which only the values on `sphere c R`
enter (`TauCeti.rescaledBallPoissonIntegral_congr`), and they need only be integrable on the
sphere, not continuous. This is the generality in which the Poisson integral represents the
harmonic part of a subharmonic function on a ball, whose boundary values are merely integrable.

The properties of the unit-ball Poisson integral transfer along the rescaling: `P_{c,R}[g]` is
harmonic off the sphere, positive, linear and preserves constants in the ball, is continuous in
the boundary data for `L¹` and for dominated pointwise convergence, attains continuous boundary
values, and represents every function harmonic in the ball and continuous on its closure.

## Main declarations

* `TauCeti.rescaledBallPoissonIntegral`: the Poisson integral of the ball `ball c R`.
* `TauCeti.ballPoissonKernel_inv_smul_sub`: the Poisson kernel of the unit ball in the
  coordinates of `ball c R`.
* `TauCeti.rescaledBallPoissonIntegral_eq_integral`: the kernel formula against `σ`.
* `TauCeti.harmonicOnNhd_rescaledBallPoissonIntegral`: the Poisson integral is harmonic off the
  sphere.
* `TauCeti.rescaledBallPoissonIntegral_const`, `TauCeti.rescaledBallPoissonIntegral_add`,
  `TauCeti.rescaledBallPoissonIntegral_smul`, `TauCeti.rescaledBallPoissonIntegral_mono`,
  `TauCeti.rescaledBallPoissonIntegral_mono_ae`: it is a positive linear operator preserving
  constants.
* `TauCeti.tendsto_rescaledBallPoissonIntegral_of_tendsto_lintegral`,
  `TauCeti.tendsto_rescaledBallPoissonIntegral_of_dominated`: continuity in the boundary data.
* `TauCeti.tendsto_rescaledBallPoissonIntegral`: the Poisson integral of continuous boundary data
  attains the boundary values.
* `TauCeti.eqOn_rescaledBallPoissonIntegral_of_harmonicOnNhd`: the Poisson representation of a
  function harmonic in `ball c R` and continuous on `closedBall c R`.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.4, Theorem 15.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 2.5, Theorem 2.6.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter

open scoped Topology

variable {n : ℕ}

/-- The Poisson integral of the ball `ball c R` of `ℝⁿ`,

`P_{c,R}[g](x) = ∫_S K(R⁻¹ • (x - c), θ) g(c + R • θ) dσ(θ)`,

the unit-ball Poisson integral `TauCeti.ballPoissonIntegral` of the data `θ ↦ g (c + R • θ)`
evaluated at `R⁻¹ • (x - c)`. For `0 ≤ R`, only the values of `g` on `sphere c R` matter
(`TauCeti.rescaledBallPoissonIntegral_congr`). For `0 < R` the kernel is
`R ^ (n - 2) (R² - ‖x - c‖²) / (n ωₙ ‖x - (c + R • θ)‖ⁿ)`
(`TauCeti.rescaledBallPoissonIntegral_eq_integral`). -/
def rescaledBallPoissonIntegral (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ballPoissonIntegral (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)))
    (R⁻¹ • (x - c))

/-- The Poisson integral of `ball c R` is the unit-ball Poisson integral in the coordinates
`x ↦ R⁻¹ • (x - c)`. -/
theorem rescaledBallPoissonIntegral_def (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBallPoissonIntegral c R g x =
      ballPoissonIntegral
        (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)))
        (R⁻¹ • (x - c)) := by
  rw [rescaledBallPoissonIntegral]

/-- On the unit ball the Poisson integral is `TauCeti.ballPoissonIntegral`. -/
@[simp]
theorem rescaledBallPoissonIntegral_zero_one (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    rescaledBallPoissonIntegral 0 1 g =
      ballPoissonIntegral fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g θ := by
  ext x
  simp [rescaledBallPoissonIntegral_def]

/-- The Poisson integral of `ball c R` depends only on the values of the data on
`sphere c R`. -/
theorem rescaledBallPoissonIntegral_congr {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (h : EqOn g₁ g₂ (sphere c R)) :
    rescaledBallPoissonIntegral c R g₁ = rescaledBallPoissonIntegral c R g₂ := by
  ext x
  simp only [rescaledBallPoissonIntegral_def]
  congr 1
  ext θ
  exact h (add_smul_mem_sphere_one hR θ.property)

/-- **The Poisson kernel of the unit ball in the coordinates of `ball c R`.** For `0 < R`,

`K(R⁻¹ • (x - c), R⁻¹ • (y - c)) = R ^ (n - 2) (R² - ‖x - c‖²) / (n ωₙ ‖x - y‖ⁿ)`,

where `ωₙ` is the volume of the unit ball. For `y` on `sphere c R` this is the Poisson kernel of
`ball c R` against the surface measure of the unit sphere. -/
theorem ballPoissonKernel_inv_smul_sub {R : ℝ} (hR : 0 < R) (c x y : EuclideanSpace ℝ (Fin n)) :
    ballPoissonKernel n (R⁻¹ • (x - c)) (R⁻¹ • (y - c)) =
      R ^ ((n : ℤ) - 2) * (R ^ 2 - ‖x - c‖ ^ 2) /
        ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * ‖x - y‖ ^ n) := by
  have hsub : R⁻¹ • (x - c) - R⁻¹ • (y - c) = R⁻¹ • (x - y) := by
    rw [← smul_sub, sub_sub_sub_cancel_right]
  rw [ballPoissonKernel_def, hsub, norm_inv_smul_of_nonneg hR.le,
    norm_inv_smul_of_nonneg hR.le, zpow_sub₀ hR.ne', zpow_natCast]
  simp only [div_pow]
  field_simp

/-- **The Poisson kernel formula on `ball c R`.** For `0 < R`, the Poisson integral of `ball c R`
integrates `g (c + R • θ)` over the unit sphere against the kernel
`R ^ (n - 2) (R² - ‖x - c‖²) / (n ωₙ ‖x - (c + R • θ)‖ⁿ)`. -/
theorem rescaledBallPoissonIntegral_eq_integral {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBallPoissonIntegral c R g x =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        R ^ ((n : ℤ) - 2) * (R ^ 2 - ‖x - c‖ ^ 2) /
          ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
            ‖x - (c + R • (θ : EuclideanSpace ℝ (Fin n)))‖ ^ n) * g (c + R • (θ : _))
        ∂volume.toSphere := by
  rw [rescaledBallPoissonIntegral_def, ballPoissonIntegral_def]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  have hθ : R⁻¹ • (c + R • (θ : EuclideanSpace ℝ (Fin n)) - c) = θ := by
    rw [add_sub_cancel_left, inv_smul_smul₀ hR.ne']
  simp only
  rw [← ballPoissonKernel_inv_smul_sub hR, hθ]

/-- The Poisson integral of `ball c R` with data that are not integrable on the sphere is the junk
value zero. -/
@[simp]
theorem rescaledBallPoissonIntegral_eq_zero_of_not_integrable {c : EuclideanSpace ℝ (Fin n)}
    {R : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ¬Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)))
      volume.toSphere)
    (x : EuclideanSpace ℝ (Fin n)) : rescaledBallPoissonIntegral c R g x = 0 := by
  rw [rescaledBallPoissonIntegral_def, ballPoissonIntegral_eq_zero_of_not_integrable hg]

/-- **The Poisson integral of `ball c R` is harmonic** off the sphere `sphere c R`, for `0 ≤ R`;
in particular it is harmonic throughout the open ball. -/
theorem harmonicOnNhd_rescaledBallPoissonIntegral (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 ≤ R) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    HarmonicOnNhd (rescaledBallPoissonIntegral c R g) (sphere c R)ᶜ := by
  rcases hR.eq_or_lt with rfl | hR
  · -- For `R = 0` the rescaling is the constant map to `0`.
    have hconst : rescaledBallPoissonIntegral c 0 g = fun _ ↦
        ballPoissonIntegral (fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g c) 0 := by
      ext x
      simp [rescaledBallPoissonIntegral_def]
    rw [hconst]
    exact harmonicOnNhd_const _
  have h := (harmonicOnNhd_comp_const_add_smul_iff (-(R⁻¹ • c)) (inv_ne_zero hR.ne')
    (f := ballPoissonIntegral
      (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _))))
    (s := (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ)).2 harmonicOnNhd_ballPoissonIntegral
  have hfun : (fun x ↦ ballPoissonIntegral
      (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)))
        (-(R⁻¹ • c) + R⁻¹ • x)) = rescaledBallPoissonIntegral c R g := by
    ext x
    rw [rescaledBallPoissonIntegral_def, smul_sub, neg_add_eq_sub]
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ -(R⁻¹ • c) + R⁻¹ • x) ⁻¹'
      (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ = (sphere c R)ᶜ := by
    ext x
    rw [mem_preimage, mem_compl_iff, mem_compl_iff, neg_add_eq_sub, ← smul_sub,
      inv_smul_sub_mem_sphere_zero_iff hR, mul_one]
  rwa [hfun, hpre] at h

/-- The Poisson integral of `ball c R` of zero data is zero. -/
@[simp]
theorem rescaledBallPoissonIntegral_zero (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : rescaledBallPoissonIntegral c R 0 x = 0 := by
  simp [rescaledBallPoissonIntegral_def]

/-- The Poisson integral of `ball c R` is additive in data integrable on the sphere. -/
theorem rescaledBallPoissonIntegral_add {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₁ (c + R • (θ : _)))
      volume.toSphere)
    (hg₂ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₂ (c + R • (θ : _)))
      volume.toSphere) (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBallPoissonIntegral c R (g₁ + g₂) x =
      rescaledBallPoissonIntegral c R g₁ x + rescaledBallPoissonIntegral c R g₂ x := by
  simp only [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_add hg₁ hg₂

/-- The Poisson integral of `ball c R` commutes with real scalar multiplication of the data. -/
@[simp]
theorem rescaledBallPoissonIntegral_smul (c : EuclideanSpace ℝ (Fin n)) (R a : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBallPoissonIntegral c R (a • g) x = a • rescaledBallPoissonIntegral c R g x := by
  simp only [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_smul a _ _

/-- The Poisson integral of `ball c R` preserves constant data at every point of the open ball,
`n ≠ 0`. -/
@[simp]
theorem rescaledBallPoissonIntegral_const (hn : n ≠ 0) {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hx : x ∈ ball c R) (a : ℝ) :
    rescaledBallPoissonIntegral c R (fun _ ↦ a) x = a := by
  rw [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_const hn (mem_ball_zero_iff.1 (inv_smul_sub_mem_ball_zero_one hx)) a

/-- The Poisson integral of `ball c R` preserves almost-everywhere order on the sphere between
data integrable there, at every point of the open ball. The sphere is parametrized by
`θ ↦ c + R • θ`, as in the definition. -/
theorem rescaledBallPoissonIntegral_mono_ae {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₁ (c + R • (θ : _)))
      volume.toSphere)
    (hg₂ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₂ (c + R • (θ : _)))
      volume.toSphere)
    (hle : ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere,
      g₁ (c + R • (θ : _)) ≤ g₂ (c + R • (θ : _)))
    (hx : x ∈ ball c R) :
    rescaledBallPoissonIntegral c R g₁ x ≤ rescaledBallPoissonIntegral c R g₂ x := by
  simp only [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_mono_ae hg₁ hg₂ hle
    (mem_ball_zero_iff.1 (inv_smul_sub_mem_ball_zero_one hx))

/-- The Poisson integral of `ball c R` preserves order between data integrable on the sphere, at
every point of the open ball. -/
theorem rescaledBallPoissonIntegral_mono {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₁ (c + R • (θ : _)))
      volume.toSphere)
    (hg₂ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₂ (c + R • (θ : _)))
      volume.toSphere)
    (hle : ∀ y ∈ sphere c R, g₁ y ≤ g₂ y) (hx : x ∈ ball c R) :
    rescaledBallPoissonIntegral c R g₁ x ≤ rescaledBallPoissonIntegral c R g₂ x :=
  rescaledBallPoissonIntegral_mono_ae hg₁ hg₂
    (ae_of_all _ fun θ ↦ hle _ (add_smul_mem_sphere_one (pos_of_mem_ball hx).le θ.property)) hx

/-- Data nonnegative on `sphere c R` have a nonnegative Poisson integral in `ball c R`. -/
theorem rescaledBallPoissonIntegral_nonneg {c x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ y ∈ sphere c R, 0 ≤ g y) (hx : x ∈ ball c R) :
    0 ≤ rescaledBallPoissonIntegral c R g x := by
  have hR : 0 < R := pos_of_mem_ball hx
  rw [rescaledBallPoissonIntegral_def]
  exact ballPoissonIntegral_nonneg (fun θ ↦ hg _ (add_smul_mem_sphere_one hR.le θ.property))
    (mem_ball_zero_iff.1 (inv_smul_sub_mem_ball_zero_one hx))

/-- **Continuity of the Poisson integral of `ball c R` in the data, for `L¹` convergence on the
sphere.** If `θ ↦ gᵢ (c + R • θ)` tends to `θ ↦ g (c + R • θ)` in `L¹` of the unit sphere, then
`P_{c,R}[gᵢ](x) → P_{c,R}[g](x)` at every `x`. -/
theorem tendsto_rescaledBallPoissonIntegral_of_tendsto_lintegral {ι : Type*} {l : Filter ι}
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {g₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i, Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g i (c + R • (θ : _))) volume.toSphere)
    (hg₀ : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g₀ (c + R • (θ : _)))
      volume.toSphere)
    (h : Tendsto (fun i ↦ ∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖g i (c + R • (θ : _)) - g₀ (c + R • (θ : _))‖ₑ ∂volume.toSphere) l (𝓝 0))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun i ↦ rescaledBallPoissonIntegral c R (g i) x) l
      (𝓝 (rescaledBallPoissonIntegral c R g₀ x)) := by
  simp only [rescaledBallPoissonIntegral_def]
  exact tendsto_ballPoissonIntegral_of_tendsto_lintegral hg hg₀ h _

/-- **Dominated convergence for the Poisson integral of `ball c R`.** If the data converge almost
everywhere on the sphere, parametrized by `θ ↦ c + R • θ`, and are dominated there by an
integrable function, then `P_{c,R}[gᵢ](x) → P_{c,R}[g](x)` at every `x`. This covers monotone
approximation of the boundary values of an upper semicontinuous function by continuous ones. -/
theorem tendsto_rescaledBallPoissonIntegral_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g : ι → EuclideanSpace ℝ (Fin n) → ℝ} {g₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {bound : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      g i (c + R • (θ : _))) volume.toSphere)
    (hbound : ∀ᶠ i in l, ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere,
      ‖g i (c + R • (θ : _))‖ ≤ bound θ)
    (hint : Integrable bound volume.toSphere)
    (hlim : ∀ᵐ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∂volume.toSphere,
      Tendsto (fun i ↦ g i (c + R • (θ : _))) l (𝓝 (g₀ (c + R • (θ : _)))))
    (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun i ↦ rescaledBallPoissonIntegral c R (g i) x) l
      (𝓝 (rescaledBallPoissonIntegral c R g₀ x)) := by
  simp only [rescaledBallPoissonIntegral_def]
  exact tendsto_ballPoissonIntegral_of_dominated hmeas hbound hint hlim _

/-- **The Poisson integral of `ball c R` attains continuous boundary values.** For data `g`
continuous on `sphere c R` and a point `z` of the sphere, `P_{c,R}[g](x)` tends to `g z` as `x`
tends to `z` through the open ball. -/
theorem tendsto_rescaledBallPoissonIntegral {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (sphere c R))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ sphere c R) :
    Tendsto (rescaledBallPoissonIntegral c R g) (𝓝[ball c R] z) (𝓝 (g z)) := by
  rcases le_or_gt R 0 with hR | hR
  · -- For `R ≤ 0` the ball is empty, so the filter is trivial.
    rw [ball_eq_empty.2 hR, nhdsWithin_empty]
    exact tendsto_bot
  have hg' : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ g (c + R • (θ : _)) :=
    hg.comp_continuous (by fun_prop) fun θ ↦ add_smul_mem_sphere_one hR.le θ.property
  have hz' : R⁻¹ • (z - c) ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    (inv_smul_sub_mem_sphere_zero_iff hR).2 (by rwa [mul_one])
  have h := tendsto_ballPoissonIntegral hg' ⟨_, hz'⟩
  have hgz : g (c + R • R⁻¹ • (z - c)) = g z := by
    rw [smul_inv_smul₀ hR.ne', add_sub_cancel]
  rw [Subtype.coe_mk, hgz] at h
  -- The rescaling `x ↦ R⁻¹ • (x - c)` maps `ball c R` into the unit ball and `z` to the
  -- boundary point `R⁻¹ • (z - c)`.
  have hA : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ R⁻¹ • (x - c)) (𝓝[ball c R] z)
      (𝓝[ball 0 1] (R⁻¹ • (z - c))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n)
      ↦ R⁻¹ • (x - c)).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact inv_smul_sub_mem_ball_zero_one hx
  simpa only [Function.comp_def, ← rescaledBallPoissonIntegral_def] using h.comp hA

/-- **Poisson representation of harmonic functions on `ball c R`.** For `n ≠ 0`, a function
harmonic in `ball c R` and continuous on `closedBall c R` is the Poisson integral of its values on
`sphere c R` throughout the open ball. -/
theorem eqOn_rescaledBallPoissonIntegral_of_harmonicOnNhd (hn : n ≠ 0)
    {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : ContinuousOn u (closedBall c R)) (hu : HarmonicOnNhd u (ball c R)) :
    EqOn u (rescaledBallPoissonIntegral c R u) (ball c R) := by
  rcases le_or_gt R 0 with hR | hR
  · -- For `R ≤ 0` the ball is empty.
    rw [ball_eq_empty.2 hR]
    exact eqOn_empty _ _
  -- The rescaled function `v y = u (c + R • y)` is harmonic in the unit ball and continuous on
  -- its closure, so it is the unit-ball Poisson integral of its boundary values.
  have hvc : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ u (c + R • y)) (closedBall 0 1) :=
    hc.comp (by fun_prop) fun y hy ↦ by
      simpa only [mul_one] using add_smul_mem_closedBall (c := c) hR.le hy
  have hv := eqOn_ballPoissonIntegral_of_harmonicOnNhd hn hvc
    ((harmonicOnNhd_comp_const_add_smul_ball_iff c hR).2 hu)
  intro x hx
  have h := hv (inv_smul_sub_mem_ball_zero_one hx)
  dsimp only at h
  rw [smul_inv_smul₀ hR.ne', add_sub_cancel] at h
  rw [h, rescaledBallPoissonIntegral_def]

end TauCeti

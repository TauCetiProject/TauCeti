/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Norm.Pow
import TauCeti.Analysis.InnerProductSpace.Radial.Rescale
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Poisson's equation with the indicator of a ball as datum

Let `E` be a real inner product space of dimension `d ≥ 1` with an additive Haar measure `μ`, and
let `B` be its open unit ball. This file shows that the solutions of Poisson's equation
`Δu = 1_B` have **bounded second derivatives**, which however **jump across the unit sphere**:
the jump of the datum `1_B` across the unit sphere gives `W^{2,∞}_loc`, not `C²`.

* The radial function `u` with gradient `∇u(x) = x / (d max(1, ‖x‖)ᵈ)`, that is `‖x‖² / (2d)`
  inside the ball and a constant plus a multiple of the Newtonian kernel outside it, is `C¹`, solves
  `Δu = 1_B` in the sense of distributions on every open set, and its gradient is `1`-Lipschitz
  (`TauCeti.PDE.exists_lipschitzWith_gradient_integral_laplacian_smul_eq_setIntegral_ball`). Its
  Hessian is `I / d` inside the ball and `(I - d x̂ ⊗ x̂) / (d ‖x‖ᵈ)` outside it, where
  `x̂ = x / ‖x‖`.
* By Weyl's lemma every locally integrable distributional solution `v` of `Δv = 1_B` on an open set
  `Ω` differs from `u` by a harmonic function, so after modification on a null set it is `C¹` on
  `Ω` with locally Lipschitz derivative, that is `v ∈ C^{1,1}_loc(Ω) = W^{2,∞}_loc(Ω)`; see
`TauCeti.PDE.exists_ae_eq_locallyLipschitzOn_fderiv_of_integral_laplacian_smul_eq_setIntegral_ball`.
* At a point `x₀` of the unit sphere the radial derivative of `∇u` jumps from `1 / d` to
  `(1 - d) / d`, so no function equal to `v` almost everywhere on `Ω` is `C²` at `x₀`
  (`TauCeti.PDE.not_contDiffAt_two_of_integral_laplacian_smul_eq_setIntegral_ball`).

So the failure of the Calderón–Zygmund estimate `‖D²u‖_{L^∞} ≲ ‖Δu‖_{L^∞}` at the endpoint, proved
in `TauCeti.Analysis.PDE.Regularity.Hessian.BoundedLaplacian` with data oscillating at every scale
near a point, is not witnessed by the indicator of a ball: a jump of the datum across the sphere
only makes the Hessian discontinuous there, and keeps it bounded.

The values of the Newtonian potential of a ball are computed, for `n ≠ 2` on `ℝⁿ`, in
`TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.BallPotential`. In the plane,
`TauCeti.Analysis.PDE.FundamentalSolution.Planar.BallPotential` shows that the Newtonian potential
of a disc has a Lipschitz gradient
(`TauCeti.lipschitzWith_fderiv_setIntegral_ball_planarNewtonianKernel_sub`) and is not `C²` on the
circle (`TauCeti.not_contDiffAt_setIntegral_ball_planarNewtonianKernel_sub`).
For the unit ball, this file extends these two facts to every dimension, and from that particular
potential to every distributional solution. Here the potential is given through its gradient, on
every finite-dimensional inner product space, which is the form in which its first and second
derivatives are read off.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 4 (the Newtonian potential, and Hölder continuity of the datum for `C²` solutions) and
  Chapter 9 (the `Lᵖ` theory and its failure at `p = ∞`).
* L. C. Evans, *Partial Differential Equations*, 2nd ed., §2.2.1 (the Newtonian potential of a
  bounded datum).
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TopologicalSpace Module
open scoped Distributions Gradient RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The radial profile of the gradient -/

/-- The radial profile `ψ(r) = d⁻¹ max(1, r)⁻ᵈ`: the gradient of the potential is
`x ↦ ψ(‖x‖) • x`. -/
private def ballProfile (d : ℕ) (r : ℝ) : ℝ := (d : ℝ)⁻¹ * max 1 r ^ (-(d : ℝ))

private theorem ballProfile_of_le_one {d : ℕ} {r : ℝ} (hr : r ≤ 1) :
    ballProfile d r = (d : ℝ)⁻¹ := by
  simp [ballProfile, max_eq_left hr]

private theorem ballProfile_of_one_le {d : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    ballProfile d r = (d : ℝ)⁻¹ * r ^ (-(d : ℝ)) := by
  simp [ballProfile, max_eq_right hr]

/-- Outside the unit ball the radial part `r ψ(r) = r ^ (1 - d) / d` has derivative
`(1 - d) r⁻ᵈ / d`. -/
private theorem hasDerivAt_mul_rpow {d : ℕ} {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ => t * ((d : ℝ)⁻¹ * t ^ (-(d : ℝ))))
      ((d : ℝ)⁻¹ * (1 - d) * r ^ (-(d : ℝ))) r := by
  convert (hasDerivAt_id' r).mul
    ((Real.hasDerivAt_rpow_const (p := -(d : ℝ)) (Or.inl hr)).const_mul (d : ℝ)⁻¹) using 1
  rw [Real.rpow_sub_one hr]
  field_simp
  ring

/-- On `(-∞, 1]` the radial part `r ψ(r) = r / d` has derivative `1 / d`. -/
private theorem hasDerivWithinAt_mul_ballProfile_Iic {d : ℕ} {r : ℝ} (hr : r ≤ 1) :
    HasDerivWithinAt (fun t => t * ballProfile d t) (d : ℝ)⁻¹ (Iic 1) r :=
  (hasDerivAt_mul_const _).hasDerivWithinAt.congr_of_mem
    (fun t ht => by rw [ballProfile_of_le_one ht]) hr

/-- On `[1, ∞)` the radial part `r ψ(r) = r ^ (1 - d) / d` has derivative `(1 - d) r⁻ᵈ / d`. -/
private theorem hasDerivWithinAt_mul_ballProfile_Ici {d : ℕ} {r : ℝ} (hr : 1 ≤ r) :
    HasDerivWithinAt (fun t => t * ballProfile d t) ((d : ℝ)⁻¹ * (1 - d) * r ^ (-(d : ℝ)))
      (Ici 1) r :=
  (hasDerivAt_mul_rpow (one_pos.trans_le hr).ne').hasDerivWithinAt.congr_of_mem
    (fun t ht => by rw [ballProfile_of_one_le ht]) hr

private theorem continuous_max_one_rpow (p : ℝ) : Continuous fun r : ℝ => max 1 r ^ p :=
  (continuous_const.max continuous_id).rpow_const fun _ =>
    Or.inl (zero_lt_one.trans_le (le_max_left _ _)).ne'

/-- The radial part `r ↦ r ψ(r)` of the gradient is `1`-Lipschitz on `[0, ∞)`: its derivative is
`1 / d` inside the unit ball and `(1 - d) r⁻ᵈ / d ∈ [-1, 0]` outside it. -/
private theorem lipschitzOnWith_mul_ballProfile (d : ℕ) :
    LipschitzOnWith 1 (fun r => r * ballProfile d r) (Ici 0) := by
  set f' : ℝ → ℝ := fun r => if r < 1 then (d : ℝ)⁻¹ else (d : ℝ)⁻¹ * (1 - d) * r ^ (-(d : ℝ))
  have hd : (d : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one d
  -- The right derivative of `r ↦ r ψ(r)` is `f' r` at every point.
  have hderiv : ∀ r : ℝ, HasDerivWithinAt (fun r => r * ballProfile d r) (f' r) (Ici r) r := by
    intro r
    by_cases hr : r < 1
    · simp only [f', hr, ↓reduceIte]
      exact ((hasDerivWithinAt_mul_ballProfile_Iic hr.le).hasDerivAt
        (Iic_mem_nhds hr)).hasDerivWithinAt
    · simp only [f', hr, ↓reduceIte]
      have hr1 : 1 ≤ r := not_lt.1 hr
      exact (hasDerivWithinAt_mul_ballProfile_Ici hr1).mono (Ici_subset_Ici.2 hr1)
  have hbound : ∀ r : ℝ, ‖f' r‖ ≤ 1 := by
    intro r
    by_cases hr : r < 1
    · simpa [f', hr] using hd
    · simp only [f', hr, ↓reduceIte, Real.norm_eq_abs]
      have hr1 : 1 ≤ r := not_lt.1 hr
      have hpow : 0 ≤ r ^ (-(d : ℝ)) := Real.rpow_nonneg (by linarith) _
      have hpow1 : r ^ (-(d : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hr1 (by simp)
      have hcoef : |(d : ℝ)⁻¹ * (1 - d)| ≤ 1 := by
        rcases Nat.eq_zero_or_pos d with rfl | hd0
        · simp
        · rw [mul_sub, mul_one, inv_mul_cancel₀ (by exact_mod_cast hd0.ne'), abs_le]
          constructor <;> linarith [inv_nonneg.2 (d.cast_nonneg : (0 : ℝ) ≤ d)]
      rw [abs_mul, abs_of_nonneg hpow]
      nlinarith [abs_nonneg ((d : ℝ)⁻¹ * (1 - d))]
  have hcont : Continuous fun r : ℝ => r * ballProfile d r :=
    continuous_id.mul (continuous_const.mul (continuous_max_one_rpow _))
  refine LipschitzOnWith.of_dist_le_mul fun r hr s hs => ?_
  -- By symmetry assume `s ≤ r`; the mean value inequality with right derivatives applies.
  wlog hsr : s ≤ r generalizing r s
  · rw [dist_comm, dist_comm r]
    exact this s hs r hr (le_of_not_ge hsr)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hcont.continuousOn
    (fun x _ => hderiv x) (fun x _ => hbound x) r ⟨hsr, le_rfl⟩
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hsr)]
  rwa [one_mul] at h

/-! ### The potential -/

/-- The radial potential `u(x) = (2d)⁻¹ ∫₀^{‖x‖²} max(1, √t)⁻ᵈ dt`, whose gradient is
`x / (d max(1, ‖x‖)ᵈ)`. Inside the unit ball it is `‖x‖² / (2d)`. -/
private def ballPotential (x : E) : ℝ :=
  (2 * finrank ℝ E : ℝ)⁻¹ * ∫ t in (0 : ℝ)..‖x‖ ^ 2, max 1 √t ^ (-(finrank ℝ E : ℝ))

private theorem hasFDerivAt_ballPotential (x : E) :
    HasFDerivAt ballPotential (innerSL ℝ (radialRescale (ballProfile (finrank ℝ E)) x)) x := by
  have hk : Continuous fun t : ℝ => max 1 √t ^ (-(finrank ℝ E : ℝ)) :=
    (continuous_max_one_rpow _).comp Real.continuous_sqrt
  have h : HasFDerivAt (ballPotential (E := E)) ((2 * finrank ℝ E : ℝ)⁻¹ •
      (max 1 √(‖x‖ ^ 2) ^ (-(finrank ℝ E : ℝ)) • (2 • innerSL ℝ x))) x :=
    ((hk.integral_hasStrictDerivAt 0 (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (2 * finrank ℝ E : ℝ)⁻¹
  refine h.congr_fderiv ?_
  ext v
  simp [ballProfile, radialRescale_apply, Real.sqrt_sq (norm_nonneg x)]
  ring

private theorem fderiv_ballPotential :
    fderiv ℝ (ballPotential (E := E)) =
      fun x => innerSL ℝ (radialRescale (ballProfile (finrank ℝ E)) x) :=
  funext fun x => (hasFDerivAt_ballPotential x).fderiv

private theorem lipschitzWith_radialRescale_ballProfile :
    LipschitzWith 1 (radialRescale (E := E) (ballProfile (finrank ℝ E))) :=
  lipschitzWith_radialRescale (lipschitzOnWith_mul_ballProfile _)

/-- The derivative of the potential is `1`-Lipschitz. -/
private theorem lipschitzWith_fderiv_ballPotential :
    LipschitzWith 1 (fderiv ℝ (ballPotential (E := E))) := by
  rw [fderiv_ballPotential]
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, ← map_sub, innerSL_apply_norm, ← dist_eq_norm]
  exact lipschitzWith_radialRescale_ballProfile.dist_le_mul x y

private theorem contDiff_ballPotential : ContDiff ℝ 1 (ballPotential (E := E)) :=
  contDiff_one_iff_fderiv.2 ⟨fun x => (hasFDerivAt_ballPotential x).differentiableAt,
    lipschitzWith_fderiv_ballPotential.continuous⟩

/-! ### The Hessian off the unit sphere -/

/-- The derivative of the gradient off the unit sphere: `I / d` inside the ball and
`(‖x‖⁻ᵈ I - d ‖x‖⁻ᵈ⁻² x ⊗ x) / d` outside it. -/
private def ballHessian (x : E) : E →L[ℝ] E :=
  if ‖x‖ < 1 then (finrank ℝ E : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E
  else (finrank ℝ E : ℝ)⁻¹ • (‖x‖ ^ (-(finrank ℝ E : ℝ)) • ContinuousLinearMap.id ℝ E +
    ((-(finrank ℝ E : ℝ) * ‖x‖ ^ (-(finrank ℝ E : ℝ) - 2)) • innerSL ℝ x).smulRight x)

private theorem hasFDerivAt_radialRescale_ballProfile {x : E} (hx : ‖x‖ ≠ 1) :
    HasFDerivAt (radialRescale (ballProfile (finrank ℝ E))) (ballHessian x) x := by
  rcases hx.lt_or_gt with hx | hx
  · simp only [ballHessian, hx, ↓reduceIte]
    refine ((hasFDerivAt_id x).const_smul _).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    simp [radialRescale_apply, ballProfile_of_le_one (le_of_lt hy)]
  · simp only [ballHessian, not_lt.2 hx.le, ↓reduceIte]
    have hx0 : x ≠ 0 := norm_pos_iff.1 (one_pos.trans hx)
    refine ((hasFDerivAt_norm_rpow_smul_self_of_ne _ hx0).const_smul _).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    simp [radialRescale_apply, ballProfile_of_one_le (le_of_lt hy), smul_smul]

variable [FiniteDimensional ℝ E]

private theorem gradient_ballPotential (x : E) :
    ∇ ballPotential x = radialRescale (ballProfile (finrank ℝ E)) x := by
  refine (hasGradientAt_iff_hasFDerivAt.2 ?_).gradient
  convert hasFDerivAt_ballPotential x using 1
  ext v
  simp

/-- Off the unit sphere the trace of the Hessian, the Laplacian of the potential, is the indicator
of the unit ball. -/
private theorem trace_ballHessian [Nontrivial E] {x : E} (hx : ‖x‖ ≠ 1) :
    LinearMap.trace ℝ E (ballHessian x : E →L[ℝ] E) = (ball (0 : E) 1).indicator 1 x := by
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rcases hx.lt_or_gt with hx | hx
  · simp only [ballHessian, hx, ↓reduceIte]
    rw [indicator_of_mem (mem_ball_zero_iff.2 hx)]
    simp [LinearMap.trace_id, hd]
  · simp only [ballHessian, not_lt.2 hx.le, ↓reduceIte]
    rw [indicator_of_notMem (by simpa using hx.le), ContinuousLinearMap.toLinearMap_smul, map_smul,
      trace_rpow_smul_id_add_smulRight]
    simp

/-- At a point `x₀` of the unit sphere, the derivative of the potential is not differentiable: along
the ray through `x₀`, the radial derivative of the gradient is `1 / d` inside the ball and
`(1 - d) / d` outside it. -/
private theorem not_differentiableAt_fderiv_ballPotential [Nontrivial E] {x₀ : E}
    (hx₀ : ‖x₀‖ = 1) : ¬ DifferentiableAt ℝ (fderiv ℝ (ballPotential (E := E))) x₀ := by
  intro hD
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  -- The radial component of the gradient along the ray through `x₀`.
  set f : ℝ → ℝ := fun t => fderiv ℝ ballPotential (t • x₀) x₀
  have hf : ∀ t : ℝ, 0 < t → f t = t * ballProfile (finrank ℝ E) t := fun t ht => by
    simp only [f, fderiv_ballPotential, innerSL_apply_apply, radialRescale_apply, norm_smul, hx₀,
      Real.norm_of_nonneg ht.le, mul_one, real_inner_smul_left, real_inner_self_eq_norm_sq,
      one_pow]
    ring
  have hfd : DifferentiableAt ℝ f 1 := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ ballPotential) ((fun t : ℝ => t • x₀) 1) := by
      simpa using hD
    exact (ContinuousLinearMap.apply ℝ ℝ x₀).differentiableAt.comp 1
      (h1.comp 1 (differentiableAt_id.smul_const x₀))
  have hev : ∀ s : Set ℝ, f =ᶠ[𝓝[s] 1] fun t => t * ballProfile (finrank ℝ E) t := fun s =>
    nhdsWithin_le_nhds (by filter_upwards [Ioi_mem_nhds one_pos] with t ht using hf t ht)
  have hl := (hasDerivWithinAt_mul_ballProfile_Iic le_rfl).congr_of_eventuallyEq (hev _)
    (hf 1 one_pos)
  have hr := (hasDerivWithinAt_mul_ballProfile_Ici le_rfl).congr_of_eventuallyEq (hev _)
    (hf 1 one_pos)
  have e1 := (uniqueDiffWithinAt_Iic 1).eq_deriv _ hfd.hasDerivAt.hasDerivWithinAt hl
  have e2 := (uniqueDiffWithinAt_Ici 1).eq_deriv _ hfd.hasDerivAt.hasDerivWithinAt hr
  rw [e2] at e1
  simp [hd] at e1

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The potential solves `Δu = 1_B` in the sense of distributions on every open set. -/
private theorem integral_laplacian_smul_ballPotential [Nontrivial E] (Ω : Opens E)
    (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : E → ℝ) x • ballPotential x ∂μ = ∫ x in ball 0 1, (φ : E → ℝ) x ∂μ := by
  have hsphere : ∀ᵐ x ∂μ, ‖x‖ ≠ 1 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere μ (0 : E) 1)]
      with x hx
    simpa using hx
  have hu : HasWeakFDerivOn μ Ω ballPotential
      fun x => innerSL ℝ (radialRescale (ballProfile (finrank ℝ E)) x) :=
    contDiff_ballPotential.contDiffOn.hasWeakFDerivOn_fderiv.congr_ae_deriv
      (ae_of_all _ fun x => (hasFDerivAt_ballPotential x).fderiv)
  have hG : HasWeakFDerivOn μ Ω (radialRescale (ballProfile (finrank ℝ E))) ballHessian :=
    lipschitzWith_radialRescale_ballProfile.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn
      (hsphere.mono fun x hx _ => hasFDerivAt_radialRescale_ballProfile hx)
  rw [hu.integral_laplacian_smul_eq_integral_smul_trace hG φ,
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (hsphere.mono fun x hx => ?_)
  dsimp only
  rw [trace_ballHessian hx]
  by_cases hxB : x ∈ ball (0 : E) 1 <;> simp [hxB]

/-- **A solution of `Δu = 1_B` with bounded Hessian.** On a real inner product space of dimension
`d ≥ 1` with an additive Haar measure `μ`, there is a `C¹` function `u` with gradient
`∇u(x) = x / (d max(1, ‖x‖)ᵈ)`, which is `1`-Lipschitz, solving Poisson's equation `Δu = 1_B` for
the indicator of the open unit ball `B` in the sense of distributions on every open set:
`∫ Δφ u dμ = ∫_B φ dμ` for every test function `φ`. In particular the second derivatives of `u`,
which exist almost everywhere by Rademacher's theorem, are bounded by `1`. -/
theorem exists_lipschitzWith_gradient_integral_laplacian_smul_eq_setIntegral_ball
    [Nontrivial E] :
    ∃ u : E → ℝ, ContDiff ℝ 1 u ∧
      (∀ x, ∇ u x = ((finrank ℝ E : ℝ)⁻¹ * max 1 ‖x‖ ^ (-(finrank ℝ E : ℝ))) • x) ∧
      LipschitzWith 1 (∇ u) ∧
      ∀ (Ω : Opens E) (φ : 𝓓(Ω, ℝ)),
        ∫ x, Δ (φ : E → ℝ) x • u x ∂μ = ∫ x in ball 0 1, (φ : E → ℝ) x ∂μ := by
  have hgrad : ∇ (ballPotential (E := E)) = radialRescale (ballProfile (finrank ℝ E)) :=
    funext gradient_ballPotential
  refine ⟨ballPotential, contDiff_ballPotential, fun x => ?_, ?_,
    integral_laplacian_smul_ballPotential⟩
  · rw [hgrad, radialRescale_apply, ballProfile]
  · rw [hgrad]
    exact lipschitzWith_radialRescale_ballProfile

/-- Every locally integrable distributional solution of `Δv = 1_B` on `Ω` differs from the
potential by a harmonic function, by Weyl's lemma. -/
private theorem exists_harmonicOnNhd_ae_eq_sub_ballPotential [Nontrivial E] {Ω : Opens E}
    {v : E → ℝ} (hv : LocallyIntegrableOn v Ω μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • v x ∂μ = ∫ x in ball 0 1, (φ : E → ℝ) x ∂μ) :
    ∃ g : E → ℝ, HarmonicOnNhd g Ω ∧ v - ballPotential =ᵐ[μ.restrict Ω] g :=
  WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq <|
    weaklyHarmonicOn_sub_of_integral_laplacian_smul_eq hv
    (contDiff_ballPotential.continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)
    fun φ => (h φ).trans (integral_laplacian_smul_ballPotential Ω φ).symm

/-- **Solutions of `Δv = 1_B` lie in `W^{2,∞}_loc`.** On a real inner product space of dimension
`d ≥ 1` with an additive Haar measure `μ`, let `v` be locally integrable on an open set `Ω` and
solve Poisson's equation `Δv = 1_B` for the indicator of the open unit ball `B` in the sense of
distributions on `Ω`. Then `v` agrees almost everywhere on `Ω` with a function `w` that is `C¹` on
`Ω` and whose derivative is locally Lipschitz on `Ω`; so the second derivatives of `w`, which exist
almost everywhere by Rademacher's theorem, are locally bounded. -/
theorem exists_ae_eq_locallyLipschitzOn_fderiv_of_integral_laplacian_smul_eq_setIntegral_ball
    [Nontrivial E] {Ω : Opens E} {v : E → ℝ} (hv : LocallyIntegrableOn v Ω μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • v x ∂μ = ∫ x in ball 0 1, (φ : E → ℝ) x ∂μ) :
    ∃ w : E → ℝ, v =ᵐ[μ.restrict Ω] w ∧ ContDiffOn ℝ 1 w Ω ∧
      LocallyLipschitzOn Ω (fderiv ℝ w) := by
  obtain ⟨g, hg, hvg⟩ := exists_harmonicOnNhd_ae_eq_sub_ballPotential hv h
  refine ⟨ballPotential + g, ?_, contDiff_ballPotential.contDiffOn.add
    (hg.contDiffOn.of_le (by norm_num)), fun x hx => ?_⟩
  · filter_upwards [hvg] with y hy
    simp only [Pi.sub_apply] at hy
    simp only [Pi.add_apply, ← hy, add_sub_cancel]
  -- Near `x`, the derivative of `g` is `C¹`, hence Lipschitz, and that of the potential is
  -- `1`-Lipschitz everywhere.
  obtain ⟨K, t, ht, hK⟩ :=
    ((hg x hx).1.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  refine ⟨1 + K, t ∩ Ω, mem_nhdsWithin_of_mem_nhds (inter_mem ht (Ω.isOpen.mem_nhds hx)), ?_⟩
  have hsum := lipschitzWith_fderiv_ballPotential.lipschitzOnWith.add
    (hK.mono (inter_subset_left (t := (Ω : Set E))))
  intro y hy z hz
  have heq : ∀ y ∈ t ∩ (Ω : Set E),
      fderiv ℝ (ballPotential + g) y = fderiv ℝ ballPotential y + fderiv ℝ g y := fun y hy =>
    fderiv_add (hasFDerivAt_ballPotential y).differentiableAt
      ((hg y hy.2).1.differentiableAt (by norm_num))
  rw [heq y hy, heq z hz]
  exact hsum hy hz

/-- **Solutions of `Δv = 1_B` are not `C²` across the unit sphere.** On a real inner product space
of dimension `d ≥ 1` with an additive Haar measure `μ`, let `v` be locally integrable on an open set
`Ω` and solve Poisson's equation `Δv = 1_B` for the indicator of the open unit ball `B` in the sense
of distributions on `Ω`. Then no function equal to `v` almost everywhere on `Ω` is `C²` at a point
of `Ω` on the unit sphere: the Hessian of `v` is bounded but jumps across the sphere. -/
theorem not_contDiffAt_two_of_integral_laplacian_smul_eq_setIntegral_ball [Nontrivial E]
    {Ω : Opens E} {v : E → ℝ} (hv : LocallyIntegrableOn v Ω μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, Δ (φ : E → ℝ) x • v x ∂μ = ∫ x in ball 0 1, (φ : E → ℝ) x ∂μ)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) (hx₀1 : ‖x₀‖ = 1) {w : E → ℝ} (hw : v =ᵐ[μ.restrict Ω] w) :
    ¬ ContDiffAt ℝ 2 w x₀ := by
  intro hw2
  obtain ⟨g, hg, hvg⟩ := exists_harmonicOnNhd_ae_eq_sub_ballPotential hv h
  -- An open neighbourhood `V ⊆ Ω` of `x₀` on which `w` is `C²`.
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.eventually_nhds_iff.1
    ((hw2.eventually (by simp)).and (Ω.isOpen.mem_nhds hx₀))
  -- On `V` the potential agrees almost everywhere, hence everywhere, with `w - g`.
  have hae : ballPotential =ᵐ[μ.restrict V] w - g := by
    refine ae_restrict_of_ae_restrict_of_subset (fun y hy => (hV y hy).2) ?_
    filter_upwards [hw, hvg] with y h1 h2
    simp only [Pi.sub_apply] at h2 ⊢
    linarith
  have heq : EqOn ballPotential (w - g) V :=
    Measure.eqOn_open_of_ae_eq hae hVo contDiff_ballPotential.continuous.continuousOn
      fun y hy => ((hV y hy).1.continuousAt.sub
        (hg y (hV y hy).2).1.continuousAt).continuousWithinAt
  have hu2 : ContDiffAt ℝ 2 ballPotential x₀ :=
    ((hV x₀ hxV).1.sub (hg x₀ hx₀).1).congr_of_eventuallyEq
      (eventually_of_mem (hVo.mem_nhds hxV) heq)
  exact not_differentiableAt_fderiv_ballPotential hx₀1
    ((hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

end PDE

end TauCeti

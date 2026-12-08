/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Topology.MetricSpace.LogLipschitz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The planar Biot–Savart kernel and the velocity of a bounded integrable vorticity

In an oriented Euclidean plane `E` with quarter turn `J = o.rightAngleRotation`, the velocity
field of a scalar vorticity `ω` is `u = K ⋆ ω`, where

`K x = J x / (2π ‖x‖²)`

is the Biot–Savart kernel (`Orientation.biotSavartKernel`). On `EuclideanSpace ℝ (Fin 2)`,
oriented by its standard basis, `J (x₁, x₂) = (-x₂, x₁)`, so `K x = x^⊥ / (2π ‖x‖²)`; on `ℂ`,
oriented by `Complex.orientation`, `K w = (i / (2π)) conj w⁻¹`
(`Complex.biotSavartKernel_eq_mul_conj_inv`). The kernel
has size `‖K x‖ = 1 / (2π ‖x‖)`, and since `x ↦ x / ‖x‖²` is the inversion in the unit circle,
its values at two points `x ≠ 0` and `y ≠ 0` differ by exactly
`‖K x - K y‖ = ‖x - y‖ / (2π ‖x‖ ‖y‖)`.

For a vorticity `ω ∈ L¹ ∩ L^∞`, with `A = ∫ |ω|` and `|ω| ≤ M` almost everywhere, this file
proves:

* `Orientation.convolutionExistsAt_biotSavartKernel`: the integral
  `u x = ∫ ω y • K (x - y) dy` converges absolutely at every point `x`;
* `Orientation.norm_convolution_biotSavartKernel_le`: `u` is bounded, with
  `‖u x‖ ≤ √(2 A M / π)` at every point;
* `Orientation.norm_convolution_biotSavartKernel_sub_le`: `u` is log-Lipschitz,
  `‖u x - u y‖ ≤ 7 (A + M) ℓ(‖x - y‖)` with `ℓ(r) = r (1 + log⁺ (1 / r))`, which is
  `r (1 - log r)` for `r < 1` and `r` for `r ≥ 1`. This follows from the same bound on the
  weighted variation `∫ |ω z| ‖K (x - z) - K (y - z)‖ dz` of the kernel
  (`Orientation.integral_norm_mul_norm_biotSavartKernel_sub_le`).

In the notation of `TauCeti.LogLipschitzWith`, `u` is log-Lipschitz with constant `7 (A + M)`
(`Orientation.logLipschitzWith_convolution_biotSavartKernel`). The bound on the velocity of a
difference of vorticities (`Orientation.norm_convolution_biotSavartKernel_sub_le_sqrt`) shows that
the velocity at each point depends continuously on a uniformly bounded vorticity in `L¹`
(`Orientation.continuousOn_convolution_biotSavartKernel`).
Conversely, for any `ω`, convergence of the Biot–Savart integral at `x` forces `ω` to be
integrable on the closed disc of radius `‖x‖`, where `‖K (x - y)‖ ≥ 1 / (4π ‖x‖)`
(`Orientation.integrableOn_closedBall_of_convolutionExistsAt`).

The kernel is integrable near its pole, with `∫ in ball x R, ‖K (x - t)‖ dt = R`
(`Orientation.integrableOn_biotSavartKernel_sub_ball`,
`Orientation.integral_norm_biotSavartKernel_sub_ball`).

The bound follows by splitting the integral at the radius `R = √(A / (2π M))`: the singular part
contributes at most `M R` and the tail at most `A / (2π R)`. The log-Lipschitz modulus follows by
splitting at the radii `2r` and `max 1 (2r)` around `x`, where `r = ‖x - y‖`: near `x` both
kernels are integrated separately, and further out the difference of the kernels is at most
`r / (π ‖x - z‖²)`, whose integral over the annulus `2r < ‖x - z‖ < 1` is `2 r log (1 / (2r))`
(`TauCeti.integrableOn_compl_closedBall_norm_mul_inv_sq`). The constants add up by
`TauCeti.seven_mul_add_le_mul_one_add_posLog_inv`.

For every integrable `ω`, the field `K ⋆ ω` is solenoidal with vorticity `ω`; this and the
Biot–Savart law itself are in `TauCeti.Analysis.PDE.Incompressible.BiotSavart.Planar`.

The log-Lipschitz modulus satisfies Osgood's condition, which is what makes the flow of `u`
unique; this is the basis of Yudovich's theory of two-dimensional Euler flows with bounded
vorticity.

## References

* A. J. Majda and A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University
  Press (2002), Proposition 2.1 and Lemma 8.1.
* G. Crippa and G. Stefani, *An elementary proof of existence and uniqueness for the Euler flow
  in localized Yudovich spaces*, Calc. Var. Partial Differential Equations 63 (2024),
  Corollary 2.4.
-/

public section

noncomputable section

open MeasureTheory Metric Set Real ContinuousLinearMap
open scoped Convolution Topology

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace TauCeti

/-- The constants of the log-Lipschitz bound for Biot–Savart velocities add up:
`7 M δ + (2 M δ log⁺ δ⁻¹ + (δ / π) A) ≤ 7 (A + M) δ (1 + log⁺ δ⁻¹)` for `A, M, δ ≥ 0`. The three
terms on the left are the near-field, annulus and exterior contributions. -/
theorem seven_mul_add_le_mul_one_add_posLog_inv {A M δ : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) :
    7 * M * δ + (2 * M * δ * log⁺ δ⁻¹ + δ / π * A) ≤ 7 * (A + M) * (δ * (1 + log⁺ δ⁻¹)) := by
  have hL : 0 ≤ log⁺ δ⁻¹ := Real.posLog_nonneg
  have hπ : δ / π ≤ δ := div_le_self hδ (by linarith [Real.two_le_pi])
  nlinarith [mul_nonneg hA hδ, mul_nonneg (mul_nonneg hA hδ) hL,
    mul_nonneg (mul_nonneg hM hδ) hL, mul_le_mul_of_nonneg_right hπ hA]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] {ω : E → ℝ} {M δ : ℝ}

/-- On the annulus `2δ < ‖y - z‖ < ρ`: `∫ |ω z| δ / (π ‖y - z‖²) dz ≤ 2 M δ log (ρ / (2δ))`. -/
private theorem integral_annulus_norm_mul_inv_sq_le (hM : ∀ᵐ z, ‖ω z‖ ≤ M) (y : E) (hδ : 0 < δ)
    {ρ : ℝ} (hρ : 2 * δ ≤ ρ) (hf : IntegrableOn (fun z ↦ ‖ω z‖ * (δ / π * (‖y - z‖ ^ 2)⁻¹))
      (ball y ρ \ closedBall y (2 * δ))) :
    ∫ z in ball y ρ \ closedBall y (2 * δ), ‖ω z‖ * (δ / π * (‖y - z‖ ^ 2)⁻¹) ≤
      2 * M * δ * Real.log (ρ / (2 * δ)) := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have hδπ : 0 ≤ δ / π := div_nonneg hδ.le pi_pos.le
  have hg := integrableOn_annulus_norm_sub_rpow (mu := volume) (-2) y
    (by positivity : 0 < 2 * δ) ρ
  simp only [Real.rpow_neg (norm_nonneg _), Real.rpow_two] at hg
  have hint := integral_annulus_norm_sub_rpow_neg_finrank (mu := volume) y
    (by positivity : 0 < 2 * δ) hρ
  simp only [hfin, Real.rpow_neg (norm_nonneg _), Nat.cast_ofNat, Real.rpow_two,
    volume_real_ball_of_finrank_eq_two hfin 0 zero_le_one] at hint
  calc ∫ z in ball y ρ \ closedBall y (2 * δ), ‖ω z‖ * (δ / π * (‖y - z‖ ^ 2)⁻¹)
      ≤ ∫ z in ball y ρ \ closedBall y (2 * δ), M * (δ / π) * (‖y - z‖ ^ 2)⁻¹ := by
        refine integral_mono_ae hf (hg.const_mul _) (ae_restrict_of_ae (hM.mono fun z hz ↦ ?_))
        exact (mul_le_mul_of_nonneg_right hz (mul_nonneg hδπ (by positivity))).trans_eq
          (mul_assoc _ _ _).symm
    _ = 2 * M * δ * Real.log (ρ / (2 * δ)) := by
        rw [integral_const_mul, hint]
        field_simp

/-- **The far field of a difference of Biot–Savart kernels.** Outside the closed disc of radius
`2δ` about `y`, two Biot–Savart kernels whose arguments differ by at most `δ` differ by at most
`δ / (π ‖y - z‖²)` (`Orientation.norm_biotSavartKernel_sub_le`). Against a vorticity
`ω ∈ L¹ ∩ L^∞` with `|ω| ≤ M` almost everywhere, this weight is integrable there, with
`∫ |ω z| δ / (π ‖y - z‖²) dz ≤ 2 M δ log⁺ δ⁻¹ + (δ / π) ∫ |ω|`: on the annulus
`2δ < ‖y - z‖ < max 1 (2δ)` the integral is at most `2 M δ log⁺ δ⁻¹`, and beyond it at most
`(δ / π) ∫ |ω|`. -/
theorem integrableOn_compl_closedBall_norm_mul_inv_sq (hω : Integrable ω)
    (hM : ∀ᵐ z, ‖ω z‖ ≤ M) (y : E) (hδ : 0 < δ) :
    IntegrableOn (fun z ↦ ‖ω z‖ * (δ / π * (‖y - z‖ ^ 2)⁻¹)) (closedBall y (2 * δ))ᶜ ∧
      ∫ z in (closedBall y (2 * δ))ᶜ, ‖ω z‖ * (δ / π * (‖y - z‖ ^ 2)⁻¹) ≤
        2 * M * δ * log⁺ δ⁻¹ + δ / π * ∫ z, ‖ω z‖ := by
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le hM
  have hδπ : 0 ≤ δ / π := div_nonneg hδ.le pi_pos.le
  set ρ := max 1 (2 * δ)
  -- On the complement of the disc the weight is at most `δ / (π (2δ)²)`.
  have hf : IntegrableOn (fun z ↦ ‖ω z‖ * (δ / π * (‖y - z‖ ^ 2)⁻¹)) (closedBall y (2 * δ))ᶜ := by
    refine Integrable.mono' (hω.norm.const_mul (δ / π * ((2 * δ) ^ 2)⁻¹)).integrableOn
      (hω.aestronglyMeasurable.norm.mul (by fun_prop : Measurable fun z : E ↦
        δ / π * (‖y - z‖ ^ 2)⁻¹).aestronglyMeasurable).restrict
      ((ae_restrict_iff' measurableSet_closedBall.compl).2 (ae_of_all _ fun z hz ↦ ?_))
    have hz : 2 * δ ≤ ‖y - z‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact (not_le.1 hz).le
    rw [Real.norm_of_nonneg (by positivity), mul_comm (δ / π * _)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hδπ) (norm_nonneg _)
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hz 2)
  refine ⟨hf, ?_⟩
  have hset : (closedBall y (2 * δ))ᶜ ∩ ball y ρ = ball y ρ \ closedBall y (2 * δ) := by
    rw [inter_comm, sdiff_eq]
  rw [← integral_inter_add_sdiff measurableSet_ball hf, hset]
  refine add_le_add ?_ ?_
  · -- The annulus.
    exact (integral_annulus_norm_mul_inv_sq_le hM y hδ (le_max_right _ _)
      (hf.mono_set fun z hz ↦ hz.2)).trans (mul_le_mul_of_nonneg_left
        (Real.log_max_one_div_le_posLog_inv hδ) (mul_nonneg (mul_nonneg zero_le_two hM0) hδ.le))
  · -- Beyond the annulus, where `‖y - z‖ ≥ 1`.
    have hg := hω.norm.const_mul (δ / π)
    calc ∫ z in (closedBall y (2 * δ))ᶜ \ ball y ρ, ‖ω z‖ * (δ / π * (‖y - z‖ ^ 2)⁻¹)
        ≤ ∫ z in (closedBall y (2 * δ))ᶜ \ ball y ρ, δ / π * ‖ω z‖ := by
          refine setIntegral_mono_on (hf.mono_set sdiff_subset) hg.integrableOn
            (measurableSet_closedBall.compl.diff measurableSet_ball) fun z hz ↦ ?_
          have h1 : 1 ≤ ‖y - z‖ := by
            rw [← dist_eq_norm, dist_comm]
            exact (le_max_left _ _).trans (not_lt.1 hz.2)
          refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
            (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) hδπ).trans_eq (mul_one _))
              (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ ≤ ∫ z, δ / π * ‖ω z‖ :=
          setIntegral_le_integral hg (ae_of_all _ fun z ↦ mul_nonneg hδπ (norm_nonneg _))
      _ = δ / π * ∫ z, ‖ω z‖ := integral_const_mul _ _

end TauCeti

namespace Orientation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] (o : Orientation ℝ E (Fin 2))

/-- The Biot–Savart kernel `K x = J x / (2π ‖x‖²)` of an oriented Euclidean plane, where `J` is
the quarter turn `o.rightAngleRotation`; its value at `0` is `0`. The velocity field of a scalar
vorticity `ω` is the convolution `K ⋆ ω`. -/
def biotSavartKernel (x : E) : E :=
  (2 * π * ‖x‖ ^ 2)⁻¹ • o.rightAngleRotation x

theorem biotSavartKernel_apply (x : E) :
    o.biotSavartKernel x = (2 * π * ‖x‖ ^ 2)⁻¹ • o.rightAngleRotation x :=
  (rfl)

@[simp]
theorem biotSavartKernel_zero : o.biotSavartKernel 0 = 0 := by
  simp [biotSavartKernel_apply]

/-- The Biot–Savart kernel is odd. -/
@[simp]
theorem biotSavartKernel_neg (x : E) : o.biotSavartKernel (-x) = -o.biotSavartKernel x := by
  simp [biotSavartKernel_apply]

@[fun_prop]
theorem measurable_biotSavartKernel [MeasurableSpace E] [BorelSpace E] :
    Measurable o.biotSavartKernel := by
  have h : o.biotSavartKernel = fun x ↦ (2 * π * ‖x‖ ^ 2)⁻¹ • o.rightAngleRotation x :=
    funext o.biotSavartKernel_apply
  rw [h]
  fun_prop

/-- The Biot–Savart kernel has norm `1 / (2π ‖x‖)`, including at `x = 0`. -/
@[simp]
theorem norm_biotSavartKernel (x : E) : ‖o.biotSavartKernel x‖ = (2 * π * ‖x‖)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [biotSavartKernel_apply, norm_smul, LinearIsometryEquiv.norm_map,
    Real.norm_of_nonneg (by positivity)]
  field_simp

/-- The Biot–Savart kernel is equivariant under linear isometries: the kernel of the plane `F`,
oriented by the image of `o` under `φ : E ≃ₗᵢ[ℝ] F`, takes the value `φ (K x)` at `φ x`. -/
theorem biotSavartKernel_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [Fact (Module.finrank ℝ F = 2)] (φ : E ≃ₗᵢ[ℝ] F) (x : E) :
    (Orientation.map (Fin 2) φ.toLinearEquiv o).biotSavartKernel (φ x) =
      φ (o.biotSavartKernel x) := by
  simp [biotSavartKernel_apply, rightAngleRotation_map]

/-- For `x ≠ 0` and `y ≠ 0`, the values of the Biot–Savart kernel at `x` and `y` differ by
exactly `‖K x - K y‖ = ‖x - y‖ / (2π ‖x‖ ‖y‖)`, since `x ↦ x / ‖x‖²` is the inversion in the
unit circle. -/
theorem norm_biotSavartKernel_sub_biotSavartKernel {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖o.biotSavartKernel x - o.biotSavartKernel y‖ = ‖x - y‖ / (2 * π * (‖x‖ * ‖y‖)) := by
  have h := dist_div_norm_sq_smul hx hy 1
  rw [dist_eq_norm, dist_eq_norm] at h
  have hK : o.biotSavartKernel x - o.biotSavartKernel y =
      (2 * π)⁻¹ • o.rightAngleRotation ((1 / ‖x‖) ^ 2 • x - (1 / ‖y‖) ^ 2 • y) := by
    simp only [biotSavartKernel_apply, map_sub, map_smul, smul_sub, smul_smul, one_div, inv_pow,
      mul_inv]
  rw [hK, norm_smul, LinearIsometryEquiv.norm_map, h, Real.norm_of_nonneg (by positivity)]
  field_simp

/-- Away from both poles the Biot–Savart kernel varies by at most `r / (π ‖a‖²)`, where
`r = ‖a - b‖`: if `2 ‖a - b‖ ≤ ‖a‖`, then `‖K a - K b‖ ≤ ‖a - b‖ / (π ‖a‖²)`. -/
theorem norm_biotSavartKernel_sub_le {a b : E} (h : 2 * ‖a - b‖ ≤ ‖a‖) :
    ‖o.biotSavartKernel a - o.biotSavartKernel b‖ ≤ ‖a - b‖ / (π * ‖a‖ ^ 2) := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  have hr : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have ha : 0 < ‖a‖ := by linarith
  have hb : ‖a‖ ≤ 2 * ‖b‖ := by
    have := norm_sub_norm_le a b
    linarith
  have hb0 : 0 < ‖b‖ := by linarith
  rw [o.norm_biotSavartKernel_sub_biotSavartKernel (norm_pos_iff.1 ha) (norm_pos_iff.1 hb0)]
  gcongr ‖a - b‖ / ?_
  nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ π * ‖a‖)]

/-! ### The velocity of a bounded integrable vorticity -/

section Velocity

variable [MeasurableSpace E] [BorelSpace E] {ω : E → ℝ} {M : ℝ}

private lemma aestronglyMeasurable_smul_biotSavartKernel (hω : Integrable ω) (x : E) :
    AEStronglyMeasurable (fun t ↦ ω t • o.biotSavartKernel (x - t)) :=
  hω.aestronglyMeasurable.smul
    (by fun_prop : Measurable fun t ↦ o.biotSavartKernel (x - t)).aestronglyMeasurable

/-- The Biot–Savart kernel is integrable near its pole: `t ↦ K (x - t)` is integrable on every
ball about `x`. -/
theorem integrableOn_biotSavartKernel_sub_ball (x : E) (R : ℝ) :
    IntegrableOn (fun t ↦ o.biotSavartKernel (x - t)) (ball x R) := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have hg := TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (s := -1)
    (by rw [hfin]; norm_num) x (R := R)
  simp only [Real.rpow_neg_one] at hg
  refine (integrable_norm_iff
    (by fun_prop : Measurable fun t ↦ o.biotSavartKernel (x - t)).aestronglyMeasurable).1 ?_
  simpa only [o.norm_biotSavartKernel, mul_inv] using hg.const_mul (2 * π)⁻¹

/-- The Biot–Savart kernel has norm integral `R` over the ball of radius `R` about its pole:
`∫ in ball x R, ‖K (x - t)‖ dt = R`. -/
theorem integral_norm_biotSavartKernel_sub_ball (x : E) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in ball x R, ‖o.biotSavartKernel (x - t)‖ = R := by
  have hfin : Module.finrank ℝ E = 2 := Fact.out
  have hd : 1 < Module.finrank ℝ E := by rw [hfin]; exact one_lt_two
  simp only [o.norm_biotSavartKernel, mul_inv]
  rw [integral_const_mul, TauCeti.integral_norm_sub_inv_ball hd hR x, hfin,
    TauCeti.volume_real_ball_of_finrank_eq_two hfin 0 zero_le_one]
  norm_num
  field_simp

/-- Near the pole the integrand of the velocity of a vorticity with `|ω| ≤ M` is integrable, with
`∫ in ball x R, ‖ω t • K (x - t)‖ dt ≤ M R`. -/
theorem integrableOn_ball_smul_biotSavartKernel (hω : Integrable ω)
    (hM : ∀ᵐ y, ‖ω y‖ ≤ M) (x : E) {R : ℝ} (hR : 0 ≤ R) :
    IntegrableOn (fun t ↦ ω t • o.biotSavartKernel (x - t)) (ball x R) ∧
      ∫ t in ball x R, ‖ω t • o.biotSavartKernel (x - t)‖ ≤ M * R := by
  have hg := (o.integrableOn_biotSavartKernel_sub_ball x R).norm.const_mul M
  have hle : ∀ᵐ t ∂volume.restrict (ball x R),
      ‖ω t • o.biotSavartKernel (x - t)‖ ≤ M * ‖o.biotSavartKernel (x - t)‖ :=
    ae_restrict_of_ae <| hM.mono fun t ht ↦ by
      rw [norm_smul]
      gcongr
  have hF : IntegrableOn (fun t ↦ ω t • o.biotSavartKernel (x - t)) (ball x R) :=
    Integrable.mono' hg (o.aestronglyMeasurable_smul_biotSavartKernel hω x).restrict hle
  refine ⟨hF, ?_⟩
  calc ∫ t in ball x R, ‖ω t • o.biotSavartKernel (x - t)‖
      ≤ ∫ t in ball x R, M * ‖o.biotSavartKernel (x - t)‖ := integral_mono_ae hF.norm hg hle
    _ = M * R := by rw [integral_const_mul, o.integral_norm_biotSavartKernel_sub_ball x hR]

/-- Away from the pole the integrand is integrable, with
`∫ in (ball x R)ᶜ ≤ (2π R)⁻¹ ∫ |ω|`. -/
private lemma integrableOn_compl_ball_smul_biotSavartKernel (hω : Integrable ω) (x : E) {R : ℝ}
    (hR : 0 < R) :
    IntegrableOn (fun t ↦ ω t • o.biotSavartKernel (x - t)) (ball x R)ᶜ ∧
      ∫ t in (ball x R)ᶜ, ‖ω t • o.biotSavartKernel (x - t)‖ ≤
        (2 * π * R)⁻¹ * ∫ t, ‖ω t‖ := by
  have hg := hω.norm.const_mul (2 * π * R)⁻¹
  have hle : ∀ᵐ t ∂volume.restrict (ball x R)ᶜ,
      ‖ω t • o.biotSavartKernel (x - t)‖ ≤ (2 * π * R)⁻¹ * ‖ω t‖ := by
    refine (ae_restrict_iff' measurableSet_ball.compl).2 (ae_of_all _ fun t ht ↦ ?_)
    have ht : R ≤ ‖x - t‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact not_lt.1 ht
    rw [norm_smul, o.norm_biotSavartKernel, mul_comm]
    gcongr
  have hF : IntegrableOn (fun t ↦ ω t • o.biotSavartKernel (x - t)) (ball x R)ᶜ :=
    Integrable.mono' hg.integrableOn (o.aestronglyMeasurable_smul_biotSavartKernel hω x).restrict
      hle
  refine ⟨hF, ?_⟩
  calc ∫ t in (ball x R)ᶜ, ‖ω t • o.biotSavartKernel (x - t)‖
      ≤ ∫ t in (ball x R)ᶜ, (2 * π * R)⁻¹ * ‖ω t‖ := integral_mono_ae hF.norm hg.integrableOn hle
    _ ≤ ∫ t, (2 * π * R)⁻¹ * ‖ω t‖ :=
        setIntegral_le_integral hg (ae_of_all _ fun t ↦ by positivity)
    _ = (2 * π * R)⁻¹ * ∫ t, ‖ω t‖ := integral_const_mul _ _

/-- **The Biot–Savart integral converges absolutely.** For a vorticity `ω ∈ L¹ ∩ L^∞`, the
integral `(K ⋆ ω)(x) = ∫ ω y • K (x - y) dy` converges absolutely at every point `x`. -/
theorem convolutionExistsAt_biotSavartKernel (hω : Integrable ω) (hM : ∀ᵐ y, ‖ω y‖ ≤ M)
    (x : E) : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ) volume := by
  have h := (o.integrableOn_ball_smul_biotSavartKernel hω hM x zero_le_one).1.union
    (o.integrableOn_compl_ball_smul_biotSavartKernel hω x one_pos).1
  rw [union_compl_self, integrableOn_univ] at h
  simpa [ConvolutionExistsAt] using h

/-- If the Biot–Savart integral of `ω` converges at `x`, then `ω` is integrable on the closed disc
of radius `‖x‖`, on which `‖K (x - y)‖ ≥ 1 / (4π ‖x‖)` away from `y = x`, hence almost
everywhere. -/
theorem integrableOn_closedBall_of_convolutionExistsAt {x : E}
    (h : ConvolutionExistsAt ω o.biotSavartKernel x (lsmul ℝ ℝ)) :
    IntegrableOn ω (closedBall 0 ‖x‖) := by
  have := Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  -- Off `y = x`, `ω y = (2π ‖x - y‖)² ⟪K (x - y), ω y • K (x - y)⟫`, and on the disc the factor
  -- `(2π ‖x - y‖)² ‖K (x - y)‖ = 2π ‖x - y‖` is at most `4π ‖x‖`.
  set g : E → E := fun y ↦ ω y • o.biotSavartKernel (x - y)
  have hg : Integrable g := by simpa only [lsmul_apply] using h.integrable
  set h₀ : E → ℝ := fun y ↦ (2 * π * ‖x - y‖) ^ 2 * inner ℝ (o.biotSavartKernel (x - y)) (g y)
  have hω : h₀ =ᵐ[volume] ω := by
    filter_upwards [Measure.ae_ne volume x] with y hy
    have hxy : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy.symm)
    simp only [h₀, g, inner_smul_right, real_inner_self_eq_norm_sq, norm_biotSavartKernel]
    field_simp
  refine (Integrable.mono' ((hg.norm.const_mul (4 * π * ‖x‖)).integrableOn) ?_ ?_).congr
    hω.restrict
  · have hc : Continuous fun y : E ↦ (2 * π * ‖x - y‖) ^ 2 := by fun_prop
    have hK : Measurable fun y : E ↦ o.biotSavartKernel (x - y) := by fun_prop
    exact (hc.aestronglyMeasurable.mul
      (AEStronglyMeasurable.inner hK.aestronglyMeasurable hg.aestronglyMeasurable)).restrict
  · refine (ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun y hy ↦ ?_)
    have hy' : ‖x - y‖ ≤ 2 * ‖x‖ := by
      rw [mem_closedBall, dist_zero_right] at hy
      linarith [norm_sub_le x y]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * π * ‖x - y‖) ^ 2 * |inner ℝ (o.biotSavartKernel (x - y)) (g y)|
        ≤ (2 * π * ‖x - y‖) ^ 2 * ((2 * π * ‖x - y‖)⁻¹ * ‖g y‖) := by
          gcongr
          exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_biotSavartKernel])
      _ = 2 * π * ‖g y‖ * ‖x - y‖ := by
          rcases eq_or_ne ‖x - y‖ 0 with h0 | h0
          · simp [h0]
          · field_simp
      _ ≤ 2 * π * ‖g y‖ * (2 * ‖x‖) := by gcongr
      _ = 4 * π * ‖x‖ * ‖g y‖ := by ring

/-- The velocity of a vorticity `ω ∈ L¹ ∩ L^∞` with `|ω| ≤ M` is bounded at every point by
`M R + (2π R)⁻¹ ∫ |ω|`, for every radius `R > 0`. -/
private lemma norm_convolution_biotSavartKernel_le_add (hω : Integrable ω)
    (hM : ∀ᵐ y, ‖ω y‖ ≤ M) (x : E) {R : ℝ} (hR : 0 < R) :
    ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖ ≤ M * R + (2 * π * R)⁻¹ * ∫ t, ‖ω t‖ := by
  have hF := (o.convolutionExistsAt_biotSavartKernel hω hM x).integrable
  rw [convolution_lsmul]
  calc ‖∫ t, ω t • o.biotSavartKernel (x - t)‖
      ≤ ∫ t, ‖ω t • o.biotSavartKernel (x - t)‖ := norm_integral_le_integral_norm _
    _ = (∫ t in ball x R, ‖ω t • o.biotSavartKernel (x - t)‖) +
          ∫ t in (ball x R)ᶜ, ‖ω t • o.biotSavartKernel (x - t)‖ :=
        (integral_add_compl measurableSet_ball hF.norm).symm
    _ ≤ M * R + (2 * π * R)⁻¹ * ∫ t, ‖ω t‖ :=
        add_le_add (o.integrableOn_ball_smul_biotSavartKernel hω hM x hR.le).2
          (o.integrableOn_compl_ball_smul_biotSavartKernel hω x hR).2

/-- If the vorticity vanishes almost everywhere, so does its velocity. -/
private lemma convolution_biotSavartKernel_eq_zero (hω : ω =ᵐ[volume] 0) (x : E) :
    (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x = 0 := by
  rw [convolution_lsmul]
  exact integral_eq_zero_of_ae (hω.mono fun t ht ↦ by simp [ht])

/-- **The velocity of a bounded integrable vorticity is bounded.** For a vorticity
`ω ∈ L¹ ∩ L^∞` with `|ω| ≤ M` almost everywhere, the velocity `u = K ⋆ ω` satisfies
`‖u x‖ ≤ √(2 ‖ω‖₁ M / π)` at every point `x`. -/
theorem norm_convolution_biotSavartKernel_le (hω : Integrable ω) (hM : ∀ᵐ y, ‖ω y‖ ≤ M)
    (x : E) :
    ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖ ≤ √(2 * (∫ y, ‖ω y‖) * M / π) := by
  set A := ∫ y, ‖ω y‖
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  by_cases hpos : 0 < A ∧ 0 < M
  · obtain ⟨hA, hM0⟩ := hpos
    set R := √(A / (2 * π * M))
    have hR2 : R ^ 2 = A / (2 * π * M) := Real.sq_sqrt (by positivity)
    have hR : 0 < R := Real.sqrt_pos.2 (by positivity)
    refine (o.norm_convolution_biotSavartKernel_le_add hω hM x hR).trans ?_
    have hkey : M * R + (2 * π * R)⁻¹ * A = A / (π * R) := by
      field_simp
      rw [hR2]
      field_simp
      ring
    rw [hkey, Real.le_sqrt (by positivity) (by positivity), div_pow, mul_pow, hR2]
    field_simp
    exact le_rfl
  · -- Otherwise `ω` vanishes almost everywhere, and so does the velocity.
    have hzero : ω =ᵐ[volume] 0 := by
      rcases not_and_or.1 hpos with hA0 | hM0
      · have hA0 : A = 0 := le_antisymm (not_lt.1 hA0) hA
        filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hω.norm).1 hA0]
          with y hy
        simpa using hy
      · filter_upwards [hM] with y hy
        exact norm_le_zero_iff.1 (hy.trans (not_lt.1 hM0))
    rw [o.convolution_biotSavartKernel_eq_zero hzero, norm_zero]
    exact Real.sqrt_nonneg _

/-! ### The log-Lipschitz modulus -/

/-- Near `x`, the two kernels are integrated separately:
`∫ in closedBall x (2r), ‖ω z • K (x - z) - ω z • K (y - z)‖ ≤ 7 M r` with `r = dist x y`. -/
private lemma integral_closedBall_norm_sub_le (hω : Integrable ω) (hM : ∀ᵐ y, ‖ω y‖ ≤ M)
    {x y : E} (hxy : x ≠ y) :
    ∫ z in closedBall x (2 * dist x y),
        ‖ω z • o.biotSavartKernel (x - z) - ω z • o.biotSavartKernel (y - z)‖ ≤
      7 * M * dist x y := by
  have hr : 0 < dist x y := dist_pos.2 hxy
  have hFx := (o.convolutionExistsAt_biotSavartKernel hω hM x).integrable
  have hFy := (o.convolutionExistsAt_biotSavartKernel hω hM y).integrable
  obtain ⟨hx3, hx3'⟩ := o.integrableOn_ball_smul_biotSavartKernel hω hM x (R := 3 * dist x y)
    (by positivity)
  obtain ⟨hy4, hy4'⟩ := o.integrableOn_ball_smul_biotSavartKernel hω hM y (R := 4 * dist x y)
    (by positivity)
  have hsubx : closedBall x (2 * dist x y) ⊆ ball x (3 * dist x y) :=
    closedBall_subset_ball (by linarith)
  have hsuby : closedBall x (2 * dist x y) ⊆ ball y (4 * dist x y) :=
    closedBall_subset_ball' (by linarith)
  calc ∫ z in closedBall x (2 * dist x y),
        ‖ω z • o.biotSavartKernel (x - z) - ω z • o.biotSavartKernel (y - z)‖
      ≤ ∫ z in closedBall x (2 * dist x y),
          (‖ω z • o.biotSavartKernel (x - z)‖ + ‖ω z • o.biotSavartKernel (y - z)‖) :=
        integral_mono (hFx.sub hFy).norm.integrableOn
          (hFx.norm.add hFy.norm).integrableOn fun z ↦ norm_sub_le _ _
    _ = (∫ z in closedBall x (2 * dist x y), ‖ω z • o.biotSavartKernel (x - z)‖) +
          ∫ z in closedBall x (2 * dist x y), ‖ω z • o.biotSavartKernel (y - z)‖ :=
        integral_add hFx.norm.integrableOn hFy.norm.integrableOn
    _ ≤ (∫ z in ball x (3 * dist x y), ‖ω z • o.biotSavartKernel (x - z)‖) +
          ∫ z in ball y (4 * dist x y), ‖ω z • o.biotSavartKernel (y - z)‖ :=
        add_le_add
          (setIntegral_mono_set hx3.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall hsubx))
          (setIntegral_mono_set hy4.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall hsuby))
    _ ≤ M * (3 * dist x y) + M * (4 * dist x y) := add_le_add hx3' hy4'
    _ = 7 * M * dist x y := by ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Away from `x`, the difference of the kernels is at most `r / (π ‖x - z‖²)`, with
`r = dist x y`. -/
private lemma norm_smul_sub_smul_le {x y z : E} (hz : 2 * dist x y ≤ dist z x) :
    ‖ω z • o.biotSavartKernel (x - z) - ω z • o.biotSavartKernel (y - z)‖ ≤
      ‖ω z‖ * (dist x y / π * (‖x - z‖ ^ 2)⁻¹) := by
  have hsub : (x - z) - (y - z) = x - y := sub_sub_sub_cancel_right x y z
  have h := o.norm_biotSavartKernel_sub_le (by
    rw [hsub, ← dist_eq_norm, ← dist_eq_norm, dist_comm x z]
    exact hz)
  rw [hsub, ← dist_eq_norm x y] at h
  rw [← smul_sub, norm_smul]
  gcongr
  exact h.trans_eq (by ring)

/-- The integral of the difference of the integrands of the velocity at `x` and at `y` is at
most `7 M r + 2 M r log⁺ (1 / r) + (r / π) ∫ |ω|`, with `r = dist x y`: split it at the radius
`2r` around `x`. -/
private lemma integral_norm_smul_sub_smul_le (hω : Integrable ω) (hM : ∀ᵐ y, ‖ω y‖ ≤ M)
    {x y : E} (hxy : x ≠ y) :
    ∫ z, ‖ω z • o.biotSavartKernel (x - z) - ω z • o.biotSavartKernel (y - z)‖ ≤
      7 * M * dist x y + (2 * M * dist x y * log⁺ (dist x y)⁻¹ +
        dist x y / π * ∫ z, ‖ω z‖) := by
  have hF : Integrable fun z ↦
      ‖ω z • o.biotSavartKernel (x - z) - ω z • o.biotSavartKernel (y - z)‖ :=
    ((o.convolutionExistsAt_biotSavartKernel hω hM x).integrable.sub
      (o.convolutionExistsAt_biotSavartKernel hω hM y).integrable).norm
  obtain ⟨hW, hW'⟩ :=
    TauCeti.integrableOn_compl_closedBall_norm_mul_inv_sq hω hM x (dist_pos.2 hxy)
  rw [← integral_add_compl measurableSet_closedBall hF]
  refine add_le_add (o.integral_closedBall_norm_sub_le hω hM hxy) (le_trans ?_ hW')
  refine setIntegral_mono_on hF.integrableOn hW measurableSet_closedBall.compl fun z hz ↦ ?_
  exact o.norm_smul_sub_smul_le (not_le.1 hz).le

/-- **The weighted variation of the kernel.** For a vorticity `ω ∈ L¹ ∩ L^∞` with `|ω| ≤ M`
almost everywhere, the kernels centred at `x` and at `y` differ, in the mean weighted by `|ω|`, by
`∫ |ω z| ‖K (x - z) - K (y - z)‖ dz ≤ 7 (‖ω‖₁ + M) ℓ(‖x - y‖)`, with the modulus
`ℓ(r) = r (1 + log⁺ (1 / r))`. This bounds the difference of the velocities `K ⋆ ω` at `x` and at
`y`, and it also bounds differences of velocities written in Lagrangian coordinates, where the
points `x` and `y` are the positions of two particles. -/
theorem integral_norm_mul_norm_biotSavartKernel_sub_le (hω : Integrable ω)
    (hM : ∀ᵐ y, ‖ω y‖ ≤ M) (x y : E) :
    ∫ z, ‖ω z‖ * ‖o.biotSavartKernel (x - z) - o.biotSavartKernel (y - z)‖ ≤
      7 * ((∫ z, ‖ω z‖) + M) * (dist x y * (1 + log⁺ (dist x y)⁻¹)) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  set A := ∫ z, ‖ω z‖
  set r := dist x y
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  have hM0 : 0 ≤ M := TauCeti.nonneg_of_ae_abs_le hM
  calc ∫ z, ‖ω z‖ * ‖o.biotSavartKernel (x - z) - o.biotSavartKernel (y - z)‖
      = ∫ z, ‖ω z • o.biotSavartKernel (x - z) - ω z • o.biotSavartKernel (y - z)‖ := by
        simp only [← smul_sub, norm_smul]
    _ ≤ 7 * M * r + (2 * M * r * log⁺ r⁻¹ + r / π * A) :=
        o.integral_norm_smul_sub_smul_le hω hM hxy
    _ ≤ 7 * (A + M) * (r * (1 + log⁺ r⁻¹)) :=
        TauCeti.seven_mul_add_le_mul_one_add_posLog_inv hA hM0 dist_nonneg

/-- **The velocity of a bounded integrable vorticity is log-Lipschitz.** For a vorticity
`ω ∈ L¹ ∩ L^∞` with `|ω| ≤ M` almost everywhere, the velocity `u = K ⋆ ω` satisfies
`‖u x - u y‖ ≤ 7 (‖ω‖₁ + M) ℓ(‖x - y‖)` for all `x, y`, with the modulus
`ℓ(r) = r (1 + log⁺ (1 / r))`, equal to `r (1 - log r)` for `r < 1` and to `r` for `r ≥ 1`. -/
theorem norm_convolution_biotSavartKernel_sub_le (hω : Integrable ω) (hM : ∀ᵐ y, ‖ω y‖ ≤ M)
    (x y : E) :
    ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x - (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y‖ ≤
      7 * ((∫ z, ‖ω z‖) + M) * (dist x y * (1 + log⁺ (dist x y)⁻¹)) := by
  calc ‖(ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x - (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y‖
      = ‖∫ z, (ω z • o.biotSavartKernel (x - z) - ω z • o.biotSavartKernel (y - z))‖ := by
        rw [convolution_def, convolution_def,
          ← integral_sub (o.convolutionExistsAt_biotSavartKernel hω hM x).integrable
            (o.convolutionExistsAt_biotSavartKernel hω hM y).integrable]
        simp only [lsmul_apply]
    _ ≤ ∫ z, ‖ω z • o.biotSavartKernel (x - z) - ω z • o.biotSavartKernel (y - z)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ z, ‖ω z‖ * ‖o.biotSavartKernel (x - z) - o.biotSavartKernel (y - z)‖ := by
        simp only [← smul_sub, norm_smul]
    _ ≤ 7 * ((∫ z, ‖ω z‖) + M) * (dist x y * (1 + log⁺ (dist x y)⁻¹)) :=
        o.integral_norm_mul_norm_biotSavartKernel_sub_le hω hM x y

/-- The velocity of a vorticity `ω ∈ L¹ ∩ L^∞` with `|ω| ≤ M` almost everywhere is log-Lipschitz
with constant `7 (‖ω‖₁ + M)`. -/
theorem logLipschitzWith_convolution_biotSavartKernel (hω : Integrable ω)
    (hM : ∀ᵐ y, ‖ω y‖ ≤ M) :
    TauCeti.LogLipschitzWith (7 * ((∫ z, ‖ω z‖) + M)).toNNReal
      (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) := by
  refine TauCeti.logLipschitzWith_iff.2 fun x y hxy ↦ ?_
  have hlog : log⁺ (dist x y)⁻¹ = -log (dist x y) := by
    rw [posLog_apply, log_inv, max_eq_right (neg_nonneg.2 (log_nonpos dist_nonneg hxy))]
  have h := o.norm_convolution_biotSavartKernel_sub_le hω hM x y
  rw [hlog, ← sub_eq_add_neg, ← dist_eq_norm] at h
  refine h.trans (mul_le_mul_of_nonneg_right (le_coe_toNNReal _) ?_)
  exact mul_nonneg dist_nonneg (by linarith [log_nonpos dist_nonneg hxy])

/-- The velocities of two vorticities in `L¹ ∩ L^∞` differ at every point by at most
`√(2 ‖ω₁ - ω₂‖₁ (M₁ + M₂) / π)`, where `|ωᵢ| ≤ Mᵢ` almost everywhere. -/
theorem norm_convolution_biotSavartKernel_sub_le_sqrt {ω₁ ω₂ : E → ℝ} {M₁ M₂ : ℝ}
    (hω₁ : Integrable ω₁) (hω₂ : Integrable ω₂) (hM₁ : ∀ᵐ y, ‖ω₁ y‖ ≤ M₁)
    (hM₂ : ∀ᵐ y, ‖ω₂ y‖ ≤ M₂) (x : E) :
    ‖(ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x - (ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x‖ ≤
      √(2 * (∫ y, ‖ω₁ y - ω₂ y‖) * (M₁ + M₂) / π) := by
  have h := o.norm_convolution_biotSavartKernel_le (hω₁.sub hω₂) (M := M₁ + M₂) (by
    filter_upwards [hM₁, hM₂] with y h₁ h₂ using (norm_sub_le _ _).trans (add_le_add h₁ h₂)) x
  have hsub : ((ω₁ - ω₂) ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x =
      (ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x - (ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x := by
    simp only [convolution_def]
    rw [← integral_sub (o.convolutionExistsAt_biotSavartKernel hω₁ hM₁ x).integrable
      (o.convolutionExistsAt_biotSavartKernel hω₂ hM₂ x).integrable]
    simp
  rwa [hsub] at h

/-- If a vorticity depends continuously in `L¹` on a parameter and is uniformly bounded, then its
velocity at each point depends continuously on the parameter. -/
theorem continuousOn_convolution_biotSavartKernel {T : Type*} [TopologicalSpace T] {S : Set T}
    {w : T → E → ℝ} (hw : ∀ s ∈ S, Integrable (w s)) (hM : ∀ s ∈ S, ∀ᵐ y, ‖w s y‖ ≤ M)
    (hcont : ∀ s ∈ S, Filter.Tendsto (fun r ↦ ∫ y, ‖w r y - w s y‖) (𝓝[S] s) (𝓝 0)) (x : E) :
    ContinuousOn (fun s ↦ (w s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) S := by
  intro s hs
  have hlim : Filter.Tendsto (fun r ↦ √(2 * (∫ y, ‖w r y - w s y‖) * (M + M) / π)) (𝓝[S] s)
      (𝓝 0) := by
    simpa using (((hcont s hs).const_mul 2).mul_const (M + M)).div_const π |>.sqrt
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact o.norm_convolution_biotSavartKernel_sub_le_sqrt (hw r hr) (hw s hs) (hM r hr) (hM s hs) x

end Velocity

end Orientation

namespace Complex

open scoped ComplexConjugate

attribute [local instance] Complex.finrank_real_complex_fact

/-- On `ℂ`, oriented by `Complex.orientation`, the Biot–Savart kernel is `i / (2π)` times the
conjugate of the Cauchy kernel: `K w = (i / (2π)) conj w⁻¹`. -/
theorem biotSavartKernel_eq_mul_conj_inv (w : ℂ) :
    Complex.orientation.biotSavartKernel w = I / (2 * π) * conj w⁻¹ := by
  rw [Orientation.biotSavartKernel_apply, Complex.rightAngleRotation, map_inv₀, inv_def, conj_conj,
    normSq_eq_norm_sq, norm_conj, real_smul]
  push_cast
  field_simp

end Complex

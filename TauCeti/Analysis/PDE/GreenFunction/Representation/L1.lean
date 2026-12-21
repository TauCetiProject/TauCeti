/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.GreenFunction.Representation.Ball.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.Scheffe

/-!
# The Green kernel of a ball as a continuous `L¹`-valued map

Let `B` be the unit ball of `ℝⁿ` and `G = TauCeti.ballGreenKernel n` its Dirichlet Green kernel.
This file proves that the map `x ↦ 1_B(x) G(x, ·)`, a function of the pole, is a continuous map of
`ℝⁿ` into `L¹(B)` (`TauCeti.continuous_ballGreenKernelL1`). For `n ≠ 2` its norm is the torsion
function of the ball, `‖G(x, ·)‖_{L¹(B)} = (1 - ‖x‖²) / (2n)` for `x ∈ B`
(`TauCeti.norm_ballGreenKernelL1`); in particular `G(x, ·) → 0` in `L¹(B)` as the pole `x` tends to
the unit sphere. As `G` is symmetric, this is the same as continuity of `y ↦ 1_B(y) G(·, y)`.

The motivation is Green potentials of measures. For a measure `ν` finite on the ball, the
`L¹(B)`-valued integral of `TauCeti.ballGreenKernelL1 n` against `ν` is the Green potential
`x ↦ ∫_B G(x, y) dν(y)` (`TauCeti.coeFn_integral_ballGreenKernelL1`), and more generally the
integral of `y ↦ f(y) 1_B(y) G(y, ·)` is the Green potential of `f ν`
(`TauCeti.coeFn_integral_smul_ballGreenKernelL1`). Boundedness and continuity of the map, with its
compact support, let such potentials pass to weak limits of the source measures. This is the step
needed for the Riesz representation `u = P[u] - ∫_B G(·, y) dμ_u(y)` of a subharmonic function `u`
with Riesz measure `μ_u`, obtained from the same formula for the mollifications of `u`.

The proof is Scheffé's lemma (`MeasureTheory.tendsto_integral_norm_of_norm_le_of_tendsto_integral`).
Outside dimension two the Green kernel is nonnegative on the ball, and it is continuous in the pole
off the diagonal. Its integral over the ball is the torsion function at every point of the closed
ball (`TauCeti.setIntegral_ballGreenKernel_eq`), which is continuous and vanishes on the sphere. So
pointwise convergence and convergence of the integrals give convergence in `L¹(B)`
(`TauCeti.tendsto_setIntegral_abs_ballGreenKernel_sub`). In dimension two `TauCeti.ballGreenKernel`
vanishes identically, and the Green kernel of the disk is `TauCeti.planarGreenKernelDisk`.

The same holds for the ball `B(c, R)` of any centre and radius, with Green kernel
`G_{c,R} = TauCeti.rescaledBallGreenKernel n c R`: the map `x ↦ 1_{B(c, R)}(x) G_{c,R}(x, ·)` is a
continuous map of `ℝⁿ` into `L¹(B(c, R))` with compact support
(`TauCeti.continuous_rescaledBallGreenKernelL1`,
`TauCeti.hasCompactSupport_rescaledBallGreenKernelL1`), and for `n ≠ 2` its norm is the torsion
function `(R² - ‖x - c‖²) / (2n)` of `B(c, R)` (`TauCeti.norm_rescaledBallGreenKernelL1`). These
follow from the unit ball by the substitution `z = R⁻¹ • (y - c)`, of Jacobian `R⁻ⁿ`
(`MeasureTheory.Measure.setIntegral_ball_comp_inv_smul_sub`), since
`G_{c,R}(x, y) = R^(2 - n) G(R⁻¹ • (x - c), R⁻¹ • (y - c))`
(`TauCeti.rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel`). For a measure `ν` finite on
`B(c, R)`, the `L¹(B(c, R))`-valued integral of the map against `ν` is the Green potential
`y ↦ ∫_{B(c, R)} G_{c,R}(x, y) dν(x)` (`TauCeti.coeFn_integral_rescaledBallGreenKernelL1`); this is
the form in which the Green potentials in the Riesz representation on `B(c, R)` are integrals of a
continuous compactly supported map against the Riesz measure.

The unit-ball map `TauCeti.ballGreenKernelL1 n` is the case `c = 0`, `R = 1` of
`TauCeti.rescaledBallGreenKernelL1`, and its lemmas are the corresponding specializations.

## Main declarations

* `TauCeti.tendsto_setIntegral_abs_ballGreenKernel_sub`: as the pole `x` tends to `x₀` in the
  closed ball, `∫_B |G(x, y) - G(x₀, y)| dy → 0`.
* `TauCeti.ballGreenKernelL1`: the map `x ↦ 1_B(x) G(x, ·)` from `ℝⁿ` to `L¹(B)`, with
  `TauCeti.coeFn_ballGreenKernelL1` and `TauCeti.ballGreenKernelL1_of_notMem_ball`.
* `TauCeti.norm_ballGreenKernelL1`: its norm is the torsion function on the ball.
* `TauCeti.continuous_ballGreenKernelL1`: it is continuous.
* `TauCeti.hasCompactSupport_ballGreenKernelL1`: it is supported in the closed ball.
* `TauCeti.coeFn_integral_smul_ballGreenKernelL1` and `TauCeti.coeFn_integral_ballGreenKernelL1`:
  its integrals against measures are Green potentials.
* `TauCeti.setIntegral_rescaledBallGreenKernel_eq`: for `n ≠ 2` and a pole in the closed ball
  `‖x - c‖ ≤ R`, the integral of `G_{c,R}(x, ·)` over `B(c, R)` is the torsion function of the
  ball.
* `TauCeti.tendsto_setIntegral_abs_rescaledBallGreenKernel_sub`: as the pole `x` tends to `x₀` in
  the closed ball `‖x - c‖ ≤ R`, `∫_{B(c, R)} |G_{c,R}(x, y) - G_{c,R}(x₀, y)| dy → 0`.
* `TauCeti.rescaledBallGreenKernelL1`: the map `x ↦ 1_{B(c, R)}(x) G_{c,R}(x, ·)` from `ℝⁿ` to
  `L¹(B(c, R))`, with `TauCeti.coeFn_rescaledBallGreenKernelL1` and
  `TauCeti.rescaledBallGreenKernelL1_of_notMem_ball`.
* `TauCeti.norm_rescaledBallGreenKernelL1`, `TauCeti.continuous_rescaledBallGreenKernelL1`,
  `TauCeti.hasCompactSupport_rescaledBallGreenKernelL1`: its norm is the torsion function of the
  ball, and it is continuous with compact support.
* `TauCeti.coeFn_integral_smul_rescaledBallGreenKernelL1`,
  `TauCeti.coeFn_integral_rescaledBallGreenKernelL1`: its integrals against measures are Green
  potentials on `B(c, R)`.
* `TauCeti.coeFn_integral_rescaledBallGreenKernelL1_subtype`,
  `TauCeti.coeFn_integral_ballGreenKernelL1_subtype`: the same for a measure on an open
  neighbourhood of the closed ball.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4 (Proposition 4.22,
  the Riesz representation on balls).
* H. Scheffé, *A useful convergence theorem for probability distributions*, Ann. Math. Statist.
  **18** (1947), 434–438.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}

/-- For a pole in the closed ball `‖x - c‖ ≤ R` the Green kernel of `B(c, R)` is nonnegative almost
everywhere on the ball. -/
private theorem ae_restrict_ball_nonneg_rescaledBallGreenKernel {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x - c‖ ≤ R) :
    ∀ᵐ y ∂(volume.restrict (ball c R)), 0 ≤ rescaledBallGreenKernel n c R x y := by
  rcases ((norm_nonneg _).trans hx).eq_or_lt' with rfl | hR
  · simp
  rcases hx.lt_or_eq with hx | hx
  swap
  · exact Eventually.of_forall fun y =>
      (rescaledBallGreenKernel_eq_zero_of_norm_sub_eq_left hR hx y).ge
  -- In dimensions zero and two the Green kernel vanishes.
  rcases eq_or_ne n 2 with rfl | hn
  · exact Eventually.of_forall fun y => by
      simp [rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel c hR]
  rcases n with _ | n
  · exact Eventually.of_forall fun y => by
      simp [rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel c hR]
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hyx
  exact (rescaledBallGreenKernel_pos hn hx (mem_ball_iff_norm.1 hy) hyx).le

/-- For a pole in the closed unit ball the Green kernel is nonnegative almost everywhere on the
ball. -/
private theorem ae_restrict_ball_nonneg_ballGreenKernel {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1) :
    ∀ᵐ y ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)), 0 ≤ ballGreenKernel n x y := by
  simpa only [rescaledBallGreenKernel_zero_one] using
    ae_restrict_ball_nonneg_rescaledBallGreenKernel (c := 0) (R := 1) (by rwa [sub_zero])

/-- For almost every `y` in the unit ball, `G(x, y) → G(x₀, y)` as the pole `x` tends to `x₀` in
the closed ball: off the pole, `G(·, y) = G(y, ·)` is harmonic, hence continuous, at `x₀`. -/
private theorem ae_restrict_ball_tendsto_ballGreenKernel [Nontrivial (EuclideanSpace ℝ (Fin n))]
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ 1) :
    ∀ᵐ y ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)),
      Tendsto (fun x => ballGreenKernel n x y) (𝓝[closedBall 0 1] x₀)
        (𝓝 (ballGreenKernel n x₀ y)) := by
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (Measure.ae_ne volume x₀)] with y hy hyx₀
  simp_rw [ballGreenKernel_comm _ y]
  exact ((harmonicAt_ballGreenKernel hyx₀.symm (norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos
    (norm_mul_norm_ne_one_of_norm_lt_one_of_norm_le_one (mem_ball_zero_iff.1 hy) hx₀))).1
    |>.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

/-- **The Green kernel of the unit ball is continuous in `L¹` in its pole.** As the pole `x` tends
to `x₀` within the closed unit ball, `G(x, ·) → G(x₀, ·)` in `L¹(B)`. For `x₀` on the unit sphere
`G(x₀, ·) = 0`, so this says `G(x, ·) → 0` in `L¹(B)` as `x` tends to the sphere. -/
theorem tendsto_setIntegral_abs_ballGreenKernel_sub {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ‖x₀‖ ≤ 1) :
    Tendsto (fun x => ∫ y in ball 0 1, |ballGreenKernel n x y - ballGreenKernel n x₀ y|)
      (𝓝[closedBall 0 1] x₀) (𝓝 0) := by
  rcases eq_or_ne n 2 with rfl | hn
  · simp_rw [ballGreenKernel_two, Pi.zero_apply, sub_self, abs_zero, integral_zero]
    exact tendsto_const_nhds
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hE | hE
  · simp_rw [Subsingleton.elim _ x₀, sub_self, abs_zero, integral_zero]
    exact tendsto_const_nhds
  have hmem : ∀ᶠ x in 𝓝[closedBall 0 1] x₀, ‖x‖ ≤ 1 :=
    eventually_nhdsWithin_of_forall fun x hx => mem_closedBall_zero_iff.1 hx
  have hint : ∀ {x : EuclideanSpace ℝ (Fin n)}, ‖x‖ ≤ 1 →
      ∫ y in ball 0 1, ballGreenKernel n x y + ballGreenKernel n x₀ y =
        PDE.ballTorsionFunction (Fin n) x + PDE.ballTorsionFunction (Fin n) x₀ := fun hx => by
    rw [integral_add (integrableOn_ballGreenKernel hx) (integrableOn_ballGreenKernel hx₀),
      setIntegral_ballGreenKernel_eq hn hx, setIntegral_ballGreenKernel_eq hn hx₀]
  have hT : Continuous (PDE.ballTorsionFunction (Fin n)) :=
    (PDE.contDiff_ballTorsionFunction (k := 0)).continuous
  have hlim := ae_restrict_ball_tendsto_ballGreenKernel hx₀
  -- Scheffé's lemma, with `|G(x, ·) - G(x₀, ·)| ≤ G(x, ·) + G(x₀, ·)`: the dominating functions
  -- converge pointwise, and their integrals, values of the torsion function, converge too.
  simpa only [Real.norm_eq_abs] using tendsto_integral_norm_of_norm_le_of_tendsto_integral
    (μ := volume.restrict (ball 0 1)) (l := 𝓝[closedBall 0 1] x₀)
    (f := fun x y => ballGreenKernel n x y - ballGreenKernel n x₀ y)
    (g := fun x y => ballGreenKernel n x y + ballGreenKernel n x₀ y)
    (G := fun y => ballGreenKernel n x₀ y + ballGreenKernel n x₀ y)
    (hmem.mono fun x hx =>
      ((integrableOn_ballGreenKernel hx).sub
        (integrableOn_ballGreenKernel hx₀)).aestronglyMeasurable)
    (hmem.mono fun x hx => (integrableOn_ballGreenKernel hx).add (integrableOn_ballGreenKernel hx₀))
    ((integrableOn_ballGreenKernel hx₀).add (integrableOn_ballGreenKernel hx₀))
    (hmem.mono fun x hx => by
      filter_upwards [ae_restrict_ball_nonneg_ballGreenKernel hx,
        ae_restrict_ball_nonneg_ballGreenKernel hx₀] with y h₁ h₂
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      constructor <;> linarith)
    (hlim.mono fun y hy => by simpa only [sub_self] using hy.sub_const (ballGreenKernel n x₀ y))
    (hlim.mono fun y hy => hy.add_const _)
    (by
      rw [hint hx₀]
      exact (hT.continuousWithinAt.tendsto.add tendsto_const_nhds).congr'
        (hmem.mono fun x hx => (hint hx).symm))


/-! ### The Green kernel of a ball of any centre and radius -/

/-- **The integral of the Green kernel of `B(c, R)` is the torsion function of the ball.** Let
`n ≠ 2`. For a pole `x` in the closed ball `‖x - c‖ ≤ R`,
`∫_{B(c, R)} G_{c,R}(x, y) dy = (R² - ‖x - c‖²) / (2n)`, the solution of `-Δv = 1` in `B(c, R)`
vanishing on the sphere. -/
theorem setIntegral_rescaledBallGreenKernel_eq (hn : n ≠ 2) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x - c‖ ≤ R) :
    ∫ y in ball c R, rescaledBallGreenKernel n c R x y = (R ^ 2 - ‖x - c‖ ^ 2) / (2 * n) := by
  rcases ((norm_nonneg _).trans hx).eq_or_lt' with rfl | hR
  · simp [le_antisymm hx (norm_nonneg _)]
  have hσx : ‖R⁻¹ • (x - c)‖ ≤ 1 := (norm_inv_smul_le_iff hR).2 (by rwa [mul_one])
  -- The scaling factor `R^(2 - n)` of the kernel and the Jacobian `Rⁿ` combine to `R²`.
  have hRn : R ^ (2 - (n : ℝ)) * R ^ n = R ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR, sub_add_cancel, Real.rpow_two]
  simp_rw [rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel c hR x]
  rw [integral_const_mul, Measure.setIntegral_ball_comp_inv_smul_sub volume
    (ballGreenKernel n (R⁻¹ • (x - c))) c hR, setIntegral_ballGreenKernel_eq hn hσx]
  simp only [PDE.ballTorsionFunction_apply, finrank_euclideanSpace_fin, Fintype.card_fin,
    smul_eq_mul, ← mul_assoc, hRn, norm_inv_smul_of_nonneg hR.le]
  field_simp

/-- **The Green kernel of `B(c, R)` is continuous in `L¹` in its pole.** As the pole `x` tends to
`x₀` within the closed ball `‖x - c‖ ≤ R`, `G_{c,R}(x, ·) → G_{c,R}(x₀, ·)` in `L¹(B(c, R))`. For
`x₀` on the sphere `G_{c,R}(x₀, ·) = 0`, so this says `G_{c,R}(x, ·) → 0` in `L¹(B(c, R))` as `x`
tends to the sphere. -/
theorem tendsto_setIntegral_abs_rescaledBallGreenKernel_sub {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ‖x₀ - c‖ ≤ R) :
    Tendsto (fun x => ∫ y in ball c R,
        |rescaledBallGreenKernel n c R x y - rescaledBallGreenKernel n c R x₀ y|)
      (𝓝[closedBall c R] x₀) (𝓝 0) := by
  rcases ((norm_nonneg _).trans hx₀).eq_or_lt' with rfl | hR
  · simp_rw [ball_zero, Measure.restrict_empty, integral_zero_measure]
    exact tendsto_const_nhds
  -- Read the kernel in the coordinates `σ(x) = R⁻¹ • (x - c)` of the unit ball.
  set σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => R⁻¹ • (x - c)
  have hσ : Tendsto σ (𝓝[closedBall c R] x₀) (𝓝[closedBall 0 1] (σ x₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous σ).tendsto x₀).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx =>
        (inv_smul_sub_mem_closedBall_zero_iff hR).2 (by rwa [mul_one])⟩
  have hσx₀ : ‖σ x₀‖ ≤ 1 := (norm_inv_smul_le_iff hR).2 (by rwa [mul_one])
  have hpos : 0 < R ^ (2 - (n : ℝ)) := Real.rpow_pos_of_pos hR _
  have heq (x : EuclideanSpace ℝ (Fin n)) :
      ∫ y in ball c R, |rescaledBallGreenKernel n c R x y - rescaledBallGreenKernel n c R x₀ y| =
        R ^ (2 - (n : ℝ)) * R ^ n *
          ∫ z in ball 0 1, |ballGreenKernel n (σ x) z - ballGreenKernel n (σ x₀) z| := by
    simp_rw [rescaledBallGreenKernel_eq_rpow_mul_ballGreenKernel c hR, ← mul_sub, abs_mul,
      abs_of_pos hpos]
    rw [integral_const_mul, Measure.setIntegral_ball_comp_inv_smul_sub volume
      (fun z => |ballGreenKernel n (σ x) z - ballGreenKernel n (σ x₀) z|) c hR,
      finrank_euclideanSpace_fin, smul_eq_mul, mul_assoc]
  simp_rw [heq]
  simpa only [mul_zero, Function.comp_def] using
    ((tendsto_setIntegral_abs_ballGreenKernel_sub hσx₀).comp hσ).const_mul
      (R ^ (2 - (n : ℝ)) * R ^ n)

/-- The function `1_{B(c, R)}(x) G_{c,R}(x, ·)` is integrable on `B(c, R)` for every pole `x`. -/
private theorem integrableOn_indicator_rescaledBallGreenKernel (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn ((ball c R).indicator (rescaledBallGreenKernel n c R) x) (ball c R) := by
  by_cases hx : x ∈ ball c R
  · rw [indicator_of_mem hx]
    exact integrableOn_rescaledBallGreenKernel (mem_ball_iff_norm.1 hx).le
  · rw [indicator_of_notMem hx]
    exact integrableOn_zero

/-- **The Green kernel of a ball as an `L¹`-valued map.** The map `x ↦ 1_{B(c, R)}(x) G_{c,R}(x, ·)`
from `ℝⁿ` to `L¹(B(c, R))`, where `G_{c,R} = TauCeti.rescaledBallGreenKernel n c R` is the Green
kernel of the ball `B(c, R)`. As `G_{c,R}` vanishes when the pole is on the sphere,
`1_{B(c, R)}(x) G_{c,R}(x, ·)` is `G_{c,R}(x, ·)` on the closed ball and `0` outside it. -/
noncomputable def rescaledBallGreenKernelL1 (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Lp ℝ 1 (volume.restrict (ball c R)) :=
  (integrableOn_indicator_rescaledBallGreenKernel x).toL1 _

/-- The element `TauCeti.rescaledBallGreenKernelL1 n c R x` of `L¹(B(c, R))` is the function
`1_{B(c, R)}(x) G_{c,R}(x, ·)`. -/
theorem coeFn_rescaledBallGreenKernelL1 (x : EuclideanSpace ℝ (Fin n)) :
    rescaledBallGreenKernelL1 n c R x =ᵐ[volume.restrict (ball c R)]
      (ball c R).indicator (rescaledBallGreenKernel n c R) x :=
  Integrable.coeFn_toL1 _

/-- For a pole in the closed ball `‖x - c‖ ≤ R`, `TauCeti.rescaledBallGreenKernelL1 n c R x` is
the function `G_{c,R}(x, ·)`. -/
theorem coeFn_rescaledBallGreenKernelL1_of_norm_sub_le {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x - c‖ ≤ R) :
    rescaledBallGreenKernelL1 n c R x =ᵐ[volume.restrict (ball c R)]
      rescaledBallGreenKernel n c R x := by
  rcases ((norm_nonneg _).trans hx).eq_or_lt' with rfl | hR
  · simp [EventuallyEq]
  refine (coeFn_rescaledBallGreenKernelL1 x).trans (Eventually.of_forall fun y => ?_)
  rcases hx.lt_or_eq with hx | hx
  · rw [indicator_of_mem (mem_ball_iff_norm.2 hx)]
  · rw [indicator_of_notMem fun h => (mem_ball_iff_norm.1 h).ne hx, Pi.zero_apply,
      rescaledBallGreenKernel_eq_zero_of_norm_sub_eq_left hR hx]

/-- Outside the open ball `B(c, R)`, `TauCeti.rescaledBallGreenKernelL1 n c R x` is zero. -/
@[simp]
theorem rescaledBallGreenKernelL1_of_notMem_ball {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ ball c R) : rescaledBallGreenKernelL1 n c R x = 0 := by
  refine Lp.ext_iff.2 ((coeFn_rescaledBallGreenKernelL1 x).trans ?_)
  rw [indicator_of_notMem hx]
  exact (Lp.coeFn_zero ..).symm

/-- **The `L¹` norm of the Green kernel of `B(c, R)` is the torsion function.** Let `n ≠ 2`. For a
pole `x` in the ball `B(c, R)`, `‖G_{c,R}(x, ·)‖_{L¹(B(c, R))} = (R² - ‖x - c‖²) / (2n)`, and
outside the ball the norm is `0`. -/
theorem norm_rescaledBallGreenKernelL1 (hn : n ≠ 2) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖rescaledBallGreenKernelL1 n c R x‖ =
      (ball c R).indicator (fun x => (R ^ 2 - ‖x - c‖ ^ 2) / (2 * n)) x := by
  by_cases hx : x ∈ ball c R
  swap
  · rw [rescaledBallGreenKernelL1_of_notMem_ball hx, indicator_of_notMem hx, norm_zero]
  have hx' := (mem_ball_iff_norm.1 hx).le
  rw [indicator_of_mem hx, L1.norm_eq_integral_norm,
    ← setIntegral_rescaledBallGreenKernel_eq hn hx']
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rescaledBallGreenKernelL1_of_norm_sub_le hx',
    ae_restrict_ball_nonneg_rescaledBallGreenKernel hx'] with y hy hy₀
  rw [hy, Real.norm_of_nonneg hy₀]

/-- **The Green kernel of a ball is a continuous `L¹`-valued map.** The map
`x ↦ 1_{B(c, R)}(x) G_{c,R}(x, ·)` from `ℝⁿ` to `L¹(B(c, R))` is continuous; in particular
`G_{c,R}(x, ·) → 0` in `L¹(B(c, R))` as `x` tends to the sphere. -/
theorem continuous_rescaledBallGreenKernelL1 (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Continuous (rescaledBallGreenKernelL1 n c R) := by
  -- The map is continuous on the closed ball, and it vanishes on the closed set `{R ≤ ‖x - c‖}`.
  have hcover : closedBall c R ∪ {x | R ≤ ‖x - c‖} = univ :=
    eq_univ_of_forall fun x => (le_total ‖x - c‖ R).imp mem_closedBall_iff_norm.2 id
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed (fun x₀ hx₀ => ?_)
    (continuousOn_const.congr fun x hx => rescaledBallGreenKernelL1_of_notMem_ball
      (fun h => (mem_ball_iff_norm.1 h).not_ge hx)) isClosed_closedBall
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hx₀' := mem_closedBall_iff_norm.1 hx₀
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine (tendsto_setIntegral_abs_rescaledBallGreenKernel_sub hx₀').congr'
    (eventually_nhdsWithin_of_forall fun x hx => ?_)
  dsimp only
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_rescaledBallGreenKernelL1_of_norm_sub_le (mem_closedBall_iff_norm.1 hx),
    coeFn_rescaledBallGreenKernelL1_of_norm_sub_le hx₀'] with y h₁ h₂
  rw [h₁, h₂, Real.dist_eq]

/-- The map `x ↦ 1_{B(c, R)}(x) G_{c,R}(x, ·)` is supported in the closed ball. -/
theorem tsupport_rescaledBallGreenKernelL1_subset (n : ℕ) (c : EuclideanSpace ℝ (Fin n))
    (R : ℝ) : tsupport (rescaledBallGreenKernelL1 n c R) ⊆ closedBall c R :=
  closure_minimal ((Function.support_subset_iff'.2 fun _ =>
    rescaledBallGreenKernelL1_of_notMem_ball).trans ball_subset_closedBall) isClosed_closedBall

/-- The map `x ↦ 1_{B(c, R)}(x) G_{c,R}(x, ·)` has compact support. -/
theorem hasCompactSupport_rescaledBallGreenKernelL1 (n : ℕ) (c : EuclideanSpace ℝ (Fin n))
    (R : ℝ) : HasCompactSupport (rescaledBallGreenKernelL1 n c R) :=
  (isCompact_closedBall c R).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_rescaledBallGreenKernelL1_subset n c R)

/-- If `f` is integrable on the ball `B(c, R)` for a measure `ν`, then
`x ↦ f(x) 1_{B(c, R)}(x) G_{c,R}(x, ·)` is an integrable `L¹(B(c, R))`-valued function for `ν`. -/
theorem integrable_smul_rescaledBallGreenKernelL1 {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f (ball c R) ν) :
    Integrable (fun x => f x • rescaledBallGreenKernelL1 n c R x) ν :=
  (hf.smul_continuousOn_of_subset (continuous_rescaledBallGreenKernelL1 n c R).continuousOn
    measurableSet_ball (isCompact_closedBall c R)
    ball_subset_closedBall).integrable_of_forall_notMem_eq_zero fun _ hx => by
    rw [rescaledBallGreenKernelL1_of_notMem_ball hx, smul_zero]

/-- **Green potentials of weighted measures on a ball as `L¹` functions.** Let `ν` be an s-finite
measure on `ℝⁿ` and `f` integrable on the ball `B(c, R)` for `ν`. The `L¹(B(c, R))`-valued
integral of `x ↦ f(x) 1_{B(c, R)}(x) G_{c,R}(x, ·)` against `ν` is the Green potential
`y ↦ ∫_{B(c, R)} G_{c,R}(x, y) f(x) dν(x)` of the measure `f ν` on `B(c, R)`. -/
theorem coeFn_integral_smul_rescaledBallGreenKernelL1 {ν : Measure (EuclideanSpace ℝ (Fin n))}
    [SFinite ν] {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f (ball c R) ν) :
    ⇑(∫ x, f x • rescaledBallGreenKernelL1 n c R x ∂ν) =ᵐ[volume.restrict (ball c R)]
      fun y => ∫ x in ball c R, rescaledBallGreenKernel n c R x y * f x ∂ν := by
  -- A jointly measurable representative of the integrand: `(x, y) ↦ 1_{B(c, R)}(x) f(x) G(x, y)`.
  have hXm : AEStronglyMeasurable
      (Function.uncurry fun x y => (ball c R).indicator f x * rescaledBallGreenKernel n c R x y)
      (ν.prod (volume.restrict (ball c R))) :=
    ((aestronglyMeasurable_indicator_iff measurableSet_ball).2
      hf.aestronglyMeasurable).comp_fst.mul
      (measurable_rescaledBallGreenKernel n c R).aestronglyMeasurable
  have heq : ∀ᵐ x ∂ν, ⇑(f x • rescaledBallGreenKernelL1 n c R x) =ᵐ[volume.restrict (ball c R)]
      fun y => (ball c R).indicator f x * rescaledBallGreenKernel n c R x y :=
    Eventually.of_forall fun x => by
      filter_upwards [Lp.coeFn_smul (f x) (rescaledBallGreenKernelL1 n c R x),
        coeFn_rescaledBallGreenKernelL1 x] with y h₁ h₂
      rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
      by_cases hx : x ∈ ball c R
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, Pi.zero_apply, mul_zero, zero_mul]
  refine ((integrable_smul_rescaledBallGreenKernelL1 hf).coeFn_integral_Lp hXm heq).mono
    fun y hy => ?_
  rw [hy]
  dsimp only
  rw [← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball c R
  · simp only [indicator_of_mem hx, mul_comm]
  · simp only [indicator_of_notMem hx, zero_mul]

/-- **Green potentials of measures on a ball as `L¹` functions.** Let `ν` be a measure on `ℝⁿ`,
finite on the ball `B(c, R)`. The `L¹(B(c, R))`-valued integral of
`x ↦ 1_{B(c, R)}(x) G_{c,R}(x, ·)` against `ν` is the Green potential
`y ↦ ∫_{B(c, R)} G_{c,R}(x, y) dν(x)` of the restriction of `ν` to `B(c, R)`. -/
theorem coeFn_integral_rescaledBallGreenKernelL1 {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : ν (ball c R) ≠ ∞) :
    ⇑(∫ x, rescaledBallGreenKernelL1 n c R x ∂ν) =ᵐ[volume.restrict (ball c R)]
      fun y => ∫ x in ball c R, rescaledBallGreenKernel n c R x y ∂ν := by
  -- The integrand vanishes outside the ball, so only the finite measure `ν.restrict (ball c R)`
  -- matters.
  have : IsFiniteMeasure (ν.restrict (ball c R)) := isFiniteMeasure_restrict.2 hν
  have h := coeFn_integral_smul_rescaledBallGreenKernelL1 (c := c) (R := R)
    (ν := ν.restrict (ball c R)) (f := fun _ => (1 : ℝ)) (integrableOn_const (measure_ne_top _ _))
  simp only [one_smul, mul_one, Measure.restrict_restrict_of_subset subset_rfl] at h
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun _ hx => rescaledBallGreenKernelL1_of_notMem_ball hx] at h

/-- **The Green potential of a measure on a neighbourhood of the closed ball `closedBall c R`.**
For a measure `ν` on an open `Ω` containing the closed ball `closedBall c R`, finite on compact
sets, the `L¹(B(c, R))`-valued integral `∫ 1_{B(c, R)}(t) G_{c,R}(t, ·) dν(t)` is the Green
potential `x ↦ ∫_{B(c, R)} G_{c,R}(x, t) dν(t)` of `ν` on `B(c, R)`. -/
theorem coeFn_integral_rescaledBallGreenKernelL1_subtype
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν] (hΩ : closedBall c R ⊆ Ω) :
    ⇑(∫ t, rescaledBallGreenKernelL1 n c R t ∂ν) =ᵐ[volume.restrict (ball c R)]
      fun x => ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball c R,
        rescaledBallGreenKernel n c R x t ∂ν := by
  -- The integral is the `L¹(B(c, R))`-valued integral against the image of `ν` in `ℝⁿ`, an
  -- s-finite measure since the open set `Ω` is σ-compact.
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have hval : AEMeasurable ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ν :=
    measurable_subtypeVal.aemeasurable
  have hmap : ∫ t, rescaledBallGreenKernelL1 n c R t ∂ν =
      ∫ x, rescaledBallGreenKernelL1 n c R x ∂(ν.map (↑)) :=
    (integral_map hval (continuous_rescaledBallGreenKernelL1 n c R).aestronglyMeasurable).symm
  have hK : IsCompact (((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' closedBall c R) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset fun x hx => ⟨⟨x, hΩ hx⟩, rfl⟩]
    exact isCompact_closedBall c R
  have hfin : ν.map (↑) (ball c R) ≠ ⊤ := by
    rw [Measure.map_apply measurable_subtypeVal measurableSet_ball]
    exact ((measure_mono (preimage_mono ball_subset_closedBall)).trans_lt
      hK.measure_lt_top).ne
  rw [hmap]
  filter_upwards [coeFn_integral_rescaledBallGreenKernelL1 hfin] with x hx
  simp_rw [hx, rescaledBallGreenKernel_comm c R _ x]
  rw [setIntegral_map measurableSet_ball
    (measurable_rescaledBallGreenKernel n c R).of_uncurry_left.aestronglyMeasurable hval]

/-! ### The unit ball -/

/-- The Green kernel of the unit ball, as the case `c = 0`, `R = 1` of the Green kernel of
`B(c, R)`. -/
private theorem rescaledBallGreenKernel_zero_one_eq :
    rescaledBallGreenKernel n 0 1 = ballGreenKernel n :=
  funext₂ rescaledBallGreenKernel_zero_one

/-- **The Green kernel of the unit ball as an `L¹`-valued map.** The map `x ↦ 1_B(x) G(x, ·)` from
`ℝⁿ` to `L¹(B)`, `B` the unit ball and `G = TauCeti.ballGreenKernel n` its Green kernel: the case
`c = 0`, `R = 1` of `TauCeti.rescaledBallGreenKernelL1`. As `G` vanishes when the pole is on the
sphere, `1_B(x) G(x, ·)` is `G(x, ·)` on the closed ball and `0` outside it. -/
noncomputable def ballGreenKernelL1 (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → Lp ℝ 1 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  rescaledBallGreenKernelL1 n 0 1

/-- The Green kernel of the unit ball as an `L¹`-valued map is the case `c = 0`, `R = 1` of
`TauCeti.rescaledBallGreenKernelL1`. -/
theorem ballGreenKernelL1_eq (n : ℕ) : ballGreenKernelL1 n = rescaledBallGreenKernelL1 n 0 1 :=
  (rfl)

/-- The element `TauCeti.ballGreenKernelL1 n x` of `L¹(B)` is the function `1_B(x) G(x, ·)`. -/
theorem coeFn_ballGreenKernelL1 (x : EuclideanSpace ℝ (Fin n)) :
    ballGreenKernelL1 n x =ᵐ[volume.restrict (ball 0 1)]
      (ball 0 1).indicator (ballGreenKernel n) x := by
  rw [ballGreenKernelL1_eq, ← rescaledBallGreenKernel_zero_one_eq]
  exact coeFn_rescaledBallGreenKernelL1 x

/-- For a pole in the closed unit ball, `TauCeti.ballGreenKernelL1 n x` is the function
`G(x, ·)`. -/
theorem coeFn_ballGreenKernelL1_of_norm_le_one {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    ballGreenKernelL1 n x =ᵐ[volume.restrict (ball 0 1)] ballGreenKernel n x := by
  rw [ballGreenKernelL1_eq, ← rescaledBallGreenKernel_zero_one_eq]
  exact coeFn_rescaledBallGreenKernelL1_of_norm_sub_le (by rwa [sub_zero])

/-- Outside the open unit ball, `TauCeti.ballGreenKernelL1 n x` is zero. -/
@[simp]
theorem ballGreenKernelL1_of_notMem_ball {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ ball 0 1) :
    ballGreenKernelL1 n x = 0 := by
  rw [ballGreenKernelL1_eq]
  exact rescaledBallGreenKernelL1_of_notMem_ball hx

/-- **The `L¹` norm of the Green kernel is the torsion function.** Let `n ≠ 2`. For a pole `x` in
the unit ball `B`, `‖G(x, ·)‖_{L¹(B)} = (1 - ‖x‖²) / (2n)`, and outside the ball the norm is `0`.
-/
theorem norm_ballGreenKernelL1 (hn : n ≠ 2) (x : EuclideanSpace ℝ (Fin n)) :
    ‖ballGreenKernelL1 n x‖ = (ball 0 1).indicator (PDE.ballTorsionFunction (Fin n)) x := by
  have hT : PDE.ballTorsionFunction (Fin n) = fun x => (1 ^ 2 - ‖x - 0‖ ^ 2) / (2 * n) :=
    funext fun x => by simp [PDE.ballTorsionFunction_apply]
  rw [hT, ballGreenKernelL1_eq]
  exact norm_rescaledBallGreenKernelL1 hn 0 1 x

/-- **The Green kernel of the unit ball is a continuous `L¹`-valued map.** The map
`x ↦ 1_B(x) G(x, ·)` from `ℝⁿ` to `L¹(B)` is continuous; in particular `G(x, ·) → 0` in `L¹(B)`
as `x` tends to the unit sphere. -/
theorem continuous_ballGreenKernelL1 (n : ℕ) : Continuous (ballGreenKernelL1 n) :=
  ballGreenKernelL1_eq n ▸ continuous_rescaledBallGreenKernelL1 n 0 1

/-- The map `x ↦ 1_B(x) G(x, ·)` is supported in the closed unit ball. -/
theorem tsupport_ballGreenKernelL1_subset (n : ℕ) :
    tsupport (ballGreenKernelL1 n) ⊆ closedBall 0 1 :=
  ballGreenKernelL1_eq n ▸ tsupport_rescaledBallGreenKernelL1_subset n 0 1

/-- The map `x ↦ 1_B(x) G(x, ·)` has compact support. -/
theorem hasCompactSupport_ballGreenKernelL1 (n : ℕ) : HasCompactSupport (ballGreenKernelL1 n) :=
  ballGreenKernelL1_eq n ▸ hasCompactSupport_rescaledBallGreenKernelL1 n 0 1

/-- If `f` is integrable on the unit ball `B` for a measure `ν`, then `x ↦ f(x) 1_B(x) G(x, ·)` is
an integrable `L¹(B)`-valued function for `ν`. -/
theorem integrable_smul_ballGreenKernelL1 {ν : Measure (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f (ball 0 1) ν) :
    Integrable (fun x => f x • ballGreenKernelL1 n x) ν :=
  ballGreenKernelL1_eq n ▸ integrable_smul_rescaledBallGreenKernelL1 hf

/-- **Green potentials of weighted measures as `L¹` functions.** Let `ν` be an s-finite measure on
`ℝⁿ` and `f` integrable on the unit ball `B` for `ν`. The `L¹(B)`-valued integral of
`x ↦ f(x) 1_B(x) G(x, ·)` against `ν` is the Green potential `y ↦ ∫_B G(y, x) f(x) dν(x)` of the
measure `f ν` on `B`. -/
theorem coeFn_integral_smul_ballGreenKernelL1 {ν : Measure (EuclideanSpace ℝ (Fin n))} [SFinite ν]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f (ball 0 1) ν) :
    ⇑(∫ x, f x • ballGreenKernelL1 n x ∂ν) =ᵐ[volume.restrict (ball 0 1)]
      fun y => ∫ x in ball 0 1, ballGreenKernel n y x * f x ∂ν := by
  rw [ballGreenKernelL1_eq]
  refine (coeFn_integral_smul_rescaledBallGreenKernelL1 hf).mono fun y hy => hy.trans ?_
  simp_rw [rescaledBallGreenKernel_zero_one_eq, ballGreenKernel_comm _ y]

/-- **Green potentials of measures as `L¹` functions.** Let `ν` be a measure on `ℝⁿ`, finite on the
unit ball `B`. The `L¹(B)`-valued integral of `x ↦ 1_B(x) G(x, ·)` against `ν` is the Green
potential `y ↦ ∫_B G(y, x) dν(x)` of the restriction of `ν` to `B`. -/
theorem coeFn_integral_ballGreenKernelL1 {ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hν : ν (ball 0 1) ≠ ∞) :
    ⇑(∫ x, ballGreenKernelL1 n x ∂ν) =ᵐ[volume.restrict (ball 0 1)]
      fun y => ∫ x in ball 0 1, ballGreenKernel n y x ∂ν := by
  rw [ballGreenKernelL1_eq]
  refine (coeFn_integral_rescaledBallGreenKernelL1 hν).mono fun y hy => hy.trans ?_
  simp_rw [rescaledBallGreenKernel_zero_one_eq, ballGreenKernel_comm _ y]

/-- **The Green potential of a measure on a neighbourhood of the closed ball.** For a measure `ν` on
an open `Ω` containing the closed unit ball, finite on compact sets, the `L¹(B)`-valued integral
`∫ 1_B(t) G(t, ·) dν(t)` is the Green potential `x ↦ ∫_B G(x, t) dν(t)` of `ν` on `B`. -/
theorem coeFn_integral_ballGreenKernelL1_subtype
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {ν : Measure Ω}
    [IsFiniteMeasureOnCompacts ν]
    (hΩ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Ω) :
    ⇑(∫ t, ballGreenKernelL1 n t ∂ν) =ᵐ[volume.restrict (ball 0 1)]
      fun x => ∫ t in ((↑) : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' ball 0 1,
        ballGreenKernel n x t ∂ν := by
  simpa only [ballGreenKernelL1_eq, rescaledBallGreenKernel_zero_one] using
    coeFn_integral_rescaledBallGreenKernelL1_subtype (ν := ν) hΩ

end TauCeti

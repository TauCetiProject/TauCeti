/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.EulerTransformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Inversion
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# Linear transformations and connection formulas of the Gauss function on the cut plane

Write `𝐅(a, b; c; z) = Complex.regularizedGaussHypergeometric a b c z` for the principal branch of
the regularized Gauss function on the cut plane `1 - z ∈ slitPlane`. This file proves the Euler
and Pfaff transformations on the cut plane, the four basic connection formulas, which express
`𝐅(a, b; c; z)` through two functions of `1 - z`, of `(1 - z)⁻¹`, of `z⁻¹` or of `1 - z⁻¹`, and
the jump of `𝐅(a, b; c; ·)` across the cut `(1, ∞)`.

All formulas hold for all complex `a`, `b`, `c`. The connection formulas are stated with the factor
`sin (π (c - a - b)) / π` or `sin (π (b - a)) / π` on the left instead of its inverse on the right;
where the sine vanishes they say only that the right side vanishes. Powers are principal, and
reciprocals of `Γ` vanish at its poles.

On the lens `‖z‖ < 1`, `‖1 - z‖ < 1` the function `𝐅(a, b; c; ·)` is a combination of the two
solutions of the hypergeometric equation at `1`. For `0 < re (c - a - b) < 1` the two coefficients
are found from Gauss's sum, as limits at `z = 1` of the function and of its derivative multiplied
by `(1 - z) ^ (1 - (c - a - b))`; the identity theorem extends the formula in `c` and then in `z`.
The other three connection formulas follow by the Pfaff transformation. The jump is the difference
of the first connection formula above and below the cut; where `c - a - b` is an integer it
follows from the neighbouring values of `c` by the maximum principle.

## Main results

* `Complex.regularizedGaussHypergeometric_euler`, `Complex.regularizedGaussHypergeometric_pfaff`:
  DLMF 15.8.1.
* `Complex.regularizedGaussHypergeometric_connection_infty`: DLMF 15.8.2, argument `z⁻¹`.
* `Complex.regularizedGaussHypergeometric_connection_inv_one_sub`: DLMF 15.8.3, argument
  `(1 - z)⁻¹`.
* `Complex.regularizedGaussHypergeometric_connection_one`: DLMF 15.8.4, argument `1 - z`.
* `Complex.regularizedGaussHypergeometric_connection_one_sub_inv`: DLMF 15.8.5, argument
  `1 - z⁻¹`.
* `Complex.tendsto_regularizedGaussHypergeometric_jump`: DLMF 15.2.3.

## References

* NIST *Digital Library of Mathematical Functions*, 15.2.3 and §15.8(i),
  <https://dlmf.nist.gov/15.2.E3>, <https://dlmf.nist.gov/15.8.i>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Theorem 2.2.5, p. 68, and §2.3,
  pp. 78–79.
* N. N. Lebedev, *Special Functions and Their Applications*, §9.5, pp. 247–250.

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
`DLMF/Hypergeometric/PrincipalConnections.lean` and
`DLMF/Hypergeometric/Solutions/Connections.lean`, with the second coefficient found from the
derivative instead of the limit at `z = 0`; the jump is new here.
-/

public section

open Set Filter
open scoped Topology Real

namespace Complex

variable {a b c z : ℂ}

/-! ### The Euler and Pfaff transformations -/

/-- **Euler's transformation** (DLMF 15.8.1) on the cut plane, for all complex `a`, `b`, `c`:
`𝐅(a, b; c; z) = (1 - z)^{c - a - b} 𝐅(c - a, c - b; c; z)`. Off the cut plane both sides are
`0`. -/
theorem regularizedGaussHypergeometric_euler (a b c z : ℂ) :
    regularizedGaussHypergeometric a b c z =
      (1 - z) ^ (c - a - b) * regularizedGaussHypergeometric (c - a) (c - b) c z := by
  by_cases hz : 1 - z ∉ slitPlane
  · simp only [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz, mul_zero]
  rw [not_not] at hz
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (g := fun w => (1 - w) ^ (c - a - b) * regularizedGaussHypergeometric (c - a) (c - b) c w)
    (analyticOnNhd_regularizedGaussHypergeometric a b c) (fun w hw => ?_) (fun w hw => ?_) hz
  · exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw).mul
      (analyticOnNhd_regularizedGaussHypergeometric _ _ _ w hw)
  · have hw' := mem_ball_zero_iff.mp hw
    simp only [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw']
    exact regularizedGaussHGFun_euler a b c hw'

/-- `1 - z / (z - 1) = (1 - z)⁻¹` for `z ≠ 1`. -/
private theorem one_sub_div_sub_one (hz : 1 - z ≠ 0) : 1 - z / (z - 1) = (1 - z)⁻¹ := by
  have h : z - 1 ≠ 0 := fun h => hz (by linear_combination -h)
  field_simp
  ring

/-- The map `z ↦ z / (z - 1)` sends the cut plane `1 - z ∈ slitPlane` into itself. -/
theorem one_sub_div_sub_one_mem_slitPlane (hz : 1 - z ∈ slitPlane) :
    1 - z / (z - 1) ∈ slitPlane := by
  rwa [one_sub_div_sub_one (slitPlane_ne_zero hz), inv_mem_slitPlane_iff]

/-- **Pfaff's transformation** (DLMF 15.8.1) on the cut plane, for all complex `a`, `b`, `c`:
`𝐅(a, b; c; z) = (1 - z)^{-a} 𝐅(a, c - b; c; z / (z - 1))`. -/
theorem regularizedGaussHypergeometric_pfaff (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z =
      (1 - z) ^ (-a) * regularizedGaussHypergeometric a (c - b) c (z / (z - 1)) := by
  have hg : AnalyticOnNhd ℂ
      (fun w => (1 - w) ^ (-a) * regularizedGaussHypergeometric a (c - b) c (w / (w - 1)))
      {w | 1 - w ∈ slitPlane} := fun w hw => by
    have hw₁ : w - 1 ≠ 0 := fun h => slitPlane_ne_zero hw (by linear_combination -h)
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw).mul
      ((analyticOnNhd_regularizedGaussHypergeometric _ _ _ _
        (one_sub_div_sub_one_mem_slitPlane hw)).comp
        (f := fun w => w / (w - 1)) (analyticAt_id.div (analyticAt_id.sub analyticAt_const) hw₁))
  refine (analyticOnNhd_regularizedGaussHypergeometric a b c).eqOn_of_preconnected_of_eventuallyEq
    hg isPreconnected_setOf_one_sub_mem_slitPlane (z₀ := 0) (by simp) ?_ hz
  have h₁ : ∀ᶠ w : ℂ in 𝓝 0, ‖w / (w - 1)‖ < 1 := by
    have h : ContinuousAt (fun w : ℂ => ‖w / (w - 1)‖) 0 :=
      (continuousAt_id.div (continuousAt_id.sub continuousAt_const) (by simp)).norm
    exact h.eventually_lt_const (by simp)
  have h₂ : ∀ᶠ w : ℂ in 𝓝 0, w.re < 1 / 2 :=
    continuous_re.continuousAt.eventually_lt_const (by simp)
  filter_upwards [h₁, h₂, Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw₁ hw₂ hw
  have hw' := mem_ball_zero_iff.mp hw
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw',
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw₁]
  exact regularizedGaussHGFun_pfaff_of_re_lt_half a b c hw' hw₂

/-! ### The connection formula at `1` on the unit disks -/

/-- The sine factor of the connection formulas as a product of reciprocal Gamma functions. -/
private theorem sin_pi_mul_div_pi (s : ℂ) (h₀ : 0 < s.re) (h₁ : s.re < 1) :
    sin (π * s) / π * (Gamma s * Gamma (1 - s)) = 1 := by
  have hΓ : Gamma s * Gamma (1 - s) ≠ 0 :=
    mul_ne_zero (Gamma_ne_zero_of_re_pos h₀) (Gamma_ne_zero_of_re_pos (by simpa using h₁))
  rw [Gamma_mul_Gamma_one_sub] at hΓ ⊢
  have hs : sin (π * s) ≠ 0 := fun h => hΓ (by simp [h])
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- The function `w ↦ 𝐅(a, b; c; 1 - w)` is differentiable for `‖1 - w‖ < 1`. -/
private theorem hasDerivAt_regularizedGaussHGFun_one_sub (a b c : ℂ) (hz : ‖1 - z‖ < 1) :
    HasDerivAt (fun w => regularizedGaussHGFun a b c (1 - w))
      (-(a * b * regularizedGaussHGFun (a + 1) (b + 1) (c + 1) (1 - z))) z :=
  (hasDerivAt_regularizedGaussHGFun a b c hz).comp_const_sub 1 z

/-- The value at `0` of the series `𝐅(a, b; c; ·)` as the limit of `𝐅(a, b; c; 1 - z)` at
`z = 1`. -/
private theorem tendsto_regularizedGaussHGFun_one_sub (a b c : ℂ) :
    Tendsto (fun z => regularizedGaussHGFun a b c (1 - z)) (𝓝 1) (𝓝 (Gamma c)⁻¹) := by
  have h : ContinuousAt (fun z => regularizedGaussHGFun a b c (1 - z)) 1 :=
    (hasDerivAt_regularizedGaussHGFun_one_sub a b c (by simp)).continuousAt
  simpa [ContinuousAt] using h

/-- The factor `(1 - z) ^ s` vanishes at `z = 1` for `0 < re s`. -/
private theorem tendsto_one_sub_cpow {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun z : ℂ => (1 - z) ^ s) (𝓝 1) (𝓝 0) := by
  have h : ContinuousAt (fun w : ℂ => w ^ s) (1 - 1) :=
    continuousAt_cpow_const_of_re_pos (by simp) hs
  have hs₀ : s ≠ 0 := fun h => by simp [h] at hs
  have h' := h.comp (f := fun z : ℂ => 1 - z) (continuousAt_const.sub continuousAt_id)
  simpa [ContinuousAt, Function.comp_def, zero_cpow hs₀] using h'

/-- The lens where both unit disks about `0` and `1` overlap. -/
private noncomputable abbrev lens : Set ℂ := Metric.ball 0 1 ∩ Metric.ball 1 1

private theorem mem_lens_iff : z ∈ lens ↔ ‖z‖ < 1 ∧ ‖1 - z‖ < 1 := by
  rw [mem_inter_iff, mem_ball_zero_iff, Metric.mem_ball', dist_eq_norm]

private theorem nhdsWithin_lens : 𝓝[lens] (1 : ℂ) = 𝓝[Metric.ball 0 1] 1 :=
  nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos))

private theorem nhdsWithin_lens_neBot : (𝓝[lens] (1 : ℂ)).NeBot := by
  rw [nhdsWithin_lens, ← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
  simp

/-- The representation of `𝐅(a, b; c; ·)` on the lens by the two solutions at `1`, with
coefficients `A` and `B`. -/
private def IsConnection (a b c A B : ℂ) : Prop :=
  ∀ z ∈ lens, regularizedGaussHGFun a b c z =
    A * regularizedGaussHGFun a b (a + b - c + 1) (1 - z) +
      B * ((1 - z) ^ (c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z))

/-- The first coefficient, from the limit at `z = 1`. -/
private theorem IsConnection.left {A B : ℂ} (h : IsConnection a b c A B)
    (h₀ : 0 < (c - a - b).re) :
    A * (Gamma (1 - (c - a - b)))⁻¹ =
      Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  have := nhdsWithin_lens_neBot
  have hF := tendsto_regularizedGaussHGFun_nhdsWithin_ball_one (a := a) (b := b) (c := c)
    (by simp only [sub_re, add_re] at h₀ ⊢; linarith)
  rw [← nhdsWithin_lens] at hF
  have hR := (((tendsto_regularizedGaussHGFun_one_sub a b (a + b - c + 1)).const_mul A).add
    (((tendsto_one_sub_cpow h₀).mul
      (tendsto_regularizedGaussHGFun_one_sub (c - a) (c - b) (c - a - b + 1))).const_mul
        B)).mono_left (nhdsWithin_le_nhds (s := lens))
  rw [zero_mul, mul_zero, add_zero, show a + b - c + 1 = 1 - (c - a - b) by ring] at hR
  refine tendsto_nhds_unique (hR.congr' ?_) hF
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [h z hz, show a + b - c + 1 = 1 - (c - a - b) by ring]

/-- The derivative of the representation, multiplied by `(1 - z) ^ (1 - (c - a - b))`. -/
private theorem IsConnection.deriv {A B : ℂ} (h : IsConnection a b c A B) (hz : z ∈ lens) :
    a * b * regularizedGaussHGFun (c - a) (c - b) (c + 1) z =
      A * ((1 - z) ^ (1 - (c - a - b)) *
        -(a * b * regularizedGaussHGFun (a + 1) (b + 1) (a + b - c + 1 + 1) (1 - z))) +
      B * (-((c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) +
        (1 - z) * -((c - a) * (c - b) *
          regularizedGaussHGFun (c - a + 1) (c - b + 1) (c - a - b + 1 + 1) (1 - z))) := by
  obtain ⟨hz₀, hz₁⟩ := mem_lens_iff.mp hz
  have hs := one_sub_mem_slitPlane_of_norm_lt_one hz₀
  have hne := slitPlane_ne_zero hs
  have hR := ((hasDerivAt_regularizedGaussHGFun_one_sub a b (a + b - c + 1) hz₁).const_mul A).add
    (((((hasDerivAt_id z).const_sub 1).cpow_const (c := c - a - b) hs).mul
      (hasDerivAt_regularizedGaussHGFun_one_sub (c - a) (c - b) (c - a - b + 1) hz₁)).const_mul B)
  have hL := (hasDerivAt_regularizedGaussHGFun a b c hz₀).unique (hR.congr_of_eventuallyEq
    (by filter_upwards [(Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds hz] with w hw
        using h w hw))
  rw [regularizedGaussHGFun_euler (a + 1) (b + 1) (c + 1) hz₀,
    show c + 1 - (a + 1) - (b + 1) = c - a - b - 1 by ring, add_sub_add_right_eq_sub,
    add_sub_add_right_eq_sub] at hL
  have e₁ : (1 - z) ^ (1 - (c - a - b)) * (1 - z) ^ (c - a - b - 1) = 1 := by
    rw [← cpow_add _ _ hne, sub_add_sub_cancel, sub_self, cpow_zero]
  have e₂ : (1 - z) ^ (1 - (c - a - b)) * (1 - z) ^ (c - a - b) = 1 - z := by
    rw [← cpow_add _ _ hne, sub_add_cancel, cpow_one]
  simp only [id] at hL
  linear_combination (1 - z) ^ (1 - (c - a - b)) * hL -
    (a * b * regularizedGaussHGFun (c - a) (c - b) (c + 1) z +
      B * (c - a - b) * regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) * e₁ -
    B * ((c - a) * (c - b) *
      regularizedGaussHGFun (c - a + 1) (c - b + 1) (c - a - b + 1 + 1) (1 - z)) * e₂

/-- The second coefficient, from the limit of the derivative at `z = 1`. -/
private theorem IsConnection.right {A B : ℂ} (h : IsConnection a b c A B)
    (h₁ : (c - a - b).re < 1) :
    B * (Gamma (c - a - b))⁻¹ = -(Gamma (1 - (c - a - b)) * (Gamma a * Gamma b)⁻¹) := by
  have := nhdsWithin_lens_neBot
  have hF := (tendsto_regularizedGaussHGFun_nhdsWithin_ball_one (a := c - a) (b := c - b)
    (c := c + 1) (by simp only [sub_re, add_re, one_re] at h₁ ⊢; linarith)).const_mul (a * b)
  rw [← nhdsWithin_lens, show c + 1 - (c - a) - (c - b) = 1 - (c - a - b) by ring,
    show c + 1 - (c - a) = a + 1 by ring, show c + 1 - (c - b) = b + 1 by ring] at hF
  have h1z : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_id (α := ℂ) (x := 𝓝 1))
  have hR := ((((tendsto_one_sub_cpow (s := 1 - (c - a - b))
    (by simpa using h₁)).mul ((tendsto_regularizedGaussHGFun_one_sub (a + 1) (b + 1)
      (a + b - c + 1 + 1)).const_mul (a * b)).neg).const_mul A).add
    ((((tendsto_regularizedGaussHGFun_one_sub (c - a) (c - b) (c - a - b + 1)).const_mul
      (c - a - b)).neg.add (h1z.mul ((tendsto_regularizedGaussHGFun_one_sub (c - a + 1) (c - b + 1)
        (c - a - b + 1 + 1)).const_mul ((c - a) * (c - b))).neg)).const_mul B)).mono_left
      (nhdsWithin_le_nhds (s := lens))
  have hlim := tendsto_nhds_unique (hR.congr' (by
    filter_upwards [self_mem_nhdsWithin] with z hz using (h.deriv hz).symm)) hF
  have hs := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (c - a - b)
  have ha := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a
  have hb := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one b
  rw [hs, mul_inv, ha, hb]
  rw [div_eq_mul_inv, mul_inv] at hlim
  linear_combination -hlim

/-- The connection formula on the lens for `0 < re (c - a - b) < 1`. -/
private theorem regularizedGaussHGFun_connection_one_of_re (hz : z ∈ lens)
    (h₀ : 0 < (c - a - b).re) (h₁ : (c - a - b).re < 1) :
    sin (π * (c - a - b)) / π * regularizedGaussHGFun a b c z =
      (Gamma (c - a) * Gamma (c - b))⁻¹ * regularizedGaussHGFun a b (a + b - c + 1) (1 - z) -
        (1 - z) ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
          regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z) := by
  have hint (n : ℤ) : c - a - b ≠ n := fun hn => by
    rw [hn, intCast_re] at h₀ h₁
    have : 0 < n ∧ n < 1 := ⟨by exact_mod_cast h₀, by exact_mod_cast h₁⟩
    omega
  obtain ⟨A, B, hAB⟩ :=
    (Metric.isOpen_ball.inter Metric.isOpen_ball :
      IsOpen lens).exists_eq_mul_add_mul_regularizedGaussHGFun_one_sub_of_hypergeometricEquation
      ((convex_ball 0 1).inter (convex_ball 1 1)).isPreconnected
      (fun w hw => ⟨one_sub_mem_slitPlane_of_norm_lt_one (mem_lens_iff.mp hw).1,
        (mem_lens_iff.mp hw).2⟩) hint
      (fun w hw => (analyticAt_regularizedGaussHGFun a b c
        (mem_lens_iff.mp hw).1).differentiableAt.differentiableWithinAt)
      (fun w hw => regularizedGaussHGFun_ode a b c (mem_lens_iff.mp hw).1)
  have hA := IsConnection.left hAB h₀
  have hB := IsConnection.right hAB h₁
  have hΓ₀ : Gamma (c - a - b) ≠ 0 := Gamma_ne_zero_of_re_pos h₀
  have hΓ₁ : Gamma (1 - (c - a - b)) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using h₁)
  rw [mul_inv_eq_iff_eq_mul₀ hΓ₁, div_eq_mul_inv] at hA
  rw [mul_inv_eq_iff_eq_mul₀ hΓ₀] at hB
  rw [hAB z hz, hA, hB]
  linear_combination ((Gamma (c - a) * Gamma (c - b))⁻¹ *
      regularizedGaussHGFun a b (a + b - c + 1) (1 - z) -
    (1 - z) ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
      regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z)) *
    sin_pi_mul_div_pi (c - a - b) h₀ h₁

/-- **DLMF 15.8.4** for the series: for all complex `a`, `b`, `c` and `‖z‖ < 1`, `‖1 - z‖ < 1`,
the function `𝐅(a, b; c; z)` times `sin (π (c - a - b)) / π` is a combination of two functions of
`1 - z`. -/
theorem regularizedGaussHGFun_connection_one (a b c : ℂ) (hz : ‖z‖ < 1) (hz₁ : ‖1 - z‖ < 1) :
    sin (π * (c - a - b)) / π * regularizedGaussHGFun a b c z =
      (Gamma (c - a) * Gamma (c - b))⁻¹ * regularizedGaussHGFun a b (a + b - c + 1) (1 - z) -
        (1 - z) ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
          regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z) := by
  have hne : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)
  have hΓ (d : ℂ) : Differentiable ℂ fun c => (Gamma (c - d))⁻¹ :=
    differentiable_one_div_Gamma.comp (differentiable_id.sub_const d)
  have hf : Differentiable ℂ fun c => sin (π * (c - a - b)) / π * regularizedGaussHGFun a b c z :=
    Differentiable.mul (by fun_prop) (Differentiable.regularizedGaussHGFun (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) fun _ => hz)
  have hg : Differentiable ℂ fun c => (Gamma (c - a) * Gamma (c - b))⁻¹ *
      regularizedGaussHGFun a b (a + b - c + 1) (1 - z) -
        (1 - z) ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
          regularizedGaussHGFun (c - a) (c - b) (c - a - b + 1) (1 - z) := by
    simp only [mul_inv]
    refine (((hΓ a).mul (hΓ b)).mul (Differentiable.regularizedGaussHGFun (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) fun _ => hz₁)).sub
      (Differentiable.mul (Differentiable.mul_const (fun c => ?_) _)
        (Differentiable.regularizedGaussHGFun (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) fun _ => hz₁))
    exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl hne)
  refine congrFun ((analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr hg) (z₀ := a + b + 1 / 2) ?_) c
  have hcont : Continuous fun c : ℂ => (c - a - b).re := by fun_prop
  have hhalf : a + b + 1 / 2 - a - b = 1 / 2 := by ring
  filter_upwards [hcont.continuousAt.eventually_const_lt (u := 0) (by simp only [hhalf]; norm_num),
    hcont.continuousAt.eventually_lt_const (u := 1) (by simp only [hhalf]; norm_num)] with c h₀ h₁
  exact regularizedGaussHGFun_connection_one_of_re (mem_lens_iff.mpr ⟨hz, hz₁⟩) h₀ h₁

/-! ### The connection formulas on the cut plane -/

/-- **DLMF 15.8.4**: for all complex `a`, `b`, `c` and for `z` and `1 - z` in the slit plane, the
connection of `𝐅(a, b; c; z)` with functions of `1 - z`. Where `c - a - b` is an integer both
sides are `0`. -/
theorem regularizedGaussHypergeometric_connection_one (a b c : ℂ) {z : ℂ} (hz₀ : z ∈ slitPlane)
    (hz₁ : 1 - z ∈ slitPlane) :
    sin (π * (c - a - b)) / π * regularizedGaussHypergeometric a b c z =
      (Gamma (c - a) * Gamma (c - b))⁻¹ *
          regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) -
        (1 - z) ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z) := by
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ slitPlane ∩ {w | 1 - w ∈ slitPlane} :=
    ⟨ofReal_mem_slitPlane.mpr (by norm_num), by
      rw [mem_ofPred, ← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane]; norm_num⟩
  have hconn : IsPreconnected (slitPlane ∩ {w : ℂ | 1 - w ∈ slitPlane}) :=
    (((starConvex_ofReal_slitPlane (by norm_num)).inter
      (starConvex_ofReal_setOf_one_sub_mem_slitPlane (by norm_num))).isPathConnected
        hhalf).isConnected.isPreconnected
  have hf : AnalyticOnNhd ℂ
      (fun w => sin (π * (c - a - b)) / π * regularizedGaussHypergeometric a b c w)
      (slitPlane ∩ {w | 1 - w ∈ slitPlane}) := fun w hw =>
    analyticAt_const.mul (analyticOnNhd_regularizedGaussHypergeometric a b c w hw.2)
  have hg : AnalyticOnNhd ℂ (fun w => (Gamma (c - a) * Gamma (c - b))⁻¹ *
      regularizedGaussHypergeometric a b (a + b - c + 1) (1 - w) -
        (1 - w) ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w))
      (slitPlane ∩ {w | 1 - w ∈ slitPlane}) := fun w hw => by
    have h1 : AnalyticAt ℂ (fun w : ℂ => 1 - w) w := by fun_prop
    have hF (a b c : ℂ) :
        AnalyticAt ℂ (fun w => regularizedGaussHypergeometric a b c (1 - w)) w :=
      (analyticOnNhd_regularizedGaussHypergeometric a b c (1 - w) (by simpa using hw.1)).comp
        (f := fun w => 1 - w) h1
    exact (analyticAt_const.mul (hF _ _ _)).sub
      (((h1.cpow analyticAt_const hw.2).mul analyticAt_const).mul (hF _ _ _))
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hhalf ?_ ⟨hz₀, hz₁⟩
  have hev {f : ℂ → ℂ} (hf : Continuous f) (h : ‖f ((1 / 2 : ℝ) : ℂ)‖ < 1) :
      ∀ᶠ w in 𝓝 ((1 / 2 : ℝ) : ℂ), ‖f w‖ < 1 :=
    hf.norm.continuousAt.eventually_lt_const h
  filter_upwards [hev (f := fun w => w) continuous_id (by norm_num),
    hev (f := fun w => 1 - w) (by fun_prop) (by norm_num)] with w hw hw₁
  simp only [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw,
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw₁]
  exact regularizedGaussHGFun_connection_one a b c hw hw₁

/-- **DLMF 15.8.5**: for all complex `a`, `b`, `c` and for `z` and `1 - z` in the slit plane, the
connection of `𝐅(a, b; c; z)` with functions of `1 - z⁻¹`. Where `c - a - b` is an integer both
sides are `0`. -/
theorem regularizedGaussHypergeometric_connection_one_sub_inv (a b c : ℂ) {z : ℂ}
    (hz₀ : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    sin (π * (c - a - b)) / π * regularizedGaussHypergeometric a b c z =
      z ^ (-a) * (Gamma (c - a) * Gamma (c - b))⁻¹ *
          regularizedGaussHypergeometric a (a - c + 1) (a + b - c + 1) (1 - z⁻¹) -
        (1 - z) ^ (c - a - b) * z ^ (a - c) * (Gamma a * Gamma b)⁻¹ *
          regularizedGaussHypergeometric (c - a) (1 - a) (c - a - b + 1) (1 - z⁻¹) := by
  have hz : z ≠ 0 := slitPlane_ne_zero hz₀
  have hP (a b c : ℂ) := regularizedGaussHypergeometric_pfaff a b c (z := 1 - z) (by simpa)
  have harg : (1 - z) / (1 - z - 1) = 1 - z⁻¹ := by
    rw [sub_sub_cancel_left]
    field_simp
    ring
  rw [regularizedGaussHypergeometric_connection_one a b c hz₀ hz₁, hP a b, hP (c - a) (c - b),
    harg, sub_sub_cancel, show a + b - c + 1 - b = a - c + 1 by ring,
    show c - a - b + 1 - (c - b) = 1 - a by ring, neg_sub]
  ring

/-- `1 - z` lies in the slit plane when `-z` does. -/
theorem one_sub_mem_slitPlane_of_neg_mem_slitPlane (hz : -z ∈ slitPlane) : 1 - z ∈ slitPlane := by
  simpa [neg_add_eq_sub] using TauCeti.add_ofReal_mem_slitPlane hz zero_le_one

/-- `1 - z⁻¹` lies in the slit plane when `-z` does. -/
theorem one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane (hz : -z ∈ slitPlane) :
    1 - z⁻¹ ∈ slitPlane := by
  rw [TauCeti.one_sub_inv_mem_slitPlane_iff]
  rintro ⟨t, ht, rfl⟩
  rw [← ofReal_neg, ofReal_mem_slitPlane] at hz
  linarith [ht.1]

/-- **DLMF 15.8.3**: for all complex `a`, `b`, `c` and for `-z` in the slit plane, the connection
of `𝐅(a, b; c; z)` with functions of `(1 - z)⁻¹`. Where `b - a` is an integer both sides are
`0`. -/
theorem regularizedGaussHypergeometric_connection_inv_one_sub (a b c : ℂ) {z : ℂ}
    (hz : -z ∈ slitPlane) :
    sin (π * (b - a)) / π * regularizedGaussHypergeometric a b c z =
      (1 - z) ^ (-a) * (Gamma b * Gamma (c - a))⁻¹ *
          regularizedGaussHypergeometric a (c - b) (a - b + 1) (1 - z)⁻¹ -
        (1 - z) ^ (-b) * (Gamma a * Gamma (c - b))⁻¹ *
          regularizedGaussHypergeometric b (c - a) (b - a + 1) (1 - z)⁻¹ := by
  have hz₁ := one_sub_mem_slitPlane_of_neg_mem_slitPlane hz
  have hne := slitPlane_ne_zero hz₁
  have hw₁ := one_sub_div_sub_one hne
  have hw : z / (z - 1) ∈ slitPlane := by
    have h : z / (z - 1) = (1 - z⁻¹)⁻¹ := by
      rw [← inv_inj, inv_inv, inv_div, sub_div, one_div,
        div_self (neg_ne_zero.mp (slitPlane_ne_zero hz))]
    rw [h, inv_mem_slitPlane_iff]
    exact one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane hz
  have h := regularizedGaussHypergeometric_connection_one a (c - b) c hw
    (one_sub_div_sub_one_mem_slitPlane hz₁)
  rw [hw₁, show c - a - (c - b) = b - a by ring, show a + (c - b) - c + 1 = a - b + 1 by ring,
    sub_sub_cancel, inv_cpow _ _ (slitPlane_arg_ne_pi hz₁), ← cpow_neg, neg_sub,
    regularizedGaussHypergeometric_comm (c - a)] at h
  have hp : (1 - z) ^ (-b) = (1 - z) ^ (-a) * (1 - z) ^ (a - b) := by
    rw [← cpow_add _ _ hne]
    ring_nf
  rw [regularizedGaussHypergeometric_pfaff a b c hz₁, hp]
  linear_combination (1 - z) ^ (-a) * h

/-- The principal powers of `-z`, `1 - z⁻¹` and `1 - z = -z (1 - z⁻¹)` are compatible when `-z` is
in the slit plane. -/
theorem neg_cpow_mul_one_sub_inv_cpow (hz : -z ∈ slitPlane) (p : ℂ) :
    (-z) ^ p * (1 - z⁻¹) ^ p = (1 - z) ^ p := by
  have hz₀ : z ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hz)
  have hne := slitPlane_ne_zero (one_sub_mem_slitPlane_of_neg_mem_slitPlane hz)
  have hi := one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane hz
  have h := one_sub_inv_cpow hne p
  have harg : 1 - (1 - z)⁻¹ = (1 - z⁻¹)⁻¹ := by
    have hne' : z - 1 ≠ 0 := fun h => hne (by linear_combination -h)
    field_simp
    ring
  rw [harg, inv_cpow _ _ (slitPlane_arg_ne_pi hi), sub_sub_cancel_left, cpow_neg,
    inv_eq_iff_eq_inv, mul_inv, inv_inv] at h
  have hpow : (-z) ^ p ≠ 0 := fun h => slitPlane_ne_zero hz (cpow_eq_zero_iff _ _ |>.1 h).1
  rw [h, ← mul_assoc, mul_inv_cancel₀ hpow, one_mul]

/-- **DLMF 15.8.2**: for all complex `a`, `b`, `c` and for `-z` in the slit plane, the connection
of `𝐅(a, b; c; z)` with functions of `z⁻¹`. Where `b - a` is an integer both sides are `0`. -/
theorem regularizedGaussHypergeometric_connection_infty (a b c : ℂ) {z : ℂ}
    (hz : -z ∈ slitPlane) :
    sin (π * (b - a)) / π * regularizedGaussHypergeometric a b c z =
      (-z) ^ (-a) * (Gamma b * Gamma (c - a))⁻¹ *
          regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ -
        (-z) ^ (-b) * (Gamma a * Gamma (c - b))⁻¹ *
          regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹ := by
  have hz₀ : z ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hz)
  have harg : z⁻¹ / (z⁻¹ - 1) = (1 - z)⁻¹ := by
    rw [← mul_div_mul_left _ _ hz₀, mul_sub, mul_inv_cancel₀ hz₀, mul_one, one_div]
  have hP (a b : ℂ) : (-z) ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ =
      (1 - z) ^ (-a) * regularizedGaussHypergeometric a (c - b) (a - b + 1) (1 - z)⁻¹ := by
    rw [regularizedGaussHypergeometric_pfaff _ _ _
      (one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane hz), harg, ← mul_assoc,
      neg_cpow_mul_one_sub_inv_cpow hz, show a - b + 1 - (a - c + 1) = c - b by ring]
  rw [regularizedGaussHypergeometric_connection_inv_one_sub a b c hz]
  linear_combination -(Gamma b * Gamma (c - a))⁻¹ * hP a b + (Gamma a * Gamma (c - b))⁻¹ * hP b a

/-! ### The jump across the cut -/

/-- The jump `𝐅(a, b; c; 1 + w) - 𝐅(a, b; c; 1 + w')` from the connection formula at `1`, with the
powers of `-w` and `-w'` written through those of `w` and `w'`. -/
private noncomputable def jump (a b c w w' : ℂ) : ℂ :=
  π / sin (π * (c - a - b)) *
    ((Gamma (c - a) * Gamma (c - b))⁻¹ *
        (regularizedGaussHypergeometric a b (a + b - c + 1) (-w) -
          regularizedGaussHypergeometric a b (a + b - c + 1) (-w')) -
      (Gamma a * Gamma b)⁻¹ *
        (exp (-((c - a - b) * π * I)) * w ^ (c - a - b) *
            regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (-w) -
          exp ((c - a - b) * π * I) * w' ^ (c - a - b) *
            regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (-w')))

private theorem sub_eq_jump {w w' : ℂ} (hs : sin (π * (c - a - b)) ≠ 0) (hw : 0 < w.im)
    (hw' : w'.im < 0) :
    regularizedGaussHypergeometric a b c (1 + w) - regularizedGaussHypergeometric a b c (1 + w') =
      jump a b c w w' := by
  have hmem {v : ℂ} (hv : v.im ≠ 0) : 1 + v ∈ slitPlane ∧ 1 - (1 + v) ∈ slitPlane := by
    simp [mem_slitPlane_iff, hv]
  have h := regularizedGaussHypergeometric_connection_one a b c (hmem hw.ne').1 (hmem hw.ne').2
  have h' := regularizedGaussHypergeometric_connection_one a b c (hmem hw'.ne).1 (hmem hw'.ne).2
  have harg : 0 < arg w := lt_of_le_of_ne (arg_nonneg_iff.mpr hw.le) fun h => by
    rw [eq_comm, arg_eq_zero_iff] at h
    exact hw.ne' h.2
  rw [sub_add_cancel_left, TauCeti.neg_cpow_of_arg_pos harg] at h
  rw [sub_add_cancel_left, TauCeti.neg_cpow_of_arg_nonpos (arg_neg_iff.mpr hw').le] at h'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [jump, ← mul_right_inj' (div_ne_zero hs hπ), ← mul_assoc (sin _ / _), div_mul_div_cancel₀ hπ,
    div_self hs, one_mul]
  linear_combination h - h'

private theorem jump_self (hs : sin (π * (c - a - b)) ≠ 0) (w : ℂ) :
    jump a b c w w = 2 * π * I * (Gamma a * Gamma b)⁻¹ * w ^ (c - a - b) *
      regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (-w) := by
  have h : sin (π * (c - a - b)) =
      (exp (-((c - a - b) * π * I)) - exp ((c - a - b) * π * I)) * I / 2 := by
    rw [sin]
    ring_nf
  rw [jump, div_mul_eq_mul_div, div_eq_iff hs, h]
  linear_combination -(π * (Gamma a * Gamma b)⁻¹ * w ^ (c - a - b) *
    regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (-w) *
    (exp (-((c - a - b) * π * I)) - exp ((c - a - b) * π * I))) * I_sq

/-- The jump is jointly continuous in `c` and in the distance `ε` from the cut. -/
private theorem continuousOn_jump (a b : ℂ) {y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun p : ℝ × ℂ => jump a b p.2 (y + p.1 * I) (y - p.1 * I))
      {p | sin (π * (p.2 - a - b)) ≠ 0} := by
  intro p hp
  have hw {w : ℝ × ℂ → ℂ} (hw : Continuous w) (hre : ∀ p, (w p).re = y) (A B C : ℂ → ℂ)
      (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) (hC : Differentiable ℂ C) :
      ContinuousAt (fun p => regularizedGaussHypergeometric (A p.2) (B p.2) (C p.2) (-w p)) p := by
    have hmem : 1 - -w p ∈ slitPlane := by
      rw [sub_neg_eq_add, mem_slitPlane_iff]
      left
      rw [add_re, one_re, hre]
      linarith
    exact ContinuousAt.comp (f := fun p : ℝ × ℂ => (A p.2, B p.2, C p.2, -w p))
      (analyticAt_regularizedGaussHypergeometric
        (x := (A p.2, B p.2, C p.2, -w p)) hmem).continuousAt
      (by have := hA.continuous; have := hB.continuous; have := hC.continuous; fun_prop)
  have hpow {w : ℝ × ℂ → ℂ} (hw : Continuous w) (hre : ∀ p, (w p).re = y) :
      ContinuousAt (fun p => w p ^ (p.2 - a - b)) p :=
    hw.continuousAt.cpow (by fun_prop) (Or.inl (by rw [hre]; exact hy))
  have hΓ (d : ℂ) : Continuous fun p : ℝ × ℂ => (Gamma (p.2 - d))⁻¹ :=
    differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  have hc₁ : Continuous fun p : ℝ × ℂ => (y : ℂ) + p.1 * I := by fun_prop
  have hc₂ : Continuous fun p : ℝ × ℂ => (y : ℂ) - p.1 * I := by fun_prop
  have hr₁ (p : ℝ × ℂ) : ((y : ℂ) + p.1 * I).re = y := by simp
  have hr₂ (p : ℝ × ℂ) : ((y : ℂ) - p.1 * I).re = y := by simp
  have hP {w : ℝ × ℂ → ℂ} (h : Continuous w) (hr : ∀ p, (w p).re = y) :=
    hw h hr (fun _ => a) (fun _ => b) (fun c => a + b - c + 1) (by fun_prop) (by fun_prop)
      (by fun_prop)
  have hQ {w : ℝ × ℂ → ℂ} (h : Continuous w) (hr : ∀ p, (w p).re = y) :=
    hw h hr (fun c => c - a) (fun c => c - b) (fun c => c - a - b + 1) (by fun_prop) (by fun_prop)
      (by fun_prop)
  have hsin : Continuous fun p : ℝ × ℂ => sin (π * (p.2 - a - b)) := by fun_prop
  have he₁ : Continuous fun p : ℝ × ℂ => exp (-((p.2 - a - b) * π * I)) := by fun_prop
  have he₂ : Continuous fun p : ℝ × ℂ => exp ((p.2 - a - b) * π * I) := by fun_prop
  simp only [jump, mul_inv]
  exact ((continuousAt_const.div hsin.continuousAt hp).mul
    ((((hΓ a).mul (hΓ b)).continuousAt.mul ((hP hc₁ hr₁).sub (hP hc₂ hr₂))).sub
      (continuousAt_const.mul (((he₁.continuousAt.mul (hpow hc₁ hr₁)).mul (hQ hc₁ hr₁)).sub
        ((he₂.continuousAt.mul (hpow hc₂ hr₂)).mul (hQ hc₂ hr₂)))))).continuousWithinAt

/-- There are arbitrarily small circles about every `c` on which `c - a - b` is no integer. -/
private theorem exists_sphere_sin_ne_zero (a b c : ℂ) :
    ∃ r > 0, ∀ c' ∈ Metric.sphere c r, sin (π * (c' - a - b)) ≠ 0 := by
  obtain ⟨r, hr, hr₀, -⟩ := ((Set.countable_range fun n : ℤ => dist (a + b + n) c).dense_compl
    ℝ).exists_between one_pos
  refine ⟨r, hr₀, fun c' hc' hs => hr ?_⟩
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hs
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ⟨n, ?_⟩
  rw [← Metric.mem_sphere.mp hc']
  simp only
  congr 1
  apply mul_left_cancel₀ hπ
  linear_combination -hn

/-- **The jump across the cut** (DLMF 15.2.3): for all complex `a`, `b`, `c` and real `x > 1`, the
difference `𝐅(a, b; c; x + i ε) - 𝐅(a, b; c; x - i ε)` tends to
`(2 π i / (Γ(a) Γ(b))) (x - 1)^{c - a - b} 𝐅(c - a, c - b; c - a - b + 1; 1 - x)` as `ε → 0⁺`. -/
theorem tendsto_regularizedGaussHypergeometric_jump (a b c : ℂ) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun ε : ℝ => regularizedGaussHypergeometric a b c (x + ε * I) -
        regularizedGaussHypergeometric a b c (x - ε * I)) (𝓝[>] 0)
      (𝓝 (2 * π * I * (Gamma a * Gamma b)⁻¹ * ((x : ℂ) - 1) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x))) := by
  have hy : 0 < x - 1 := sub_pos.mpr hx
  have hy₀ : (x : ℂ) - 1 ≠ 0 := by exact_mod_cast hy.ne'
  obtain ⟨r, hr, hs⟩ := exists_sphere_sin_ne_zero a b c
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨v, hv, hJ⟩ := (isCompact_sphere c r).mem_uniformity_of_prod (s := univ) (q := (0 : ℝ))
    (f := fun (ε : ℝ) (c : ℂ) => jump a b c ((x - 1 : ℝ) + ε * I) ((x - 1 : ℝ) - ε * I))
    ((continuousOn_jump a b hy).mono fun p hp => hs p.2 hp.2) (mem_univ _)
    (Metric.dist_mem_uniformity (half_pos hδ))
  rw [nhdsWithin_univ] at hv
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hv] with ε hε hεv
  have hmem {t : ℝ} (ht : t ≠ 0) : 1 - (x + t * I) ∈ slitPlane := by simp [mem_slitPlane_iff, ht]
  have hc := ((isEulerContinuation_iff _).1 isEulerContinuation_regularizedGaussHypergeometric).2.1
  have hD : Differentiable ℂ fun c => regularizedGaussHypergeometric a b c (x + ε * I) -
      regularizedGaussHypergeometric a b c (x - ε * I) :=
    (hc a b _ (hmem (mem_Ioi.mp hε).ne')).sub
      (hc a b _ (by simpa [sub_eq_add_neg] using hmem (neg_ne_zero.mpr (mem_Ioi.mp hε).ne')))
  have hL : Differentiable ℂ fun c => 2 * π * I * (Gamma a * Gamma b)⁻¹ *
      ((x : ℂ) - 1) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - x) := fun c =>
    ((DifferentiableAt.const_cpow (by fun_prop) (Or.inl hy₀)).const_mul _).mul
      ((analyticAt_regularizedGaussHypergeometric (x := (c - a, c - b, c - a - b + 1, 1 - x))
        (by simpa using zero_lt_one.trans hx)).comp
          (f := fun c : ℂ => (c - a, c - b, c - a - b + 1, 1 - (x : ℂ)))
            (by fun_prop)).differentiableAt
  rw [dist_eq_norm]
  refine (norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (hD.sub hL).diffContOnCl (C := δ / 2) (fun c' hc' => ?_)
    (subset_closure (Metric.mem_ball_self hr))).trans_lt (half_lt_self hδ)
  rw [frontier_ball c hr.ne'] at hc'
  have h := hJ ε hεv c' hc'
  have h₀ := jump_self (hs c' hc') ((x - 1 : ℝ) : ℂ)
  have hε' := sub_eq_jump (hs c' hc') (w := (x - 1 : ℝ) + ε * I) (w' := (x - 1 : ℝ) - ε * I)
    (by simpa using hε) (by simpa using hε)
  simp only [mem_ofPred, ofReal_zero, zero_mul, add_zero, sub_zero] at h
  rw [h₀, ← hε', dist_eq_norm] at h
  push_cast at h
  refine le_of_eq_of_le ?_ h.le
  simp only [Pi.sub_apply]
  ring_nf

end Complex

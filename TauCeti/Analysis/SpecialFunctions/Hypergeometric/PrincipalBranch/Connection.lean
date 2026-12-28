/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Algebra.Field.Basic
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Connection
import TauCeti.Analysis.SpecialFunctions.Pow.Inversion
import TauCeti.Analysis.SpecialFunctions.Pow.Sector
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ComplexLevelSet

/-!
# Connection formulas of the Gauss function on the cut plane

Write `𝐅(a, b; c; z) = Complex.regularizedGaussHypergeometric a b c z` for the principal branch of
the regularized Gauss function on the cut plane `1 - z ∈ slitPlane`. This file proves the four basic
connection formulas, which express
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
limit of the scaled derivative `(1 - z)^(1 - (c - a - b)) 𝐅′(z)` at `z = 1`. The jump is new here.
-/

public section

open Set Filter
open scoped Topology Real

namespace Complex

variable {a b c z : ℂ}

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
  refine eqOn_slitPlane_inter_setOf_one_sub_mem_slitPlane_of_eqOn_ball_inter_ball hf hg
    (fun w hw => ?_) ⟨hz₀, hz₁⟩
  obtain ⟨hw, hw₁⟩ := mem_ball_zero_inter_ball_one_iff.mp hw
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
  have hw₁ : 1 - z / (z - 1) = (1 - z)⁻¹ := by
    rw [← neg_sub 1 z, div_neg, sub_neg_eq_add, TauCeti.one_add_div_one_sub hne]
  have hw : z / (z - 1) ∈ slitPlane := by
    have h : z / (z - 1) = (1 - z⁻¹)⁻¹ := by
      have hz₀ := neg_ne_zero.mp (slitPlane_ne_zero hz)
      exact eq_inv_of_mul_eq_one_right (by
        simpa only [one_div] using TauCeti.one_sub_one_div_mul_div_sub_one hz₀
          (sub_ne_zero.mp hne).symm)
    rw [h, inv_mem_slitPlane_iff]
    exact one_sub_inv_mem_slitPlane_of_neg_mem_slitPlane hz
  have h := regularizedGaussHypergeometric_connection_one a (c - b) c hw
    (one_sub_div_sub_one_mem_slitPlane hz₁)
  have hpow : ((1 - z)⁻¹) ^ (b - a) = (1 - z) ^ (a - b) := by
    rw [inv_cpow _ _ (slitPlane_arg_ne_pi hz₁), ← cpow_neg, neg_sub]
  simp only [hw₁, show c - a - (c - b) = b - a by ring,
    show a + (c - b) - c + 1 = a - b + 1 by ring, sub_sub_cancel, hpow] at h
  rw [regularizedGaussHypergeometric_comm (c - a)] at h
  have hp : (1 - z) ^ (-b) = (1 - z) ^ (-a) * (1 - z) ^ (a - b) := by
    rw [← cpow_add _ _ hne]
    ring_nf
  rw [regularizedGaussHypergeometric_pfaff a b c hz₁, hp]
  linear_combination (1 - z) ^ (-a) * h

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

/-- For `y > 0` and nonintegral `c - a - b`, the connection formula extends the difference
of the values at `1 + y ± ε i` from `ε > 0` to `ε = 0` by taking `w = y + ε i` and
`w' = y - ε i`. At zero this extension can be nonzero even though the arguments coincide. -/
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
  have hmem {v : ℂ} (hv : v.im ≠ 0) :=
    mem_slitPlane_pair_of_im_ne_zero (v := 1 + v) (by simpa)
  have h := regularizedGaussHypergeometric_connection_one a b c (hmem hw.ne').1 (hmem hw.ne').2
  have h' := regularizedGaussHypergeometric_connection_one a b c (hmem hw'.ne).1 (hmem hw'.ne).2
  rw [sub_add_cancel_left, TauCeti.neg_cpow_of_arg_pos (arg_pos_of_im_pos hw)] at h
  rw [sub_add_cancel_left, TauCeti.neg_cpow_of_arg_nonpos (arg_neg_iff.mpr hw').le] at h'
  unfold jump
  rw [← inv_div, eq_inv_mul_iff_mul_eq₀ (div_ne_zero hs (by simp))]
  linear_combination h - h'

private theorem jump_self (hs : sin (π * (c - a - b)) ≠ 0) (w : ℂ) :
    jump a b c w w = 2 * π * I * (Gamma a * Gamma b)⁻¹ * w ^ (c - a - b) *
      regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (-w) := by
  have h : sin (π * (c - a - b)) =
      (exp (-((c - a - b) * π * I)) - exp ((c - a - b) * π * I)) * I / 2 := by
    have h2 := two_sin (π * (c - a - b))
    rw [neg_mul, show π * (c - a - b) * I = (c - a - b) * π * I by ring] at h2
    linear_combination h2 / 2
  rw [jump, div_mul_eq_mul_div, div_eq_iff hs, h]
  linear_combination -(π * (Gamma a * Gamma b)⁻¹ * w ^ (c - a - b) *
    regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (-w) *
    (exp (-((c - a - b) * π * I)) - exp ((c - a - b) * π * I))) * I_sq

/-- For `y > 0`, the extension of the branch difference is jointly continuous in `c` and
real `ε`, including at `ε = 0`, wherever `c - a - b` is nonintegral. -/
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
  obtain ⟨r, hr, hs⟩ := exists_sphere_sin_pi_mul_sub_ne_zero (a + b) c
  simp only [sub_add_eq_sub_sub] at hs
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨v, hv, hJ⟩ := (isCompact_sphere c r).mem_uniformity_of_prod (s := univ) (q := (0 : ℝ))
    (f := fun (ε : ℝ) (c : ℂ) => jump a b c ((x - 1 : ℝ) + ε * I) ((x - 1 : ℝ) - ε * I))
    ((continuousOn_jump a b hy).mono fun p hp => hs p.2 hp.2) (mem_univ _)
    (Metric.dist_mem_uniformity (half_pos hδ))
  rw [nhdsWithin_univ] at hv
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hv] with ε hε hεv
  have hmem {t : ℝ} (ht : t ≠ 0) : 1 - (x + t * I) ∈ slitPlane :=
    (mem_slitPlane_pair_of_im_ne_zero (by simpa)).2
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

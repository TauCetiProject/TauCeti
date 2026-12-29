/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Connection
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ComplexLevelSet

/-!
# The principal branch of the Gauss function near `z = 1`

Write `𝐅(a, b; c; z) = Complex.regularizedGaussHypergeometric a b c z` for the principal branch of
the regularized Gauss function on the cut plane `1 - z ∈ slitPlane`, and
`F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z) = Complex.gaussHypergeometric a b c z`. The value of these
functions at `z = 1` itself is a junk `0`; this file describes their behaviour as `z → 1` inside
the cut plane, in every direction, which contains DLMF's real limits `z → 1⁻`. With
`s = c - a - b`:

* if `Re s > 0`, then `𝐅(a, b; c; z) → Γ(s) / (Γ(c - a) Γ(c - b))`, the value of Mathlib's series
  at `1` given by Gauss's summation theorem (DLMF 15.4.20);
* if `Re s < 1` and `s ≠ 0`, then the difference from that value, divided by `(1 - z)^s`, tends to
  `Γ(-s) / (Γ(a) Γ(b))` (DLMF 15.4.22, where DLMF takes `Re s = 0`);
* if `Re s < 0`, then `𝐅(a, b; c; z) / (1 - z)^s → Γ(-s) / (Γ(a) Γ(b))` (DLMF 15.4.23).

Each is stated for `𝐅` and for `F`. The forms with `F` need no hypothesis on `c`: at the poles of
`Γ(c)` both sides are `0`.

The first limit comes from the connection formula DLMF 15.8.4
(`Complex.regularizedGaussHypergeometric_connection_one`), which writes `𝐅(a, b; c; z)` through two
functions of `1 - z` analytic at `z = 1` and the power `(1 - z)^s`, provided `sin (π s) ≠ 0`. For
integral `s` it follows from the neighbouring values of `c` by the maximum principle in `c`, since
the convergence is uniform on a small circle about `c` that avoids the integer translates of
`a + b`. The third limit is the first one after Euler's transformation. The second reads the next
term off the connection formula; where `s` is a negative integer, the value subtracted is `0` and
the second limit is the third.

## Main results

* `Complex.tendsto_regularizedGaussHypergeometric_one`,
  `Complex.tendsto_gaussHypergeometric_one`: DLMF 15.4.20 as a limit on the cut plane.
* `Complex.tendsto_regularizedGaussHypergeometric_sub_div_one_sub_cpow`,
  `Complex.tendsto_gaussHypergeometric_sub_div_one_sub_cpow`: DLMF 15.4.22.
* `Complex.tendsto_regularizedGaussHypergeometric_div_one_sub_cpow`,
  `Complex.tendsto_gaussHypergeometric_div_one_sub_cpow`: DLMF 15.4.23.

## References

* NIST *Digital Library of Mathematical Functions*, 15.4.20, 15.4.22, 15.4.23 and 15.8.4,
  <https://dlmf.nist.gov/15.4.ii>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Theorem 2.1.3 and Corollary 2.3.3.
-/

public section

open Filter Metric Set
open scoped Topology Real

namespace Complex

variable {a b c : ℂ}

/-- The right side of the connection formula DLMF 15.8.4 divided by `sin (π (c - a - b)) / π`,
as a function of `w = 1 - z`. At `w = 0` it is the value at `1` of Gauss's summation theorem. -/
private noncomputable def unitArgumentExpansion (a b c w : ℂ) : ℂ :=
  π / sin (π * (c - a - b)) *
    ((Gamma (c - a) * Gamma (c - b))⁻¹ * regularizedGaussHypergeometric a b (a + b - c + 1) w -
      w ^ (c - a - b) * (Gamma a * Gamma b)⁻¹ *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) w)

private theorem regularizedGaussHypergeometric_eq_unitArgumentExpansion
    (hs : sin (π * (c - a - b)) ≠ 0) {z : ℂ} (hz₀ : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z = unitArgumentExpansion a b c (1 - z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [unitArgumentExpansion, ← regularizedGaussHypergeometric_connection_one a b c hz₀ hz₁]
  field_simp

/-- By the reflection formula, the expansion at `w = 0` is the value of Gauss's sum. -/
private theorem unitArgumentExpansion_zero (hs : sin (π * (c - a - b)) ≠ 0) :
    unitArgumentExpansion a b c 0 = Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs₀ : c - a - b ≠ 0 := fun h₀ => hs (by rw [h₀, mul_zero, sin_zero])
  have h := Gamma_mul_Gamma_one_sub (c - a - b)
  rw [show 1 - (c - a - b) = a + b - c + 1 by ring] at h
  have hΓ : Gamma (a + b - c + 1) ≠ 0 := fun h₀ => div_ne_zero hπ hs (by rw [← h, h₀, mul_zero])
  rw [unitArgumentExpansion, zero_cpow hs₀, zero_mul, zero_mul, sub_zero,
    regularizedGaussHypergeometric_zero, ← h]
  field_simp

/-- The expansion is jointly continuous in `w` near `0`, off the cut `w < 0`, and in `c`, wherever
`sin (π (c - a - b)) ≠ 0` and `Re (c - a - b) > 0`; the second condition makes the power
`w ^ (c - a - b)` continuous at `w = 0`. -/
private theorem continuousOn_unitArgumentExpansion (a b : ℂ) :
    ContinuousOn (Function.uncurry fun w c => unitArgumentExpansion a b c w)
      ((ball 0 1 ∩ (slitPlane ∪ {0})) ×ˢ
        {c | sin (π * (c - a - b)) ≠ 0 ∧ 0 < (c - a - b).re}) := by
  rintro ⟨w, c⟩ ⟨⟨hw₁, hw⟩, hs, hre⟩
  refine ContinuousAt.continuousWithinAt ?_
  have hF (A B C : ℂ → ℂ) (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
      ContinuousAt (fun p : ℂ × ℂ => regularizedGaussHypergeometric (A p.2) (B p.2) (C p.2) p.1)
        (w, c) :=
    ContinuousAt.comp (x := (w, c)) (f := fun p : ℂ × ℂ => (A p.2, B p.2, C p.2, p.1))
      (analyticAt_regularizedGaussHypergeometric (x := (A c, B c, C c, w))
        (one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hw₁))).continuousAt
      (by fun_prop)
  have hpow : ContinuousAt (fun p : ℂ × ℂ => p.1 ^ (p.2 - a - b)) (w, c) := by
    rcases hw with hw | hw
    · exact continuousAt_fst.cpow (by fun_prop) hw
    · obtain rfl : w = 0 := hw
      exact ContinuousAt.comp (x := ((0 : ℂ), c)) (g := fun x : ℂ × ℂ => x.1 ^ x.2)
        (f := fun p : ℂ × ℂ => (p.1, p.2 - a - b)) (continuousAt_cpow_zero_of_re_pos hre)
        (by fun_prop)
  have hΓ (d : ℂ) : Continuous fun p : ℂ × ℂ => (Gamma (p.2 - d))⁻¹ :=
    differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  have hΓ' (d : ℂ) : Continuous fun _ : ℂ × ℂ => (Gamma d)⁻¹ := continuous_const
  have hsin : Continuous fun p : ℂ × ℂ => sin (π * (p.2 - a - b)) := by fun_prop
  simp only [Function.uncurry_def, unitArgumentExpansion, mul_inv]
  exact (continuousAt_const.div hsin.continuousAt hs).mul
    ((((hΓ a).mul (hΓ b)).continuousAt.mul
      (hF (fun _ => a) (fun _ => b) (fun c => a + b - c + 1) (by fun_prop) (by fun_prop)
        (by fun_prop))).sub
      ((hpow.mul ((hΓ' a).mul (hΓ' b)).continuousAt).mul
        (hF (fun c => c - a) (fun c => c - b) (fun c => c - a - b + 1) (by fun_prop)
          (by fun_prop) (by fun_prop))))

/-- At a fixed `z` of the cut plane, the difference between `𝐅(a, b; c; z)` and the value of Gauss's
sum is holomorphic in `c` where `Re (c - a - b) > 0`. -/
private theorem differentiableAt_regularizedGaussHypergeometric_sub_Gamma_div {z : ℂ}
    (hz : 1 - z ∈ slitPlane) (h : 0 < (c - a - b).re) :
    DifferentiableAt ℂ (fun c => regularizedGaussHypergeometric a b c z -
      Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) c := by
  have hΓ : DifferentiableAt ℂ (fun c : ℂ => Gamma (c - a - b)) c := by
    refine (differentiableAt_Gamma _ fun m hm => ?_).comp c (f := fun c : ℂ => c - a - b)
      (by fun_prop)
    rw [hm, neg_re, natCast_re] at h
    linarith [m.cast_nonneg (α := ℝ)]
  simp only [div_eq_mul_inv, mul_inv]
  exact (((isEulerContinuation_iff _).1 isEulerContinuation_regularizedGaussHypergeometric).2.1
    a b z hz c).sub (hΓ.mul ((differentiable_one_div_Gamma.comp (by fun_prop)).mul
      (differentiable_one_div_Gamma.comp (by fun_prop)) c))

/-- **Gauss's summation theorem as a limit on the cut plane** (DLMF 15.4.20): when
`Re(c - a - b) > 0`, `𝐅(a, b; c; z) → Γ(c - a - b) / (Γ(c - a) Γ(c - b))` as `z → 1` in the cut
plane, for every `c`. -/
theorem tendsto_regularizedGaussHypergeometric_one (h : 0 < (c - a - b).re) :
    Tendsto (regularizedGaussHypergeometric a b c) (𝓝[{z | 1 - z ∈ slitPlane}] 1)
      (𝓝 (Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))) := by
  -- A circle about `c`, on which the connection formula can be solved for `𝐅`, inside the
  -- half-plane `Re (c' - a - b) > 0`.
  obtain ⟨r, ⟨hr, hrlt⟩, hs⟩ := exists_sphere_sin_pi_mul_sub_ne_zero (a + b) c h
  simp only [sub_add_eq_sub_sub] at hs
  have hre {c' : ℂ} (hc' : c' ∈ closedBall c r) : 0 < (c' - a - b).re := by
    rw [mem_closedBall, dist_eq_norm] at hc'
    have h₁ := neg_le_of_abs_le (abs_re_le_norm (c' - c))
    have h₂ : (c' - a - b).re = (c - a - b).re + (c' - c).re := by simp only [sub_re]; ring
    linarith
  rw [Metric.tendsto_nhds]
  intro δ hδ
  -- The expansion converges to its value at `w = 0` uniformly on the circle.
  obtain ⟨v, hv, hJ⟩ := (isCompact_sphere c r).mem_uniformity_of_prod
    (f := fun w c' => unitArgumentExpansion a b c' w) (q := 0)
    ((continuousOn_unitArgumentExpansion a b).mono
      (prod_mono subset_rfl fun c' hc' => ⟨hs c' hc', hre (sphere_subset_closedBall hc')⟩))
    ⟨mem_ball_self one_pos, Or.inr rfl⟩ (Metric.dist_mem_uniformity (half_pos hδ))
  have hw : Tendsto (fun z : ℂ => 1 - z) (𝓝[{z | 1 - z ∈ slitPlane}] 1) (𝓝[slitPlane] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, self_mem_nhdsWithin⟩
    have h₁ : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 (1 - 1)) := (continuous_sub_left 1).tendsto 1
    rw [sub_self] at h₁
    exact h₁.mono_left nhdsWithin_le_nhds
  have hv' : {z : ℂ | 1 - z ∈ v} ∈ 𝓝[{z | 1 - z ∈ slitPlane}] 1 :=
    hw.mono_right (nhdsWithin_le_of_mem (inter_mem
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos))
      (mem_of_superset self_mem_nhdsWithin subset_union_left))) hv
  filter_upwards [hv', self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_slitPlane.mem_nhds one_mem_slitPlane)] with z hzv hz₁ hz₀
  -- The maximum principle in `c'` on the disk bounded by the circle.
  have hD : DiffContOnCl ℂ (fun c' => regularizedGaussHypergeometric a b c' z -
      Gamma (c' - a - b) / (Gamma (c' - a) * Gamma (c' - b))) (ball c r) :=
    DifferentiableOn.diffContOnCl fun c' hc' =>
      (differentiableAt_regularizedGaussHypergeometric_sub_Gamma_div hz₁
        (hre (by rwa [closure_ball c hr.ne'] at hc'))).differentiableWithinAt
  rw [dist_eq_norm]
  refine (norm_le_of_forall_mem_frontier_norm_le isBounded_ball hD (C := δ / 2) (fun c' hc' => ?_)
    (subset_closure (mem_ball_self hr))).trans_lt (half_lt_self hδ)
  rw [frontier_ball c hr.ne'] at hc'
  have hJ' := hJ (1 - z) hzv c' hc'
  simp only [mem_ofPred_eq] at hJ'
  rw [← regularizedGaussHypergeometric_eq_unitArgumentExpansion (hs c' hc') hz₀ hz₁,
    unitArgumentExpansion_zero (hs c' hc'), dist_eq_norm] at hJ'
  exact hJ'.le

/-- **Gauss's summation theorem as a limit on the cut plane** (DLMF 15.4.20): when
`Re(c - a - b) > 0`, `F(a, b; c; z) → Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))` as `z → 1` in the
cut plane. At the poles of `Γ(c)` both sides are `0`. -/
theorem tendsto_gaussHypergeometric_one (h : 0 < (c - a - b).re) :
    Tendsto (gaussHypergeometric a b c) (𝓝[{z | 1 - z ∈ slitPlane}] 1)
      (𝓝 (Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b)))) := by
  rw [mul_div_assoc]
  exact ((tendsto_regularizedGaussHypergeometric_one h).const_mul (Gamma c)).congr
    fun z => (gaussHypergeometric_def a b c z).symm

/-- **DLMF 15.4.23** for the regularized function: when `Re(c - a - b) < 0`,
`𝐅(a, b; c; z) / (1 - z)^(c - a - b) → Γ(a + b - c) / (Γ(a) Γ(b))` as `z → 1` in the cut plane. -/
theorem tendsto_regularizedGaussHypergeometric_div_one_sub_cpow (h : (c - a - b).re < 0) :
    Tendsto (fun z => regularizedGaussHypergeometric a b c z / (1 - z) ^ (c - a - b))
      (𝓝[{z | 1 - z ∈ slitPlane}] 1) (𝓝 (Gamma (a + b - c) / (Gamma a * Gamma b))) := by
  have hlim := tendsto_regularizedGaussHypergeometric_one (a := c - a) (b := c - b) (c := c)
    (by simp only [sub_re] at h ⊢; linarith)
  rw [show c - (c - a) - (c - b) = a + b - c by ring, sub_sub_cancel, sub_sub_cancel] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [regularizedGaussHypergeometric_euler a b c z,
    mul_div_cancel_left₀ _ fun h₀ => slitPlane_ne_zero hz ((cpow_eq_zero_iff _ _).mp h₀).1]

/-- **DLMF 15.4.23**: when `Re(c - a - b) < 0`,
`F(a, b; c; z) / (1 - z)^(c - a - b) → Γ(c) Γ(a + b - c) / (Γ(a) Γ(b))` as `z → 1` in the cut
plane. At the poles of `Γ(c)` both sides are `0`. -/
theorem tendsto_gaussHypergeometric_div_one_sub_cpow (h : (c - a - b).re < 0) :
    Tendsto (fun z => gaussHypergeometric a b c z / (1 - z) ^ (c - a - b))
      (𝓝[{z | 1 - z ∈ slitPlane}] 1) (𝓝 (Gamma c * Gamma (a + b - c) / (Gamma a * Gamma b))) := by
  rw [mul_div_assoc]
  exact ((tendsto_regularizedGaussHypergeometric_div_one_sub_cpow h).const_mul (Gamma c)).congr
    fun z => by rw [gaussHypergeometric_def]; ring

/-- Near `w = 0`, the increment of `𝐅(a, b; c; ·)` is small against `w ^ s` when `Re s < 1`,
since it is `O(‖w‖)` while `‖w ^ (-s)‖ ≤ e^{π |Im s|} ‖w‖^{-Re s}` off the cut. -/
private theorem tendsto_regularizedGaussHypergeometric_sub_zero_div_cpow (a b c : ℂ) {s : ℂ}
    (hs : s.re < 1) :
    Tendsto (fun w => (regularizedGaussHypergeometric a b c w -
        regularizedGaussHypergeometric a b c 0) / w ^ s) (𝓝[slitPlane] 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := ((analyticOnNhd_regularizedGaussHypergeometric a b c 0 (by simp)
    ).differentiableAt.isBigO_sub).bound
  refine squeeze_zero_norm' (a := fun w => C * Real.exp (π * |s.im|) * ‖w‖ ^ (1 - s.re)) ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds hC, self_mem_nhdsWithin] with w hw hw₀
    have hw₀' : w ≠ 0 := slitPlane_ne_zero hw₀
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw₀'
    simp only [sub_zero] at hw
    have harg : Real.exp (arg w * s.im) ≤ Real.exp (π * |s.im|) :=
      Real.exp_le_exp.mpr ((le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_arg_le_pi w))
    rw [norm_div, norm_cpow_of_ne_zero hw₀', div_div_eq_mul_div, Real.rpow_sub hpos,
      Real.rpow_one]
    calc ‖regularizedGaussHypergeometric a b c w - regularizedGaussHypergeometric a b c 0‖ *
          Real.exp (arg w * s.im) / ‖w‖ ^ s.re
        ≤ C * ‖w‖ * Real.exp (π * |s.im|) / ‖w‖ ^ s.re := by
          gcongr
          exact (norm_nonneg _).trans hw
      _ = C * Real.exp (π * |s.im|) * (‖w‖ / ‖w‖ ^ s.re) := by ring
  · have h₀ : Tendsto (fun w : ℂ => ‖w‖) (𝓝[slitPlane] 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (sub_pos.mpr hs).ne'] using
      (h₀.rpow_const (Or.inr (sub_pos.mpr hs).le)).const_mul (C * Real.exp (π * |s.im|))

/-- DLMF 15.4.22 where `c - a - b` is not an integer: the next term of the connection formula. -/
private theorem tendsto_regularizedGaussHypergeometric_sub_div_one_sub_cpow_of_sin_ne_zero
    (hre : (c - a - b).re < 1) (hsin : sin (π * (c - a - b)) ≠ 0) :
    Tendsto (fun z => (regularizedGaussHypergeometric a b c z -
        Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) / (1 - z) ^ (c - a - b))
      (𝓝[{z | 1 - z ∈ slitPlane}] 1) (𝓝 (Gamma (a + b - c) / (Gamma a * Gamma b))) := by
  have hs₀ : c - a - b ≠ 0 := fun h₀ => hsin (by rw [h₀, mul_zero, sin_zero])
  have hw : Tendsto (fun z : ℂ => 1 - z) (𝓝[{z | 1 - z ∈ slitPlane}] 1) (𝓝[slitPlane] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, self_mem_nhdsWithin⟩
    have h₁ : Tendsto (fun z : ℂ => 1 - z) (𝓝 1) (𝓝 (1 - 1)) := (continuous_sub_left 1).tendsto 1
    rw [sub_self] at h₁
    exact h₁.mono_left nhdsWithin_le_nhds
  -- The limit of the right side of the connection formula, after subtracting its value at `0`
  -- and dividing by the power.
  have hG (a b c : ℂ) : Tendsto (regularizedGaussHypergeometric a b c) (𝓝[slitPlane] 0)
      (𝓝 (Gamma c)⁻¹) := by
    simpa using ((analyticOnNhd_regularizedGaussHypergeometric a b c 0 (by simp)
      ).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hlim := ((((tendsto_regularizedGaussHypergeometric_sub_zero_div_cpow a b
    (a + b - c + 1) hre).const_mul (Gamma (c - a) * Gamma (c - b))⁻¹).sub
      ((hG (c - a) (c - b) (c - a - b + 1)).const_mul (Gamma a * Gamma b)⁻¹)).const_mul
        (π / sin (π * (c - a - b)))).comp hw
  have hval : π / sin (π * (c - a - b)) * ((Gamma (c - a) * Gamma (c - b))⁻¹ * 0 -
      (Gamma a * Gamma b)⁻¹ * (Gamma (c - a - b + 1))⁻¹) =
        Gamma (a + b - c) / (Gamma a * Gamma b) := by
    have hneg : π * (c - (c - a) - (c - b)) = -(π * (c - a - b)) := by ring
    have hs₀' : c - (c - a) - (c - b) ≠ 0 := by
      rw [show c - (c - a) - (c - b) = -(c - a - b) by ring, neg_ne_zero]
      exact hs₀
    have h := unitArgumentExpansion_zero (a := c - a) (b := c - b) (c := c)
      (by rw [hneg, sin_neg, neg_ne_zero]; exact hsin)
    rw [unitArgumentExpansion, zero_cpow hs₀', zero_mul, zero_mul, sub_zero,
      regularizedGaussHypergeometric_zero, hneg, sin_neg, div_neg,
      show c - (c - a) - (c - b) = a + b - c by ring,
      show c - a + (c - b) - c + 1 = c - a - b + 1 by ring, sub_sub_cancel, sub_sub_cancel] at h
    rw [← h]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_slitPlane.mem_nhds one_mem_slitPlane)] with z hz₁ hz₀
  have hpow : (1 - z) ^ (c - a - b) ≠ 0 :=
    fun h₀ => slitPlane_ne_zero hz₁ ((cpow_eq_zero_iff _ _).mp h₀).1
  have hz := regularizedGaussHypergeometric_eq_unitArgumentExpansion hsin hz₀ hz₁
  rw [unitArgumentExpansion] at hz
  rw [Function.comp_apply, hz, ← unitArgumentExpansion_zero hsin, unitArgumentExpansion,
    zero_cpow hs₀, regularizedGaussHypergeometric_zero]
  simp only [regularizedGaussHypergeometric_zero]
  field_simp
  ring

/-- **DLMF 15.4.22** for the regularized function: when `Re(c - a - b) < 1` and `c ≠ a + b`,
`(𝐅(a, b; c; z) - Γ(c - a - b) / (Γ(c - a) Γ(c - b))) / (1 - z)^(c - a - b)` tends to
`Γ(a + b - c) / (Γ(a) Γ(b))` as `z → 1` in the cut plane. DLMF states the case
`Re(c - a - b) = 0`. Where `c - a - b` is a negative integer, `Γ(c - a - b) = 0` and this is
DLMF 15.4.23. -/
theorem tendsto_regularizedGaussHypergeometric_sub_div_one_sub_cpow (hre : (c - a - b).re < 1)
    (hs : c - a - b ≠ 0) :
    Tendsto (fun z => (regularizedGaussHypergeometric a b c z -
        Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) / (1 - z) ^ (c - a - b))
      (𝓝[{z | 1 - z ∈ slitPlane}] 1) (𝓝 (Gamma (a + b - c) / (Gamma a * Gamma b))) := by
  by_cases hsin : sin (π * (c - a - b)) = 0
  · obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp hsin
    have hk' : c - a - b = k :=
      mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (hk.trans (mul_comm _ _))
    have hk₀ : k < 0 := by
      have h₁ : (k : ℝ) < 1 := by simpa [hk'] using hre
      have h₂ : k ≠ 0 := by rintro rfl; exact hs (by simpa using hk')
      have h₃ : k < 1 := by exact_mod_cast h₁
      omega
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hk₀.le
    have hΓ : Gamma (c - a - b) = 0 := by
      rw [hk']
      push_cast
      exact Gamma_neg_nat_eq_zero n
    rw [hΓ, zero_div]
    simpa using tendsto_regularizedGaussHypergeometric_div_one_sub_cpow
      (by rw [hk', intCast_re]; exact_mod_cast hk₀)
  · exact tendsto_regularizedGaussHypergeometric_sub_div_one_sub_cpow_of_sin_ne_zero hre hsin

/-- **DLMF 15.4.22**: when `Re(c - a - b) < 1` and `c ≠ a + b`,
`(F(a, b; c; z) - Γ(c) Γ(c - a - b) / (Γ(c - a) Γ(c - b))) / (1 - z)^(c - a - b)` tends to
`Γ(c) Γ(a + b - c) / (Γ(a) Γ(b))` as `z → 1` in the cut plane. DLMF states the case
`Re(c - a - b) = 0`. At the poles of `Γ(c)` both sides are `0`. -/
theorem tendsto_gaussHypergeometric_sub_div_one_sub_cpow (hre : (c - a - b).re < 1)
    (hs : c - a - b ≠ 0) :
    Tendsto (fun z => (gaussHypergeometric a b c z -
        Gamma c * Gamma (c - a - b) / (Gamma (c - a) * Gamma (c - b))) / (1 - z) ^ (c - a - b))
      (𝓝[{z | 1 - z ∈ slitPlane}] 1) (𝓝 (Gamma c * Gamma (a + b - c) / (Gamma a * Gamma b))) := by
  have h :=
    (tendsto_regularizedGaussHypergeometric_sub_div_one_sub_cpow hre hs).const_mul (Gamma c)
  rw [← mul_div_assoc] at h
  exact h.congr fun z => by rw [gaussHypergeometric_def]; ring

end Complex

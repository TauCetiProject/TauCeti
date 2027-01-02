/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.TangentCone.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.OperatorNorm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
import TauCeti.Analysis.Normed.Module.Ball.Punctured

/-!
# Kernels of the oblique derivative problem on the disc

Let `D` be the unit disc in `ℂ = ℝ²`, and let `u` be `C²` on the closed disc and harmonic in the
open disc. For `w : ℕ`, the oblique derivative in the direction `β(z) = z^w` on the unit circle
is `β · ∇u = Re(z^w) u_x + Im(z^w) u_y` when `u` is viewed as a function on `ℝ²`. The two
theorems below describe the kernel of `u ↦ (Δu, β · ∇u)` on `C²` functions:

* for `w = 0` (`β = 1`), `u` is affine in the imaginary part, `u(z) = a + c z.im`
  (`ContDiffOn.exists_eq_add_mul_im_of_laplacian_eq_zero`);
* for `w ≥ 1`, `u` is constant (`ContDiffOn.apply_eq_apply_zero_of_laplacian_eq_zero`).

For the proof, form the complex gradient `f = u_x - i u_y` on the closed disc. It is holomorphic in
the open disc, and the boundary condition reads `Re(z^w f) = 0` on the unit circle. The real part
`Re(z^w f)` is harmonic in the disc and zero on its boundary, hence zero throughout the disc by
Dirichlet uniqueness. An analytic function whose real part is zero is a purely imaginary
constant, so `z^w f = d i` for some `d : ℝ`. For `w = 0`, integrating `f = d i` gives
`u(z) = u(0) - d z.im`; for `w ≥ 1`, evaluating at `0` forces `d = 0`, and continuity at `0`
then gives `f = 0`, hence `u` is constant.

## Main results

* `ContDiffOn.exists_eq_add_mul_im_of_laplacian_eq_zero`: the kernel for `β = 1`.
* `ContDiffOn.apply_eq_apply_zero_of_laplacian_eq_zero`: the kernel for `β = z^w`, `w ≥ 1`.
* `TauCeti.exists_eq_add_mul_im_of_harmonicOnNhd` and
  `TauCeti.apply_eq_apply_zero_of_harmonicOnNhd`: the same kernel statements under the weaker
  hypotheses `C¹` on the closed disc and harmonic in the open disc.

## References

* W. L. Wendland, *Elliptic systems in the plane*, Pitman (1979), Chapter 4.
* D. Gilbarg and N. S. Trudinger, *Elliptic partial differential equations of second order*,
  Springer (2001), Section 6.7.
-/

public section

noncomputable section

open Complex Set Metric Module Filter Topology InnerProductSpace
open scoped ComplexConjugate ContDiff Laplacian InnerProductSpace Topology

namespace TauCeti

private noncomputable def discPartial (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderivWithin ℝ u (closedBall (0 : ℂ) 1) z 1 : ℂ) -
    I * (fderivWithin ℝ u (closedBall (0 : ℂ) 1) z I : ℂ)

private theorem continuousOn_discPartial {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u (closedBall (0 : ℂ) 1)) :
    ContinuousOn (discPartial u) (closedBall (0 : ℂ) 1) := by
  have hD := hu.continuousOn_fderivWithin
    (TauCeti.uniqueDiffOn_closedBall 0 zero_lt_one) (by norm_num)
  have h₁ : ContinuousOn
      (fun z ↦ (fderivWithin ℝ u (closedBall (0 : ℂ) 1) z 1 : ℂ))
      (closedBall (0 : ℂ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn (hD.clm_apply continuousOn_const)
  have h₂ : ContinuousOn
      (fun z ↦ (fderivWithin ℝ u (closedBall (0 : ℂ) 1) z I : ℂ))
      (closedBall (0 : ℂ) 1) :=
    Complex.continuous_ofReal.comp_continuousOn (hD.clm_apply continuousOn_const)
  exact h₁.sub (continuousOn_const.mul h₂)

private theorem discPartial_eq_fderiv {u : ℂ → ℝ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    discPartial u z = (fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ) := by
  unfold discPartial
  simp only [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz)]

private theorem differentiableOn_discPartial {u : ℂ → ℝ}
    (hH : HarmonicOnNhd u (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (discPartial u) (ball (0 : ℂ) 1) := by
  have hfull : DifferentiableOn ℂ
      (fun z ↦ (fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ))
      (ball (0 : ℂ) 1) := fun z hz ↦
    (HarmonicAt.differentiableAt_complex_partial (hH z hz)).differentiableWithinAt
  exact DifferentiableOn.congr (f₁ := discPartial u) hfull
    fun z hz ↦ discPartial_eq_fderiv hz

private theorem re_pow_mul_discPartial (u : ℂ → ℝ) (w : ℕ) (z : ℂ) :
    (z ^ w * discPartial u z).re =
      fderivWithin ℝ u (closedBall (0 : ℂ) 1) z (z ^ w) := by
  rw [(fderivWithin ℝ u (closedBall (0 : ℂ) 1) z).apply_eq_re_smul_one_add_im_smul_I (z ^ w)]
  simp [discPartial, Complex.mul_re, Complex.mul_im]

private theorem exists_pow_mul_discPartial_eq {w : ℕ} {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u (closedBall (0 : ℂ) 1))
    (hH : HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ sphere (0 : ℂ) 1,
      fderivWithin ℝ u (closedBall (0 : ℂ) 1) z (z ^ w) = 0) :
    ∃ d : ℝ, ∀ z ∈ ball (0 : ℂ) 1, z ^ w * discPartial u z = (d : ℂ) * I := by
  set F : ℂ → ℂ := fun z ↦ z ^ w * discPartial u z with hF
  have hFdiff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (differentiableOn_id.pow w).mul (differentiableOn_discPartial hH)
  have hFan : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) :=
    hFdiff.analyticOnNhd isOpen_ball
  have hFcont : ContinuousOn F (closedBall (0 : ℂ) 1) :=
    (continuousOn_id.pow w).mul (continuousOn_discPartial hu)
  have hReCont : ContinuousOn (fun z ↦ (F z).re) (closedBall (0 : ℂ) 1) :=
    Complex.continuous_re.comp_continuousOn hFcont
  have hReHarmBall : HarmonicOnNhd (fun z ↦ (F z).re) (ball (0 : ℂ) 1) :=
    fun z hz ↦ (hFan z hz).harmonicAt_re
  have hReHarm : HarmonicOnNhd (fun z ↦ (F z).re)
      (interior (closedBall (0 : ℂ) 1)) := by
    rwa [interior_closedBall 0 one_ne_zero]
  have hReZero : EqOn (fun z ↦ (F z).re) (fun _ ↦ 0) (closedBall (0 : ℂ) 1) := by
    apply TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier
      (isCompact_closedBall (0 : ℂ) 1) hReCont continuousOn_const hReHarm
      (harmonicOnNhd_const 0)
    intro z hz
    rw [frontier_closedBall 0 one_ne_zero] at hz
    rw [hF]
    rw [re_pow_mul_discPartial u w z]
    exact hb z hz
  obtain ⟨d, hd⟩ := hFan.eq_re_add_const_mul_I_of_re_eq_const (c₀ := 0)
    (fun z hz ↦ hReZero (ball_subset_closedBall hz)) isOpen_ball
    (isConnected_ball zero_lt_one)
  refine ⟨d, fun z hz ↦ ?_⟩
  simpa using hd z hz

private theorem eqOn_affine_of_discPartial_eq {u : ℂ → ℝ} {d : ℝ}
    (hu : ContDiffOn ℝ 1 u (closedBall (0 : ℂ) 1))
    (hd : ∀ z ∈ ball (0 : ℂ) 1, discPartial u z = (d : ℂ) * I) :
    EqOn u (fun z ↦ u 0 + (-d) * z.im) (closedBall (0 : ℂ) 1) := by
  have hderiv₁ : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z 1 = 0 := by
    intro z hz
    have h := congrArg Complex.re (hd z hz)
    rw [discPartial_eq_fderiv hz] at h
    simpa using h
  have hderivI : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ u z I = -d := by
    intro z hz
    have h := congrArg Complex.im (hd z hz)
    rw [discPartial_eq_fderiv hz] at h
    have h' : -fderiv ℝ u z I = d := by simpa using h
    linarith
  let v : ℂ → ℝ := fun z ↦ u 0 + (-d) * z.im
  have hvHas (z : ℂ) : HasFDerivAt v ((-d) • Complex.imCLM) z := by
    simpa only [v, Pi.smul_apply, smul_eq_mul, Complex.imCLM_apply] using
      ((Complex.imCLM.hasFDerivAt (x := z)).const_smul (-d)).const_add (u 0)
  have huDiff : DifferentiableOn ℝ u (ball (0 : ℂ) 1) :=
    (hu.differentiableOn one_ne_zero).mono ball_subset_closedBall
  have hvDiff : DifferentiableOn ℝ v (ball (0 : ℂ) 1) := fun z _ ↦
    (hvHas z).differentiableAt.differentiableWithinAt
  have hball : EqOn u v (ball (0 : ℂ) 1) := by
    refine isOpen_ball.eqOn_of_fderiv_eq (convex_ball 0 1).isPreconnected
      huDiff hvDiff ?_ (mem_ball_self zero_lt_one) (by simp [v])
    intro z hz
    rw [(hvHas z).fderiv]
    ext a
    rw [(fderiv ℝ u z).apply_eq_re_smul_one_add_im_smul_I a, hderiv₁ z hz, hderivI z hz]
    simp [smul_eq_mul, mul_comm]
  have hvcont : ContinuousOn v (closedBall (0 : ℂ) 1) := by
    dsimp [v]
    fun_prop
  refine Set.EqOn.of_subset_closure hball hu.continuousOn hvcont
    ball_subset_closedBall ?_
  rw [closure_ball 0 one_ne_zero]

private theorem discPartial_eq_zero_of_pow_mul_eq_zero {w : ℕ}
    {u : ℂ → ℝ} (hu : ContDiffOn ℝ 1 u (closedBall (0 : ℂ) 1))
    (h : ∀ z ∈ ball (0 : ℂ) 1, z ^ w * discPartial u z = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, discPartial u z = 0 := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → discPartial u z = 0 := by
    intro z hz hz0
    exact (mul_eq_zero.mp (h z hz)).resolve_left (pow_ne_zero w hz0)
  have hclosed : EqOn (discPartial u) (fun _ ↦ 0) (closedBall (0 : ℂ) 1) := by
    refine Set.EqOn.of_subset_closure (s := ball (0 : ℂ) 1 \ {0})
      (t := closedBall (0 : ℂ) 1) ?_ (continuousOn_discPartial hu) continuousOn_const
      (fun z hz ↦ ball_subset_closedBall hz.1) ?_
    · intro z hz
      exact hne z hz.1 (by simpa using hz.2)
    · rw [TauCeti.closure_ball_sdiff_singleton 0 one_ne_zero]
  intro z hz
  exact hclosed (ball_subset_closedBall hz)

theorem exists_eq_add_mul_im_of_harmonicOnNhd {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u (closedBall (0 : ℂ) 1))
    (hH : HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, fderivWithin ℝ u (closedBall (0 : ℂ) 1) z 1 = 0) :
    ∃ a c : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, u z = a + c * z.im := by
  have hb' : ∀ z ∈ sphere (0 : ℂ) 1,
      fderivWithin ℝ u (closedBall (0 : ℂ) 1) z (z ^ 0) = 0 := by
    intro z hz
    simpa using hb z hz
  obtain ⟨d, hd⟩ := exists_pow_mul_discPartial_eq (w := 0) hu hH hb'
  have hd' : ∀ z ∈ ball (0 : ℂ) 1, discPartial u z = (d : ℂ) * I := by
    intro z hz
    simpa using hd z hz
  have h := eqOn_affine_of_discPartial_eq hu hd'
  refine ⟨u 0, -d, fun z hz ↦ ?_⟩
  simpa using h hz

theorem apply_eq_apply_zero_of_harmonicOnNhd {w : ℕ} {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 1 u (closedBall (0 : ℂ) 1)) (hw : 1 ≤ w)
    (hH : HarmonicOnNhd u (ball (0 : ℂ) 1))
    (hb : ∀ z ∈ sphere (0 : ℂ) 1,
      fderivWithin ℝ u (closedBall (0 : ℂ) 1) z (z ^ w) = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, u z = u 0 := by
  obtain ⟨d, hd⟩ := exists_pow_mul_discPartial_eq hu hH hb
  have h0 := hd 0 (mem_ball_self zero_lt_one)
  rw [zero_pow (by omega : w ≠ 0), zero_mul] at h0
  have hd0 : d = 0 := by
    have him : (0 : ℝ) = d := by simpa using congrArg Complex.im h0
    exact him.symm
  have hprod : ∀ z ∈ ball (0 : ℂ) 1, z ^ w * discPartial u z = 0 := by
    intro z hz
    rw [hd z hz, hd0]
    simp
  have hDzero := discPartial_eq_zero_of_pow_mul_eq_zero hu hprod
  have hfinal := eqOn_affine_of_discPartial_eq (d := 0) hu
    (fun z hz ↦ by simp [hDzero z hz])
  intro z hz
  simpa using hfinal hz

/-- **The kernel of the oblique derivative problem on the disc for `β = 1`.** A function of
class `C²` on the closed unit disc, harmonic in the open disc, with `∂_x u = 0` on the unit
circle is `a + c Im z`. -/
theorem _root_.ContDiffOn.exists_eq_add_mul_im_of_laplacian_eq_zero {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u (closedBall (0 : ℂ) 1))
    (hΔ : ∀ z ∈ ball (0 : ℂ) 1, Δ u z = 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, fderivWithin ℝ u (closedBall (0 : ℂ) 1) z 1 = 0) :
    ∃ a c : ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, u z = a + c * z.im := by
  have hH : HarmonicOnNhd u (ball (0 : ℂ) 1) :=
    (hu.mono ball_subset_closedBall).harmonicOnNhd_of_laplacian_eq_zero isOpen_ball hΔ
  exact exists_eq_add_mul_im_of_harmonicOnNhd (hu.of_le (by norm_num)) hH hb

/-- **The kernel of the oblique derivative problem on the disc for `β = z^w`, `w ≥ 1`.** A
function of class `C²` on the closed unit disc, harmonic in the open disc, with
`z^w · ∇u = 0` on the unit circle is constant. -/
theorem _root_.ContDiffOn.apply_eq_apply_zero_of_laplacian_eq_zero {w : ℕ} {u : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u (closedBall (0 : ℂ) 1)) (hw : 1 ≤ w)
    (hΔ : ∀ z ∈ ball (0 : ℂ) 1, Δ u z = 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, fderivWithin ℝ u (closedBall (0 : ℂ) 1) z (z ^ w) = 0) :
    ∀ z ∈ closedBall (0 : ℂ) 1, u z = u 0 := by
  have hH : HarmonicOnNhd u (ball (0 : ℂ) 1) :=
    (hu.mono ball_subset_closedBall).harmonicOnNhd_of_laplacian_eq_zero isOpen_ball hΔ
  exact apply_eq_apply_zero_of_harmonicOnNhd (hu.of_le (by norm_num)) hw hH hb

end TauCeti

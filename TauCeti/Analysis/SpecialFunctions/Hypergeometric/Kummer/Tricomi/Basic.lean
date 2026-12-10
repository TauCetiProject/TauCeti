/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Bracket
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Complex.PartialDslope
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.IntegerCompl

/-!
# Tricomi's function on the logarithmic plane

Tricomi's function is `U(a, b, exp w) = π F(a, b, w) / sin(πb)` away from integer `b`,
where `F` is `Complex.kummerUBracket`. At an integer `n`, its value is
`(-1)ⁿ ∂_b F(a, n, w)`. The two formulas define `Complex.kummerULog`, an entire function
of `(a, b, w)`. Composing with the principal logarithm defines `Complex.kummerU`,
holomorphic in its argument on the slit plane.

The cancellation at integer `b` is joint in all three variables: locally the quotient is
the ratio of coordinate divided differences of the bracket and the sine, using
`TauCeti.differentiable_partialDslope`. This permits
parameter differentiation across the integers, as needed for identities between solutions
of Kummer's equation.

## References

* NIST Digital Library of Mathematical Functions, 13.2.42, <https://dlmf.nist.gov/13.2.E42>.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press,
  2010, (6.3.2).
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

open scoped Classical in
/-- Tricomi's function `U(a, b, exp w)` on the logarithmic plane. At integer `b = n`,
the removable value is `(-1)ⁿ ∂_b F(a, n, w)`, with `(-1)ⁿ` written `cos(πb)`. -/
def kummerULog (a b w : ℂ) : ℂ :=
  if ∃ n : ℤ, (n : ℂ) = b then
    cos (π * b) * deriv (fun c => kummerUBracket a c w) b
  else π / sin (π * b) * kummerUBracket a b w

/-- Tricomi's function on the principal branch. Its value at `z = 0` is a junk value. -/
def kummerU (a b z : ℂ) : ℂ := kummerULog a b (log z)

/-- The principal branch is obtained by evaluating the logarithmic-plane function at `log z`. -/
theorem kummerU_def (a b z : ℂ) : kummerU a b z = kummerULog a b (log z) := (rfl)

/-- The bracket formula for Tricomi's function off the integer denominator parameters. -/
theorem kummerULog_eq_div_sin (a : ℂ) {b : ℂ} (hb : ∀ n : ℤ, b ≠ n) (w : ℂ) :
    kummerULog a b w = π / sin (π * b) * kummerUBracket a b w := by
  rw [kummerULog, ite_eq_right]
  rintro ⟨n, rfl⟩
  exact hb n rfl

/-- At integer `b = n`, Tricomi's function is `(-1)ⁿ` times the parameter derivative
of its bracket. -/
theorem kummerULog_intCast (a w : ℂ) (n : ℤ) :
    kummerULog a n w = (-1) ^ n * deriv (fun b => kummerUBracket a b w) n := by
  rw [kummerULog, ite_eq_left ⟨n, rfl⟩, mul_comm (π : ℂ), cos_int_mul_pi]

/-- Near `b = n`, cancellation of the common factor `b - n` expresses Tricomi's function
as a quotient of divided differences, uniformly in `a` and `w`. -/
private theorem kummerULog_eq_dslope_div_dslope (a w : ℂ) (n : ℤ) {b : ℂ}
    (hb : b ∈ Metric.ball (n : ℂ) 1) :
    kummerULog a b w = π * dslope (fun c => kummerUBracket a c w) n b /
      dslope (fun c : ℂ => sin (π * c)) n b := by
  by_cases hbn : b = n
  · subst b
    rw [kummerULog_intCast, dslope_same, dslope_same,
      deriv_sin_pi_mul_intCast]
    field_simp
    simp [pow_two, ← mul_zpow]
  · rw [kummerULog_eq_div_sin a (TauCeti.ne_intCast_of_mem_ball hb hbn),
      dslope_of_ne _ hbn, dslope_of_ne _ hbn, slope_def_field, slope_def_field,
      kummerUBracket_intCast, mul_comm (π : ℂ) (n : ℂ), sin_int_mul_pi, sub_zero,
      sub_zero]
    field_simp

/-- Coordinate division of the entire bracket is jointly holomorphic in `(a, b, w)`. -/
private theorem differentiable_dslope_kummerUBracket (n : ℤ) :
    Differentiable ℂ fun p : ℂ × ℂ × ℂ =>
      dslope (fun c => kummerUBracket p.1 c p.2.2) n p.2.1 := by
  let F : (Fin 3 → ℂ) → ℂ := fun p => kummerUBracket (p 0) (p 1) (p 2)
  have hF : Differentiable ℂ F :=
    Differentiable.kummerUBracket (by fun_prop) (by fun_prop) (by fun_prop)
  have hD := TauCeti.differentiable_partialDslope hF (1 : Fin 3) (n : ℂ)
  have hP : Differentiable ℂ fun p : ℂ × ℂ × ℂ => ![p.1, p.2.1, p.2.2] := by
    refine differentiable_pi.2 fun i => ?_
    fin_cases i <;> simp
  simpa [TauCeti.partialDslope_apply, F, Function.comp_def] using hD.comp hP

/-- Tricomi's function on the logarithmic plane is jointly entire in `(a, b, w)`, including
integer `b`. -/
theorem differentiable_kummerULog :
    Differentiable ℂ fun p : ℂ × ℂ × ℂ => kummerULog p.1 p.2.1 p.2.2 := by
  intro p
  by_cases hb : ∃ n : ℤ, (n : ℂ) = p.2.1
  · obtain ⟨n, hn⟩ := hb
    have hs : Differentiable ℂ fun c : ℂ => sin (π * c) := by fun_prop
    have hd : Differentiable ℂ (dslope (fun c : ℂ => sin (π * c)) n) :=
      fun c => ((differentiableOn_dslope univ_mem).2 hs.differentiableOn).differentiableAt
        univ_mem
    have hden : dslope (fun c : ℂ => sin (π * c)) n p.2.1 ≠ 0 := by
      rw [← hn, dslope_same, deriv_sin_pi_mul_intCast]
      exact mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (zpow_ne_zero _ (by norm_num))
    have hquot : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ =>
        π * dslope (fun c => kummerUBracket q.1 c q.2.2) n q.2.1 /
          dslope (fun c : ℂ => sin (π * c)) n q.2.1) p := by
      simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using
        ((differentiable_dslope_kummerUBracket n p).const_mul (π : ℂ)).mul
          (((hd.comp differentiable_snd.fst) p).inv hden)
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.fst.tendsto p).eventually
      (Metric.ball_mem_nhds p.2.1 one_pos)] with q hq
    exact kummerULog_eq_dslope_div_dslope q.1 q.2.2 n (by rwa [hn])
  · have hs : sin (π * p.2.1) ≠ 0 :=
      sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr hb)
    have hsin : Differentiable ℂ fun q : ℂ × ℂ × ℂ => sin (π * q.2.1) := by fun_prop
    have hquot : DifferentiableAt ℂ (fun q : ℂ × ℂ × ℂ =>
        π / sin (π * q.2.1) * kummerUBracket q.1 q.2.1 q.2.2) p := by
      simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def, Function.comp_def] using
        (((hsin p).inv hs).const_mul (π : ℂ)).mul (differentiable_kummerUBracket p)
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [(hsin p).continuousAt.eventually_ne hs] with q hq
    apply kummerULog_eq_div_sin
    intro n hn
    apply hq
    rw [hn, mul_comm (π : ℂ), sin_int_mul_pi]

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g h : E → ℂ}
  {s : Set E} {x : E}

/-- Composition with Tricomi's entire logarithmic-plane function preserves differentiability
within a set. -/
@[fun_prop]
theorem _root_.DifferentiableWithinAt.kummerULog (hf : DifferentiableWithinAt ℂ f s x)
    (hg : DifferentiableWithinAt ℂ g s x) (hh : DifferentiableWithinAt ℂ h s x) :
    DifferentiableWithinAt ℂ (fun y => kummerULog (f y) (g y) (h y)) s x :=
  ((differentiable_kummerULog _).comp_differentiableWithinAt x (hf.prodMk (hg.prodMk hh)) :)

/-- Composition with Tricomi's entire logarithmic-plane function preserves differentiability
at a point. -/
@[fun_prop]
theorem _root_.DifferentiableAt.kummerULog (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x) :
    DifferentiableAt ℂ (fun y => kummerULog (f y) (g y) (h y)) x :=
  ((differentiable_kummerULog _).comp x (hf.prodMk (hg.prodMk hh)) :)

/-- Composition with Tricomi's entire logarithmic-plane function preserves differentiability
on a set. -/
@[fun_prop]
theorem _root_.DifferentiableOn.kummerULog (hf : DifferentiableOn ℂ f s)
    (hg : DifferentiableOn ℂ g s) (hh : DifferentiableOn ℂ h s) :
    DifferentiableOn ℂ (fun y => kummerULog (f y) (g y) (h y)) s := fun x hx =>
  (hf x hx).kummerULog (hg x hx) (hh x hx)

/-- Composition with Tricomi's entire logarithmic-plane function preserves differentiability. -/
@[fun_prop]
theorem _root_.Differentiable.kummerULog (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) :
    Differentiable ℂ fun y => kummerULog (f y) (g y) (h y) := fun x =>
  (hf x).kummerULog (hg x) (hh x)

end Comp

/-- Tricomi's logarithmic-plane function is jointly continuous in all three variables. -/
theorem continuous_kummerULog :
    Continuous fun p : ℂ × ℂ × ℂ => kummerULog p.1 p.2.1 p.2.2 :=
  differentiable_kummerULog.continuous

/-- Composition with Tricomi's logarithmic-plane function preserves continuity. -/
@[fun_prop]
theorem _root_.Continuous.kummerULog {X : Type*} [TopologicalSpace X]
    {f g h : X → ℂ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => kummerULog (f x) (g x) (h x) :=
  continuous_kummerULog.comp (hf.prodMk (hg.prodMk hh))

/-- At integer `b`, the derivative prescription is the limit of the noninteger bracket
formula (DLMF 13.2.42). -/
theorem tendsto_kummerULog_intCast (a w : ℂ) (n : ℤ) :
    Tendsto (fun b => π / sin (π * b) * kummerUBracket a b w)
      (𝓝[≠] (n : ℂ)) (𝓝 (kummerULog a n w)) := by
  have hc : Continuous fun b => kummerULog a b w :=
    (continuous_const.kummerULog continuous_id continuous_const)
  refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) one_pos),
    self_mem_nhdsWithin] with b hb hne
  exact kummerULog_eq_div_sin a (TauCeti.ne_intCast_of_mem_ball hb hne) w

/-- The logarithmic-plane function agrees with the principal branch in the strip of the
principal logarithm. -/
theorem kummerU_exp (a b : ℂ) {w : ℂ} (h₁ : -π < w.im) (h₂ : w.im ≤ π) :
    kummerU a b (exp w) = kummerULog a b w := by
  rw [kummerU_def, log_exp h₁ h₂]

/-- The principal-branch bracket formula for Tricomi's function (DLMF 13.2.42). -/
theorem kummerU_eq_div_sin (a : ℂ) {b z : ℂ} (hb : ∀ n : ℤ, b ≠ n) (hz : z ≠ 0) :
    kummerU a b z = π / sin (π * b) *
      (regularizedHGFun {a} {b} z / Gamma (a - b + 1) -
        z ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} z / Gamma a) := by
  rw [kummerU_def, kummerULog_eq_div_sin a hb, kummerUBracket_def, exp_log hz,
    cpow_def_of_ne_zero hz, mul_comm (log z)]

/-- Tricomi's principal branch is holomorphic on the slit plane for all parameters. -/
theorem analyticOnNhd_kummerU (a b : ℂ) : AnalyticOnNhd ℂ (kummerU a b) slitPlane := by
  intro z hz
  exact ((differentiable_const a).kummerULog (differentiable_const b) differentiable_id
    ).analyticAt (log z) |>.comp (analyticAt_clog hz)

/-- Tricomi's function is entire in both parameters at each fixed principal argument. -/
theorem differentiable_kummerU_left (z : ℂ) :
    Differentiable ℂ fun p : ℂ × ℂ => kummerU p.1 p.2 z := by
  simp only [kummerU_def]
  exact differentiable_fst.kummerULog differentiable_snd (differentiable_const _)

/-- The elementary case `U(0, b, exp w) = 1` holds at every parameter, including integers
(DLMF 13.6.3). -/
@[simp]
theorem kummerULog_zero_left (b w : ℂ) : kummerULog 0 b w = 1 := by
  by_cases hb : ∃ n : ℤ, (n : ℂ) = b
  · obtain ⟨n, rfl⟩ := hb
    rw [kummerULog_intCast, funext (fun b => kummerUBracket_zero_left b w),
      deriv_div_const, deriv_sin_pi_mul_intCast]
    simp [← mul_zpow]
  · have hs : sin (π * b) ≠ 0 :=
      sin_pi_mul_ne_zero (mem_integerComplement_iff.mpr hb)
    rw [kummerULog, ite_eq_right hb, kummerUBracket_zero_left]
    field_simp

/-- The elementary case `U(0, b, z) = 1` on the principal branch (DLMF 13.6.3). -/
@[simp]
theorem kummerU_zero_left (b z : ℂ) : kummerU 0 b z = 1 := by
  rw [kummerU_def, kummerULog_zero_left]

/-- The elementary case `U(a, a + 1, exp w) = exp (-a w)` on the logarithmic plane, at every
parameter (DLMF 13.6.4). Off the integers it is the bracket identity
`Complex.kummerUBracket_add_one`, and both sides are continuous in `a`. -/
theorem kummerULog_add_one (a w : ℂ) : kummerULog a (a + 1) w = exp (-(a * w)) := by
  refine congrFun (Continuous.ext_on dense_integerComplement
    (f := fun a ↦ kummerULog a (a + 1) w) (g := fun a ↦ exp (-(a * w)))
    (by fun_prop) (by fun_prop) fun a ha ↦ ?_) a
  have ha1 := (add_intCast_mem_integerComplement 1).mpr ha
  rw [Int.cast_one] at ha1
  have hb (n : ℤ) : a + 1 ≠ n := fun h ↦ mem_integerComplement_iff.mp ha1 ⟨n, h.symm⟩
  have hs : sin (π * a) ≠ 0 := sin_pi_mul_ne_zero ha
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp only
  rw [kummerULog_eq_div_sin a hb, kummerUBracket_add_one, mul_add, mul_one, sin_add_pi]
  field_simp

/-- **DLMF 13.6.4**: `U(a, a + 1, z) = z ^ (-a)` on the principal branch, for `z ≠ 0` and every
`a`. -/
theorem kummerU_add_one (a : ℂ) {z : ℂ} (hz : z ≠ 0) : kummerU a (a + 1) z = z ^ (-a) := by
  rw [kummerU_def, kummerULog_add_one, cpow_def_of_ne_zero hz, mul_neg, mul_comm]

end Complex

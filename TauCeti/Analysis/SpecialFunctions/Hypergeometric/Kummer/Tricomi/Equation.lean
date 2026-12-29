/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Kummer's equation for Tricomi's function

Tricomi's function satisfies `z u'' + (b - z) u' - a u = 0` on the slit plane for
every pair of parameters. Off integer `b`, this follows from its expression in the two
regularized Frobenius solutions. At integer `b`, it follows by continuity in the parameter:
joint holomorphy of `U` also gives joint holomorphy of its argument derivatives.

For every `c` with `e^c = -1`, the function `e^z U(b - a, b, e^c z)` is a solution of the same
equation on the slit plane. This follows from its derivative and the contiguous relations. For
`c = ±πi` it is the second solution of DLMF 13.2.24 and 13.2.25, linearly independent of
`U(a, b, z)` for all `a` and `b` by `Complex.wronskian_kummerU_exp_mul_kummerULog`.

On the logarithmic plane, `u(w) = U(a, b, exp w)` satisfies the transported equation
`u'' - (1 - b + exp w) u' - a exp w u = 0` at every `w`, on every sheet: it holds on the strip
of the principal logarithm by the chain rule, and everywhere by the identity theorem, since
`u` is entire.

Reference: NIST Digital Library of Mathematical Functions, 13.2.1, 13.2.24, 13.2.25 and
13.2.42, <https://dlmf.nist.gov/13.2>.
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

/-- Off integer `b`, Tricomi's equation follows from its two Frobenius solutions. -/
private theorem kummerU_kummer_equation_of_not_int (a : ℂ) {b z : ℂ}
    (hb : ∀ n : ℤ, b ≠ n) (hz : z ∈ slitPlane) :
    z * deriv^[2] (kummerU a b) z + (b - z) * deriv (kummerU a b) z -
      a * kummerU a b z = 0 := by
  let f := regularizedHGFun {a} {b}
  let g := fun t : ℂ => t ^ (1 - b) * regularizedHGFun {a - b + 1} {2 - b} t
  let c := π / sin (π * b) / Gamma (a - b + 1)
  let d := π / sin (π * b) / Gamma a
  have hf : ContDiffAt ℂ 2 f z :=
    (differentiable_regularizedHGFun_of_card_le (by simp)).contDiff.contDiffAt
  have hg : ContDiffAt ℂ 2 g z :=
    ((differentiableOn_cpow_mul_regularizedHGFun_singleton a b).contDiffOn
      isOpen_slitPlane).contDiffAt (isOpen_slitPlane.mem_nhds hz)
  have heq : kummerU a b =ᶠ[𝓝 z] fun t => c * f t - d * g t := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht
    rw [kummerU_eq_div_sin a hb (slitPlane_ne_zero ht)]
    dsimp [c, d, f, g]
    ring
  have hD (k : ℕ) (hk : k ≤ 2) :
      iteratedDeriv k (kummerU a b) z = c * iteratedDeriv k f z - d * iteratedDeriv k g z := by
    have hfk : ContDiffAt ℂ k f z := hf.of_le (by exact_mod_cast hk)
    have hgk : ContDiffAt ℂ k g z := hg.of_le (by exact_mod_cast hk)
    rw [(heq.iteratedDeriv k).eq_of_nhds,
      iteratedDeriv_fun_sub (contDiffAt_const.mul hfk) (contDiffAt_const.mul hgk),
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have h₁ := hD 1 (by decide)
  simp only [iteratedDeriv_one] at h₁
  rw [← iteratedDeriv_eq_iterate, hD 2 le_rfl, h₁, heq.eq_of_nhds]
  have hfode := regularizedHGFun_singleton_ode a b z
  have hgode := cpow_mul_regularizedHGFun_singleton_ode a b hz
  rw [← iteratedDeriv_eq_iterate] at hfode hgode
  linear_combination c * hfode - d * hgode

/-- All argument derivatives of Tricomi's function are jointly holomorphic in `b` and `z`
on the slit plane. This controls the equation at integer parameters. -/
private theorem analyticOnNhd_iteratedDeriv_kummerU (a : ℂ) (k : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => iteratedDeriv k (kummerU a p.1) p.2)
      (univ ×ˢ slitPlane) := by
  induction k with
  | zero =>
    simp only [iteratedDeriv_zero]
    intro p hp
    have h : DifferentiableOn ℂ (fun q : ℂ × ℂ => kummerU a q.1 q.2)
        (univ ×ˢ slitPlane) := by
      simp only [kummerU_def]
      exact (differentiableOn_const _).kummerULog differentiableOn_fst
        (fun q hq => ((differentiableAt_log hq.2).comp q differentiableAt_snd
          ).differentiableWithinAt)
    exact h.analyticAt_of_finiteDimensional
      ((isOpen_univ.prod isOpen_slitPlane).mem_nhds hp)
  | succ k ih =>
    let F := fun p : ℂ × ℂ => iteratedDeriv k (kummerU a p.1) p.2
    have heq (p : ℂ × ℂ) (hp : p ∈ univ ×ˢ slitPlane) :
        fderiv ℂ F p (0, 1) = iteratedDeriv (k + 1) (kummerU a p.1) p.2 := by
      rw [iteratedDeriv_succ]
      simpa only [F, Function.comp_def, id_eq, Prod.mk.eta] using
        ((ih p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
          ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
    intro p hp
    have hA : AnalyticAt ℂ (fun q => fderiv ℂ F q (0, 1)) p :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).analyticAt _).comp
        (ih p hp).fderiv
    exact hA.congr (Filter.eventually_of_mem
      ((isOpen_univ.prod isOpen_slitPlane).mem_nhds hp) heq)

/-- Tricomi's function satisfies Kummer's equation on the slit plane for all parameters,
including integer `b` (DLMF 13.2.1). -/
theorem kummerU_kummer_equation (a b : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z * deriv^[2] (kummerU a b) z + (b - z) * deriv (kummerU a b) z -
      a * kummerU a b z = 0 := by
  have hP : Continuous (fun c : ℂ => (c, z)) := continuous_id.prodMk continuous_const
  have hD (k : ℕ) : Continuous fun c => iteratedDeriv k (kummerU a c) z :=
    continuous_iff_continuousAt.2 fun c =>
      ((analyticOnNhd_iteratedDeriv_kummerU a k (c, z) ⟨mem_univ _, hz⟩).continuousAt.comp
        (f := fun c : ℂ => (c, z)) hP.continuousAt :)
  have hc : Continuous fun c => z * iteratedDeriv 2 (kummerU a c) z +
      (c - z) * iteratedDeriv 1 (kummerU a c) z - a * kummerU a c z :=
    ((hD 2).const_mul z |>.add ((continuous_id.sub continuous_const).mul (hD 1))).sub
      ((hD 0).const_mul a)
  have heq : (fun c => z * iteratedDeriv 2 (kummerU a c) z +
      (c - z) * iteratedDeriv 1 (kummerU a c) z - a * kummerU a c z) = fun _ => 0 := by
    have hdense : Dense ((Set.range ((↑) : ℤ → ℂ))ᶜ) :=
      Set.Countable.dense_compl (𝕜 := ℂ) (Set.countable_range _)
    apply Continuous.ext_on hdense hc continuous_const
    intro c hc
    simp only [iteratedDeriv_eq_iterate, Function.iterate_one]
    exact kummerU_kummer_equation_of_not_int a (fun n hn => hc ⟨n, hn.symm⟩) hz
  simpa only [iteratedDeriv_eq_iterate, Function.iterate_one] using congrFun heq b

/-- **Rotated Tricomi functions solve Kummer's equation**: for every `c` with `e^c = -1`, the
function `V(z) = e^z U(b - a, b, e^c z)` solves `z V'' + (b - z) V' - a V = 0` on the slit plane.
Here `U(b - a, b, e^c z)` is Tricomi's function on the logarithmic plane at `log z + c`. For
`c = -πi` and `c = πi` this is the solution of DLMF 13.2.24 and 13.2.25, which is linearly
independent of `U(a, b, z)`; for other `c` it need not be. -/
theorem exp_mul_kummerULog_log_add_kummer_equation (a b : ℂ) {c : ℂ} (hc : exp c = -1) {z : ℂ}
    (hz : z ∈ slitPlane) :
    z * deriv^[2] (fun t => exp t * kummerULog (b - a) b (log t + c)) z +
        (b - z) * deriv (fun t => exp t * kummerULog (b - a) b (log t + c)) z -
      a * (exp z * kummerULog (b - a) b (log z + c)) = 0 := by
  have hD {t : ℂ} (ht : t ∈ slitPlane) := (hasDerivAt_exp t).fun_mul
    (hasDerivAt_kummerULog_log_add_of_exp_eq_neg_one (b - a) b hc ht)
  have hD₂ := (hD hz).fun_add ((hasDerivAt_exp z).fun_mul
    ((hasDerivAt_kummerULog_log_add_of_exp_eq_neg_one (b - a + 1) (b + 1) hc hz).const_mul (b - a)))
  have hev : deriv (fun t => exp t * kummerULog (b - a) b (log t + c)) =ᶠ[𝓝 z] fun t =>
      exp t * kummerULog (b - a) b (log t + c) +
        exp t * ((b - a) * kummerULog (b - a + 1) (b + 1) (log t + c)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with t ht
    exact (hD ht).deriv
  have hw : exp (log z + c) = -z := by
    rw [exp_add, exp_log (slitPlane_ne_zero hz), hc, mul_neg_one]
  -- three contiguous relations express `U(b - a, b)` through `U(b - a + 1, b + 1)` and
  -- `U(b - a + 2, b + 2)`
  have h₁ := kummerULog_contiguous_upper_sub_one_lower_add_one (b - a + 1) (b + 1) (log z + c)
  have h₂ := kummerULog_contiguous_upper_add_one_lower_sub_one (b - a + 1) (b + 1 + 1) (log z + c)
  have h₃ := kummerULog_contiguous_upper_add_one_lower_sub_one (b - a) (b + 1) (log z + c)
  rw [hw, add_sub_cancel_right] at h₁
  rw [add_sub_cancel_right] at h₂ h₃
  rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq, hev.eq_of_nhds, hD₂.deriv]
  linear_combination exp z * (b - a) * (h₁ - z * h₂ - h₃)

/-- Tricomi's logarithmic-plane function `u(w) = U(a, b, exp w)` satisfies Kummer's equation
transported to `z = exp w`, `u'' - (1 - b + exp w) u' - a exp w u = 0`, at every `w` and for
all parameters, including integer `b`. -/
theorem kummerULog_kummer_equation (a b w : ℂ) :
    deriv^[2] (kummerULog a b) w - (1 - b + exp w) * deriv (kummerULog a b) w -
      a * exp w * kummerULog a b w = 0 := by
  set u := kummerULog a b
  set V := kummerU a b
  set S : Set ℂ := {y | |y.im| < π}
  have hS : IsOpen S := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hu : AnalyticOnNhd ℂ u univ := fun y _ =>
    ((differentiable_const a).kummerULog (differentiable_const b) differentiable_id).analyticAt y
  have hV : AnalyticOnNhd ℂ V slitPlane := analyticOnNhd_kummerU a b
  -- On the strip `S` of the principal logarithm, `u = V ∘ exp`, and the equation is `exp w`
  -- times Kummer's equation for `V` at `exp w`.
  have hstrip (y : ℂ) (hy : y ∈ S) : u =ᶠ[𝓝 y] V ∘ exp := by
    filter_upwards [hS.mem_nhds hy] with t ht
    simp only [S, Set.mem_ofPred_eq] at ht
    have ht' := abs_lt.1 ht
    exact (kummerU_exp a b ht'.1 ht'.2.le).symm
  have hderiv : ∀ y ∈ S, deriv u y = deriv V (exp y) * exp y := fun y hy => by
    rw [(hstrip y hy).deriv_eq]
    exact (((hV _ (exp_mem_slitPlane_of_abs_im_lt hy)).differentiableAt.hasDerivAt).comp y
      (hasDerivAt_exp y)).deriv
  have hzero : ∀ y ∈ S, deriv^[2] u y - (1 - b + exp y) * deriv u y -
      a * exp y * u y = 0 := fun y hy => by
    have hmem := exp_mem_slitPlane_of_abs_im_lt hy
    have h2 : HasDerivAt (fun t => deriv V (exp t) * exp t)
        (deriv (deriv V) (exp y) * exp y * exp y + deriv V (exp y) * exp y) y :=
      (((hV.deriv _ hmem).differentiableAt.hasDerivAt).comp y (hasDerivAt_exp y)).mul
        (hasDerivAt_exp y)
    have hd : deriv u =ᶠ[𝓝 y] fun t => deriv V (exp t) * exp t :=
      eventually_of_mem (hS.mem_nhds hy) hderiv
    have hode := kummerU_kummer_equation a b hmem
    simp only [Function.iterate_succ, Function.iterate_zero, id_eq,
      Function.comp_apply] at hode ⊢
    rw [hd.deriv_eq, h2.deriv, hderiv y hy, (hstrip y hy).eq_of_nhds, Function.comp_apply]
    linear_combination exp y * hode
  -- The left side is entire in `w` and vanishes near `0`, hence everywhere.
  have hG : AnalyticOnNhd ℂ (fun y => deriv^[2] u y - (1 - b + exp y) * deriv u y -
      a * exp y * u y) univ := fun y _ => by
    have h2 : AnalyticAt ℂ (deriv^[2] u) y := by
      simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
        hu.deriv.deriv y (mem_univ y)
    exact (h2.sub ((analyticAt_const.add analyticAt_cexp).mul (hu.deriv y (mem_univ y)))).sub
      ((analyticAt_const.mul analyticAt_cexp).mul (hu y (mem_univ y)))
  have h0 : (fun y => deriv^[2] u y - (1 - b + exp y) * deriv u y - a * exp y * u y)
      =ᶠ[𝓝 0] 0 :=
    eventually_of_mem (hS.mem_nhds (by simp [S, Real.pi_pos])) hzero
  exact hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h0
    (mem_univ w)

end Complex

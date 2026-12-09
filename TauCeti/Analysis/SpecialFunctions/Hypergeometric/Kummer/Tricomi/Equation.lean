/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.SolutionSpace
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Kummer's equation for Tricomi's function

Tricomi's function satisfies `z u'' + (b - z) u' - a u = 0` on the slit plane for
every pair of parameters. Off integer `b`, this follows from its expression in the two
regularized Frobenius solutions. At integer `b`, it follows by continuity in the parameter:
joint holomorphy of `U` also gives joint holomorphy of its argument derivatives.

Reference: NIST Digital Library of Mathematical Functions, 13.2.1 and 13.2.42,
<https://dlmf.nist.gov/13.2>.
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

end Complex

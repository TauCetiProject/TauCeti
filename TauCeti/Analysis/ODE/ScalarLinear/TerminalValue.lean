/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import TauCeti.Analysis.ODE.Regularity

/-!
# The scalar-coefficient linear equation with a prescribed value

Let `p : ℝ → ℝ` and `g : ℝ → V` be continuous on an interval `J` containing `c`. The function

`u x = exp (∫ s in x..c, p s) • β - ∫ r in x..c, exp (∫ s in x..r, p s) • g r`

solves `u' + p • u = g` in the interior of `J`, with `u c = β`. The integrals run from `x` to the
point `c` at which the value is prescribed, which is the convenient form when `c` is the right
endpoint. On an open interval `u` has one more derivative than `p` and `g`.

## Main results

* `TauCeti.hasDerivAt_exp_integral_smul_sub_integral`: the variation of constants formula solves
  the equation.
* `TauCeti.contDiffOn_exp_integral_smul_sub_integral`: for `p`, `g` of class `C^n` on an open
  interval, the solution is of class `C^(n + 1)` there; `n` may be infinite.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {J : Set ℝ}
  {p : ℝ → ℝ} {g : ℝ → V} {c : ℝ}

/-- **Variation of constants with a variable scalar coefficient.** Let `p` and `g` be continuous on
an order-connected set `J` with `c ∈ J`. At every interior point `x` of `J`, the function
`u x = exp (∫ s in x..c, p s) • β - ∫ r in x..c, exp (∫ s in x..r, p s) • g r` has the derivative
`g x - p x • u x`. -/
theorem hasDerivAt_exp_integral_smul_sub_integral (hJc : J.OrdConnected)
    (hp : ContinuousOn p J) (hg : ContinuousOn g J) (hc : c ∈ J) (β : V) {x : ℝ} (hx : J ∈ 𝓝 x) :
    HasDerivAt (fun x ↦ Real.exp (∫ s in x..c, p s) • β -
        ∫ r in x..c, Real.exp (∫ s in x..r, p s) • g r)
      (g x - p x • (Real.exp (∫ s in x..c, p s) • β -
        ∫ r in x..c, Real.exp (∫ s in x..r, p s) • g r)) x := by
  have hint {y z : ℝ} (hy : y ∈ J) (hz : z ∈ J) : IntervalIntegrable p volume y z :=
    (hp.mono (hJc.uIcc_subset hy hz)).intervalIntegrable
  -- The primitive `P y = ∫ s in y..c, p s` of `-p`, and `exp (-P) • g`, whose integral no longer
  -- depends on `x` through the integrand.
  set P : ℝ → ℝ := fun y ↦ ∫ s in y..c, p s
  have hP {y : ℝ} (hy : J ∈ 𝓝 y) : HasDerivAt P (-p y) y :=
    intervalIntegral.integral_hasDerivAt_left (hint (mem_of_mem_nhds hy) hc)
      ((hp.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior y
        (mem_interior_iff_mem_nhds.2 hy)) (hp.continuousAt hy)
  have hPx : ContinuousOn (fun r ↦ Real.exp (-P r) • g r) (uIcc x c) :=
    (intervalIntegral.continuousOn_primitive_interval_left
      (hp.mono (hJc.uIcc_subset (mem_of_mem_nhds hx) hc)).integrableOn_uIcc).neg.rexp.smul
      (hg.mono (hJc.uIcc_subset (mem_of_mem_nhds hx) hc))
  have hPi : ContinuousOn (fun r ↦ Real.exp (-P r) • g r) (interior J) := fun y hy ↦
    ((hP (mem_interior_iff_mem_nhds.1 hy)).continuousAt.neg.rexp.smul
      (hg.continuousAt (mem_interior_iff_mem_nhds.1 hy))).continuousWithinAt
  have heq {y : ℝ} (hy : y ∈ J) : ∫ r in y..c, Real.exp (∫ s in y..r, p s) • g r =
      Real.exp (P y) • ∫ r in y..c, Real.exp (-P r) • g r := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr := hJc.uIcc_subset hy hc hr
    simp only [smul_smul, ← Real.exp_add, P, ← intervalIntegral.integral_add_adjacent_intervals
      (hint hy hr) (hint hr hc), add_neg_cancel_right]
  have hI : HasDerivAt (fun y ↦ ∫ r in y..c, Real.exp (-P r) • g r) (-(Real.exp (-P x) • g x)) x :=
    intervalIntegral.integral_hasDerivAt_left hPx.intervalIntegrable
      (hPi.stronglyMeasurableAtFilter isOpen_interior x (mem_interior_iff_mem_nhds.2 hx))
      (hPi.continuousAt (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hx)))
  rw [heq (mem_of_mem_nhds hx)]
  refine (((hP hx).exp.smul_const β).fun_sub ((hP hx).exp.fun_smul hI)).congr_of_eventuallyEq
    (Filter.mem_of_superset hx fun y hy ↦ ?_) |>.congr_deriv ?_
  · exact congrArg (Real.exp (P y) • β - ·) (heq hy)
  · rw [smul_neg, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    module

/-- The solution `u x = exp (∫ s in x..c, p s) • β - ∫ r in x..c, exp (∫ s in x..r, p s) • g r` of
`u' + p • u = g` is of class `C^(n + 1)` on an open order-connected set containing `c` on which `p`
and `g` are of class `C^n`. The order `n` may be infinite. -/
theorem contDiffOn_exp_integral_smul_sub_integral {n : ℕ∞} (hJo : IsOpen J) (hJc : J.OrdConnected)
    (hp : ContDiffOn ℝ n p J) (hg : ContDiffOn ℝ n g J) (hc : c ∈ J) (β : V) :
    ContDiffOn ℝ (n + 1) (fun x ↦ Real.exp (∫ s in x..c, p s) • β -
      ∫ r in x..c, Real.exp (∫ s in x..r, p s) • g r) J := by
  set u : ℝ → V := fun x ↦ Real.exp (∫ s in x..c, p s) • β -
    ∫ r in x..c, Real.exp (∫ s in x..r, p s) • g r
  have hu (x : ℝ) (hx : x ∈ J) : HasDerivAt u (g x - p x • u x) x :=
    hasDerivAt_exp_integral_smul_sub_integral hJc hp.continuousOn hg.continuousOn hc β
      (hJo.mem_nhds hx)
  -- `t ↦ (t, u t)` solves an autonomous equation with a `C^n` right-hand side on `J × V`.
  have h := contDiffOn_succ_of_hasDerivWithinAt_comp (n := n) (f := fun t ↦ (t, u t)) (s := J)
    (u := J ×ˢ univ) (v := fun q : ℝ × V ↦ ((1 : ℝ), g q.1 - p q.1 • q.2))
    (contDiffOn_const.prodMk ((hg.comp contDiffOn_fst mapsTo_fst_prod).sub
      ((hp.comp contDiffOn_fst mapsTo_fst_prod).smul contDiffOn_snd)))
    (fun _ ht ↦ ⟨ht, mem_univ _⟩)
    fun t ht ↦ (HasDerivAt.prodMk (hasDerivAt_id t) (hu t ht)).hasDerivWithinAt
  exact contDiff_snd.comp_contDiffOn h

end TauCeti

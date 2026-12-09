/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

/-!
# Tricomi's function under complex conjugation

Conjugating the parameters and the variable conjugates Tricomi's function:
`U(conj a, conj b, conj z) = conj U(a, b, z)`. On the logarithmic plane this holds for every
`w`, both for Tricomi's bracket and for `Complex.kummerULog`; at integer `b` it passes from
the noninteger parameters by continuity in `b`. The principal branch inherits it away from the
negative real axis, where the principal logarithm commutes with conjugation.

In particular `U(a, b, x)` is real for real `a`, `b` and `x ≥ 0`, which is what makes the
real-variable theory of Tricomi's function (its real zeros, its behaviour on the positive axis)
a statement about a real function.

## Main results

* `Complex.kummerULog_conj`: `U(conj a, conj b, exp (conj w)) = conj U(a, b, exp w)` for all
  `a`, `b`, `w`.
* `Complex.kummerU_conj`: `U(conj a, conj b, conj z) = conj U(a, b, z)` when `arg z ≠ π`.
* `Complex.kummerU_ofReal_im`: `U(a, b, x)` is real for real `a`, `b` and `x ≥ 0`.

## References

* NIST Digital Library of Mathematical Functions, 13.2.42, <https://dlmf.nist.gov/13.2.E42>.
-/

public section

noncomputable section

open scoped ComplexConjugate Real

namespace Complex

/-- Tricomi's bracket commutes with conjugation of the parameters and the logarithmic
variable. -/
theorem kummerUBracket_conj (a b w : ℂ) :
    kummerUBracket (conj a) (conj b) (conj w) = conj (kummerUBracket a b w) := by
  have hM (c d z : ℂ) :
      regularizedHGFun {conj c} {conj d} (conj z) = conj (regularizedHGFun {c} {d} z) := by
    simpa using regularizedHGFun_map_conj {c} {d} z
  simp only [kummerUBracket_def, map_sub, map_div₀, map_mul, map_add, map_one, map_ofNat,
    ← Gamma_conj, ← exp_conj, ← hM]

/-- Tricomi's logarithmic-plane function commutes with conjugation of the parameters and the
logarithmic variable, `U(conj a, conj b, exp (conj w)) = conj U(a, b, exp w)`, at every
parameter, including integer `b`. -/
theorem kummerULog_conj (a b w : ℂ) :
    kummerULog (conj a) (conj b) (conj w) = conj (kummerULog a b w) := by
  have hdense : Dense (Set.range ((↑) : ℤ → ℂ))ᶜ :=
    Set.Countable.dense_compl (𝕜 := ℂ) (Set.countable_range _)
  have hl : Continuous fun c => kummerULog (conj a) (conj c) (conj w) :=
    continuous_const.kummerULog continuous_conj continuous_const
  have hr : Continuous fun c => conj (kummerULog a c w) :=
    continuous_conj.comp (continuous_const.kummerULog continuous_id continuous_const)
  refine congrFun (hl.ext_on hdense hr fun c hc => ?_) b
  have hc' : ∀ n : ℤ, c ≠ n := fun n hn => hc ⟨n, hn.symm⟩
  have hcc : ∀ n : ℤ, conj c ≠ n := fun n hn =>
    hc' n (by rw [← conj_conj c, hn, map_intCast])
  simp [kummerULog_eq_div_sin _ hcc, kummerULog_eq_div_sin _ hc', kummerUBracket_conj,
    ← sin_conj]

/-- Tricomi's principal branch commutes with conjugation of the parameters and the variable,
`U(conj a, conj b, conj z) = conj U(a, b, z)`, away from the negative real axis. -/
theorem kummerU_conj (a b : ℂ) {z : ℂ} (hz : z.arg ≠ π) :
    kummerU (conj a) (conj b) (conj z) = conj (kummerU a b z) := by
  rw [kummerU_def, kummerU_def, log_conj z hz, kummerULog_conj]

/-- Tricomi's logarithmic-plane function is real at real parameters and real logarithmic
variable. -/
@[simp]
theorem kummerULog_ofReal_im (a b w : ℝ) : (kummerULog a b w).im = 0 := by
  rw [← conj_eq_iff_im, ← kummerULog_conj, conj_ofReal, conj_ofReal, conj_ofReal]

/-- Tricomi's function `U(a, b, x)` is real for real parameters and real `x ≥ 0`; at `x = 0`
this is the junk value. -/
theorem kummerU_ofReal_im (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) : (kummerU a b x).im = 0 := by
  rw [kummerU_def, ← ofReal_log hx, kummerULog_ofReal_im]

end Complex

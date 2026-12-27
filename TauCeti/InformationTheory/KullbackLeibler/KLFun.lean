/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Bounds and scaled values of `klFun`

Mathlib's `InformationTheory.klFun x = x * log x + 1 - x` is nonnegative on `[0, ∞)` and vanishes
there only at `1` (`InformationTheory.klFun_nonneg`, `InformationTheory.klFun_eq_zero_iff`). This
file bounds `klFun x` by `(x - 1)²` for `0 ≤ x` and expands the scaled value
`q klFun (p / q)` in logarithms.

## Main results

* `TauCeti.klFun_le_sq_sub_one`: `klFun x ≤ (x - 1) ^ 2` for `0 ≤ x`.
* `TauCeti.tendsto_klFun_quadratic_div_sq`: the quadratic coefficient of `klFun` along a
  quadratic perturbation of one.
* `TauCeti.mul_klFun_div`: for nonzero `q`, `q klFun (p / q) = p log p - p log q - p + q`.

With `p` the mass of a cell `a ∩ b` and `q = P Q` the product of the masses `P`, `Q` of `a` and
`b`, splitting `log q = log P + log Q` turns the right side into the contribution of that cell to
`H(X) + H(Y) - H((X, Y))`, so the scaled value is the per-cell gap in the subadditivity of entropy,
and Mathlib's lemmas give its sign and its equality case.

The quadratic bound is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), file `CKSD/Nonparametric/Basic.lean`.
-/

public section

open Real InformationTheory Filter
open scoped Topology

namespace TauCeti

/-- The entropy integrand is dominated by the `χ²` integrand on `[0, ∞)`: `klFun x ≤ (x - 1)²`
for `x ≥ 0`, from `log x ≤ x - 1`. -/
theorem klFun_le_sq_sub_one {x : ℝ} (hx : 0 ≤ x) : klFun x ≤ (x - 1) ^ 2 := by
  rw [klFun_apply]
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  have := Real.log_le_sub_one_of_pos hpos
  nlinarith [mul_le_mul_of_nonneg_left this hpos.le]

/-- The quadratic coefficient of `klFun (1 + 2 t a + t² b)` at zero is `2 a²`.
It is independent of `b` because the derivative of `klFun` vanishes at one. -/
theorem tendsto_klFun_quadratic_div_sq (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ klFun (1 + 2 * t * a + t ^ 2 * b) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (2 * a ^ 2)) := by
  let g (t : ℝ) := 1 + 2 * t * a + t ^ 2 * b
  let d (t : ℝ) := 2 * a + 2 * t * b
  have hg (t : ℝ) : HasDerivAt g (d t) t := by
    simpa [g, d] using ((((hasDerivAt_id' t).const_mul 2).mul_const a).const_add 1).fun_add
      ((hasDerivAt_pow 2 t).mul_const b)
  have hd : HasDerivAt d (2 * b) 0 := by
    simpa [d] using (((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const b).const_add (2 * a)
  have hD : HasDerivAt (fun t ↦ Real.log (g t) * d t) (2 * (2 * a ^ 2)) 0 := by
    refine (((hg 0).log (by simp [g])).fun_mul hd).congr_deriv ?_
    simp [g, d]; ring
  refine hD.tendsto_div_sq_nhdsNE (f := fun t ↦ klFun (g t)) ?_ (by simp [g, klFun_one])
    (by simp [g])
  filter_upwards [(hg 0).continuousAt.eventually_ne (y := 0) (by simp [g])] with t ht
  exact (hasDerivAt_klFun ht).comp t (hg t)

/-- A scaled `klFun` value at a ratio, expanded in logarithms: for nonzero `q`,
`q klFun (p / q) = p log p - p log q - p + q`. -/
theorem mul_klFun_div {p q : ℝ} (hq : q ≠ 0) :
    q * klFun (p / q) = p * log p - p * log q - p + q := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [klFun_zero]
  rw [klFun_apply, log_div hp hq]
  field_simp
  ring

end TauCeti

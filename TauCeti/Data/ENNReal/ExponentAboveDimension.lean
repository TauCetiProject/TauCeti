/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Holder
public import Mathlib.Basic.ENNReal.Operations
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.Real.ConjExponents
import Mathlib.Tactic.Linarith

/-!
# Exponents above the dimension in `ℝ≥0∞`

Estimates for elliptic equations with a datum in `L^q` in dimension `d` often assume `q > d`. This
file records three consequences of this inequality in `ℝ≥0∞`. Potentials with kernel `‖x‖ ^ (-s)`
and a density in `Lᵖ` assume instead `p > d / (d - s)`, which for `s = d - 1` is the condition
`p > d`; the file also gives the resulting bound on the exponent conjugate to `p`.

## Main declarations

* `ENNReal.two_mul_lt_mul_add_two_of_lt`: if `n < r`, then `2 n < r (n + 2)`. In dimension `n` this
  is the condition under which `L^r` acts on `W^{1,2}_0` of a set of finite measure.
* `ENNReal.eq_zero_of_natCast_add_one_lt_of_lt_two`: if `n + 1 < q < 2`, then `n = 0`. So an
  exponent above the dimension is less than `2` only on the line.
* `ENNReal.exists_two_lt_and_natCast_lt_and_div_two_le`: if `1 ≤ d < q`, there is a finite
  exponent `r > max 2 d` with `r / 2 ≤ q`. Stampacchia's supremum bound for a datum in `L^{r/2}`
  applies at such an exponent.
* `ENNReal.HolderConjugate.mul_toReal_lt_of_ofReal_div_sub_lt`: if `0 < d`, `s < d` and
  `p > d / (d - s)`, then the exponent `q` conjugate to `p` satisfies `s q < d`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- If `n < r`, then `2 n < r (n + 2)`. For `n` the dimension, this is the hypothesis of
`TauCeti.W1p0.exists_strongDual_apply_eq_setIntegral_of_memLp`. -/
theorem two_mul_lt_mul_add_two_of_lt {n r : ℝ≥0∞} (hnr : n < r) : 2 * n < r * (n + 2) := by
  rw [mul_comm 2]
  exact (ENNReal.mul_lt_mul_left two_ne_zero ENNReal.ofNat_ne_top hnr).trans_le
    (mul_le_mul_right le_add_self r)

/-- If an exponent `q < 2` exceeds the dimension `n + 1`, then the dimension is one. -/
theorem eq_zero_of_natCast_add_one_lt_of_lt_two {n : ℕ} {q : ℝ≥0∞} (hnq : (n : ℝ≥0∞) + 1 < q)
    (hq : q < 2) : n = 0 := by
  have h : ((n + 1 : ℕ) : ℝ≥0∞) < (2 : ℕ) := by exact_mod_cast hnq.trans hq
  have := Nat.cast_lt.1 h
  omega

/-- For `d ≥ 1` and `q > d` there is an exponent `r > max 2 d` with `r / 2 ≤ q`: `r = 2q` if
`q < ∞`, and `r = d + 2` if `q = ∞`. Stampacchia's bound for a datum in `L^q` applies at this
exponent. -/
theorem exists_two_lt_and_natCast_lt_and_div_two_le {d : ℕ} (hd : 1 ≤ d) {q : ℝ≥0∞}
    (hdq : (d : ℝ≥0∞) < q) :
    ∃ r : ℝ≥0, 2 < (r : ℝ) ∧ (d : ℝ) < r ∧ ((r / 2 : ℝ≥0) : ℝ≥0∞) ≤ q := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rcases eq_or_ne q ⊤ with rfl | hq
  · exact ⟨d + 2, by push_cast; linarith, by push_cast; linarith, le_top⟩
  have hdq' : (d : ℝ) < q.toReal := by simpa using ENNReal.toReal_strict_mono hq hdq
  refine ⟨2 * q.toNNReal, ?_, ?_, ?_⟩
  · push_cast
    linarith
  · push_cast
    linarith
  · rw [mul_div_cancel_left₀ _ two_ne_zero, ENNReal.coe_toNNReal hq]

/-- If `s < d`, `0 < d` and `p > d / (d - s)`, then the exponent `q` conjugate to `p` satisfies
`s q < d`. This is the range in which the kernel `‖x‖ ^ (-s)` is locally `L^q` in dimension `d`. -/
theorem HolderConjugate.mul_toReal_lt_of_ofReal_div_sub_lt {p q : ℝ≥0∞} [p.HolderConjugate q]
    {s d : ℝ} (hd : 0 < d) (hsd : s < d) (hp : ENNReal.ofReal (d / (d - s)) < p) :
    s * q.toReal < d := by
  have ha : 0 < d - s := sub_pos.2 hsd
  rcases le_or_gt s 0 with hs | hs
  · exact (mul_nonpos_of_nonpos_of_nonneg hs ENNReal.toReal_nonneg).trans_lt hd
  by_cases hpt : p = ∞
  · simpa [(HolderConjugate.eq_top_iff_eq_one p q).1 hpt] using hsd
  have hpR : d / (d - s) < p.toReal := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hpt).1 hp
  have hp1 : 1 < p :=
    (ENNReal.one_le_ofReal.2 ((one_le_div ha).2 (by linarith))).trans_lt hp
  have hreal : p.toReal.HolderConjugate q.toReal :=
    HolderConjugate.toReal_of_ne_top hpt ((HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  rw [hreal.conjugate_eq, ← mul_div_assoc, div_lt_iff₀ hreal.sub_one_pos]
  linarith [(div_lt_iff₀ ha).1 hpR]

end ENNReal

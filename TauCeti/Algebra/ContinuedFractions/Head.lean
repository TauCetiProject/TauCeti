/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Abel

/-!
# The head term of a generalized continued fraction

Mathlib's `GenContFract` has a head term `h` and a sequence `s` of pairs of partial numerators and
denominators. Over a division ring, replacing the head term `0` by `h` leaves the denominators
`Bₙ` unchanged and replaces the numerators `Aₙ` by `Aₙ + Bₙ h`. Over a field, this adds `h` to the
convergent of index `n` whenever `Bₙ ≠ 0`. If `Bₙ = 0`, both convergents have value `0`.

B. Braams' [lean-DLMF](https://github.com/bjbraams/lean-DLMF) proves the corresponding identities
for nonterminating fractions `ofFun h a b` in
`DLMFMathlib/Analysis/ContinuedFraction/ConvergenceCriteria.lean`. Here the sequence `s`
is arbitrary and may terminate.

## Main results

* `GenContFract.dens_mk_eq_dens_mk_zero`: the denominators do not depend on the head term.
* `GenContFract.nums_mk_eq_add_dens_mul`: the numerators.
* `GenContFract.convs_mk_eq_head_add`: the convergents.
-/

public section

namespace GenContFract

section DivisionRing

variable {K : Type*} [DivisionRing K]

/-- The continuants of `⟨h, s⟩` in terms of those of `⟨0, s⟩`. -/
theorem contsAux_mk (h : K) (s : Stream'.Seq (Pair K)) (n : ℕ) :
    (mk h s).contsAux n = ⟨((mk 0 s).contsAux n).a + ((mk 0 s).contsAux n).b * h,
      ((mk 0 s).contsAux n).b⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [zeroth_contAux_eq_one_zero]
  | one => simp [first_contAux_eq_h_one]
  | more n ih₀ ih₁ =>
    cases hs : s.get? n with
    | none =>
      have hstable (k : K) : (mk k s).contsAux (n + 2) = (mk k s).contsAux (n + 1) :=
        contsAux_stable_step_of_terminated (g := mk k s) (terminatedAt_iff_s_none.2 hs)
      rw [hstable h, hstable 0, ih₁]
    | some p =>
      rw [contsAux_recurrence (g := mk h s) hs ih₀ ih₁,
        contsAux_recurrence (g := mk 0 s) hs rfl rfl]
      simp only [Pair.mk.injEq, and_true, mul_add, add_mul, mul_assoc]
      abel

/-- The denominators of a generalized continued fraction do not depend on its head term. -/
theorem dens_mk_eq_dens_mk_zero (h : K) (s : Stream'.Seq (Pair K)) (n : ℕ) :
    (mk h s).dens n = (mk 0 s).dens n := by
  simp only [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, contsAux_mk h]

/-- The numerators of a generalized continued fraction with head term `h` are `Aₙ + Bₙ h`, where
`Aₙ` and `Bₙ` are the numerators and denominators for the head term `0`. -/
theorem nums_mk_eq_add_dens_mul (h : K) (s : Stream'.Seq (Pair K)) (n : ℕ) :
    (mk h s).nums n = (mk 0 s).nums n + (mk 0 s).dens n * h := by
  simp only [num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux, contsAux_mk h]

end DivisionRing

/-- The convergent of index `n` of a generalized continued fraction with head term `h` is `h` plus
the convergent for the head term `0`, if the denominator of index `n` is nonzero. -/
theorem convs_mk_eq_head_add {K : Type*} [Field K] (h : K) (s : Stream'.Seq (Pair K)) {n : ℕ}
    (hn : (mk 0 s).dens n ≠ 0) : (mk h s).convs n = h + (mk 0 s).convs n := by
  rw [conv_eq_num_div_den, conv_eq_num_div_den, dens_mk_eq_dens_mk_zero h, nums_mk_eq_add_dens_mul,
    add_div, mul_div_cancel_left₀ _ hn, add_comm]

end GenContFract

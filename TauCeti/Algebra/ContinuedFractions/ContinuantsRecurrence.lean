/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
public import TauCeti.Algebra.ContinuedFractions.ReductionOfOrder
import Mathlib.Algebra.ContinuedFractions.TerminatedStable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Continuant recurrences through termination

Padding the stream with pairs `(0, 1)` preserves the last continuants. This gives a uniform
recurrence and a scaling law for comparing two generalized continued fractions.
-/

public section

namespace GenContFract

variable {K : Type*}

/-- The pairs of a continued fraction, continued by `(0, 1)` if it terminates. -/
def paddedPair [Zero K] [One K] (g : GenContFract K) (n : ℕ) : Pair K := (g.s.get? n).getD ⟨0, 1⟩

/-- The padded pair at index `n` is the stream entry if present and `(0, 1)` otherwise. -/
theorem paddedPair_def [Zero K] [One K] (g : GenContFract K) (n : ℕ) :
    g.paddedPair n = (g.s.get? n).getD ⟨0, 1⟩ := (rfl)

/-- Padding leaves a present pair unchanged. -/
theorem paddedPair_of_get?_eq_some [Zero K] [One K] {g : GenContFract K} {n : ℕ} {p : Pair K}
    (h : g.s.get? n = some p) : g.paddedPair n = p := by
  simp [paddedPair_def, h]

/-- At a terminated index the padded pair is `(0, 1)`. -/
@[simp]
theorem paddedPair_of_terminatedAt [Zero K] [One K] {g : GenContFract K} {n : ℕ}
    (h : g.TerminatedAt n) : g.paddedPair n = ⟨0, 1⟩ := by
  simp [paddedPair_def, terminatedAt_iff_s_none.1 h]

/-- The recurrence of the continuants, with the pairs continued by `(0, 1)`, holds at every
index. -/
theorem contsAux_add_two [DivisionRing K] (g : GenContFract K) (n : ℕ) :
    g.contsAux (n + 2) =
      ⟨(g.paddedPair n).b * (g.contsAux (n + 1)).a + (g.paddedPair n).a * (g.contsAux n).a,
        (g.paddedPair n).b * (g.contsAux (n + 1)).b + (g.paddedPair n).a * (g.contsAux n).b⟩ := by
  rcases h : g.s.get? n with _ | p
  · rw [contsAux_stable_step_of_terminated (terminatedAt_iff_s_none.2 h)]
    simp [paddedPair_of_terminatedAt (terminatedAt_iff_s_none.2 h)]
  · rw [contsAux_recurrence h rfl rfl]
    rw [paddedPair_of_get?_eq_some h]

/-- Scaling the continuants by `s n`, with an extra factor `c` for numerators.
For an equivalence transformation with level factors `r k`, take `c = r 0` and
`s n = ∏ k ∈ Finset.range n, r (k + 1)`. The cross-multiplied conditions also allow
scales that vanish at some indices. -/
theorem nums_and_dens_eq_mul_of_scale [Field K] {f g : GenContFract K} (c : K) (s : ℕ → K)
    (hs : s 0 = 1) (hh : f.h = c * g.h)
    (h₁ : (f.paddedPair 0).a = c * s 1 * (g.paddedPair 0).a ∧
      (f.paddedPair 0).b = s 1 * (g.paddedPair 0).b)
    (hstep : ∀ k, (f.paddedPair (k + 1)).a * s k = s (k + 2) * (g.paddedPair (k + 1)).a ∧
      (f.paddedPair (k + 1)).b * s (k + 1) = s (k + 2) * (g.paddedPair (k + 1)).b)
    (n : ℕ) :
    f.nums n = c * s n * g.nums n ∧ f.dens n = s n * g.dens n := by
  simp only [num_eq_conts_a, den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
  induction n using Nat.twoStepInduction with
  | zero => simp [first_contAux_eq_h_one, hs, hh]
  | one =>
    rw [contsAux_add_two, contsAux_add_two, h₁.1, h₁.2]
    simp [first_contAux_eq_h_one, zeroth_contAux_eq_one_zero, hh]
    ring
  | more k ih₀ ih₁ =>
    rw [contsAux_add_two, contsAux_add_two g (k + 1)]
    simp only [ih₀.1, ih₀.2, ih₁.1, ih₁.2]
    obtain ⟨ha, hb⟩ := hstep k
    constructor
    · linear_combination c * (g.contsAux (k + 1)).a * ha + c * (g.contsAux (k + 2)).a * hb
    · linear_combination (g.contsAux (k + 1)).b * ha + (g.contsAux (k + 2)).b * hb

/-- A nonzero common scale preserves denominator nonvanishing and cancels in the
convergent, leaving only the extra numerator factor `c`. -/
theorem convs_eq_mul_and_dens_ne_zero_iff_of_scale [Field K] {f g : GenContFract K} {n : ℕ}
    {c s : K} (h : f.nums n = c * s * g.nums n ∧ f.dens n = s * g.dens n) (hs : s ≠ 0) :
    f.convs n = c * g.convs n ∧ (f.dens n ≠ 0 ↔ g.dens n ≠ 0) := by
  constructor
  · rw [conv_eq_num_div_den, conv_eq_num_div_den, h.1, h.2, mul_assoc, mul_div_assoc,
      mul_div_mul_left _ _ hs]
  · simp [h.2, hs]

end GenContFract

namespace TauCeti

/-- The infinite stream of `contFrac` always supplies its one-indexed coefficients. -/
@[simp]
theorem contFrac_paddedPair {K : Type*} [Zero K] [One K] (a b : ℕ → K) (n : ℕ) :
    (contFrac a b).paddedPair n = ⟨a (n + 1), b (n + 1)⟩ :=
  GenContFract.paddedPair_of_get?_eq_some (contFrac_s_get? a b n)

end TauCeti

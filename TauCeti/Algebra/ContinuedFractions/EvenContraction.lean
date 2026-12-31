/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The even contraction of a continued fraction

Let `g = b₀ + a₁ / (b₁ + a₂ / (b₂ + ⋯))` be a generalized continued fraction over a field, with
continuants `Aₙ`, `Bₙ`. Its *even contraction* is the continued fraction with head `b₀`, first pair
`(a₁ b₂, b₁ b₂ + a₂)` and further pairs

`(-a_{2k} a_{2k+1} b_{2k+2} / b_{2k}, b_{2k+1} b_{2k+2} + a_{2k+2} + a_{2k+1} b_{2k+2} / b_{2k})`,
`k ≥ 1`.

If the partial denominators `b₂, b₄, …` do not vanish, the `n`-th continuants of the even
contraction are `A_{2n}` and `B_{2n}`, and so its convergents are the even-indexed convergents
of `g`.

Mathlib's `GenContFract` includes terminating fractions. The continuants of a fraction that
terminates are constant from some index on, and they do not change if the sequence of pairs is
continued by `(0, 1)`. The definition here uses this extension, so that the statement holds for
every `GenContFract`, also for one with an odd number of pairs. The even contraction itself never
terminates.

## Main definitions

* `GenContFract.evenContraction`: the even contraction.

## Main results

* `GenContFract.conts_evenContraction`, `GenContFract.convs_evenContraction`: the continuants and
  convergents of the even contraction are the even-indexed ones of the fraction.

## References

* A. Cuyt, V. Brevik Petersen, B. Verdonk, H. Waadeland, W. B. Jones, *Handbook of Continued
  Fractions for Special Functions*, Springer, 2008, §1.5, equation (1.5.3).
-/

public section

namespace GenContFract

variable {K : Type*} [Field K]

/-- The even contraction of `g = b₀ + a₁ / (b₁ + a₂ / (b₂ + ⋯))`: the continued fraction with head
`b₀`, first pair `(a₁ b₂, b₁ b₂ + a₂)` and further pairs
`(-a_{2k} a_{2k+1} b_{2k+2} / b_{2k}, b_{2k+1} b_{2k+2} + a_{2k+2} + a_{2k+1} b_{2k+2} / b_{2k})`
for `k ≥ 1`. If `g` terminates, its pairs are first continued by `(0, 1)`. -/
def evenContraction (g : GenContFract K) : GenContFract K :=
  ⟨g.h, Stream'.Seq.ofStream fun
    | 0 => ⟨(g.paddedPair 0).a * (g.paddedPair 1).b,
        (g.paddedPair 0).b * (g.paddedPair 1).b + (g.paddedPair 1).a⟩
    | k + 1 =>
      ⟨-((g.paddedPair (2 * k + 1)).a * (g.paddedPair (2 * k + 2)).a *
          (g.paddedPair (2 * k + 3)).b / (g.paddedPair (2 * k + 1)).b),
        (g.paddedPair (2 * k + 2)).b * (g.paddedPair (2 * k + 3)).b + (g.paddedPair (2 * k + 3)).a +
          (g.paddedPair (2 * k + 2)).a * (g.paddedPair (2 * k + 3)).b /
            (g.paddedPair (2 * k + 1)).b⟩⟩

/-- The stream defining the even contraction, including the padding after termination. -/
theorem evenContraction_def (g : GenContFract K) :
    g.evenContraction =
      ⟨g.h, Stream'.Seq.ofStream fun
        | 0 => ⟨(g.paddedPair 0).a * (g.paddedPair 1).b,
            (g.paddedPair 0).b * (g.paddedPair 1).b + (g.paddedPair 1).a⟩
        | k + 1 =>
          ⟨-((g.paddedPair (2 * k + 1)).a * (g.paddedPair (2 * k + 2)).a *
              (g.paddedPair (2 * k + 3)).b / (g.paddedPair (2 * k + 1)).b),
            (g.paddedPair (2 * k + 2)).b * (g.paddedPair (2 * k + 3)).b +
              (g.paddedPair (2 * k + 3)).a +
              (g.paddedPair (2 * k + 2)).a * (g.paddedPair (2 * k + 3)).b /
                (g.paddedPair (2 * k + 1)).b⟩⟩ := (rfl)

variable {g : GenContFract K}

/-- The even contraction has the same head. -/
@[simp]
theorem evenContraction_h (g : GenContFract K) : g.evenContraction.h = g.h := (rfl)

/-- The first contracted pair, including padding after termination. -/
@[simp]
theorem evenContraction_s_get?_zero (g : GenContFract K) :
    g.evenContraction.s.get? 0 =
      some ⟨(g.paddedPair 0).a * (g.paddedPair 1).b,
        (g.paddedPair 0).b * (g.paddedPair 1).b + (g.paddedPair 1).a⟩ := (rfl)

/-- The next contracted pair, including padding after termination. -/
@[simp]
theorem evenContraction_s_get?_succ (g : GenContFract K) (k : ℕ) :
    g.evenContraction.s.get? (k + 1) =
      some ⟨-((g.paddedPair (2 * k + 1)).a * (g.paddedPair (2 * k + 2)).a *
          (g.paddedPair (2 * k + 3)).b / (g.paddedPair (2 * k + 1)).b),
        (g.paddedPair (2 * k + 2)).b * (g.paddedPair (2 * k + 3)).b + (g.paddedPair (2 * k + 3)).a +
          (g.paddedPair (2 * k + 2)).a * (g.paddedPair (2 * k + 3)).b /
            (g.paddedPair (2 * k + 1)).b⟩ := (rfl)

/-- The first pair of the even contraction. -/
theorem evenContraction_s_get?_zero_of_get? {p₀ p₁ : Pair K} (h₀ : g.s.get? 0 = some p₀)
    (h₁ : g.s.get? 1 = some p₁) :
    g.evenContraction.s.get? 0 = some ⟨p₀.a * p₁.b, p₀.b * p₁.b + p₁.a⟩ := by
  simp [paddedPair_of_get?_eq_some h₀, paddedPair_of_get?_eq_some h₁]

/-- The pair of index `k + 1` of the even contraction. -/
theorem evenContraction_s_get?_succ_of_get? {k : ℕ} {p₁ p₂ p₃ : Pair K}
    (h₁ : g.s.get? (2 * k + 1) = some p₁) (h₂ : g.s.get? (2 * k + 2) = some p₂)
    (h₃ : g.s.get? (2 * k + 3) = some p₃) :
    g.evenContraction.s.get? (k + 1) =
      some ⟨-(p₁.a * p₂.a * p₃.b / p₁.b), p₂.b * p₃.b + p₃.a + p₂.a * p₃.b / p₁.b⟩ := by
  simp [paddedPair_of_get?_eq_some h₁, paddedPair_of_get?_eq_some h₂,
    paddedPair_of_get?_eq_some h₃]

/-- The even contraction never terminates. -/
@[simp]
theorem not_terminatedAt_evenContraction (g : GenContFract K) (n : ℕ) :
    ¬g.evenContraction.TerminatedAt n := by
  rw [terminatedAt_iff_s_none]
  cases n <;> simp

/-- **The even contraction**, continuants: if the partial denominators `b₂, b₄, …, b_{2n-2}` do not
vanish, the `n`-th continuants of the even contraction are the continuants of index `2n` of the
fraction. -/
theorem conts_evenContraction {n : ℕ}
    (hb : ∀ k b, k + 1 < n → g.partDens.get? (2 * k + 1) = some b → b ≠ 0) :
    g.evenContraction.conts n = g.conts (2 * n) := by
  have hb' (k : ℕ) (hk : k + 1 < n) : (g.paddedPair (2 * k + 1)).b ≠ 0 := by
    rcases h : g.s.get? (2 * k + 1) with _ | p
    · simp [paddedPair_of_terminatedAt (terminatedAt_iff_s_none.2 h)]
    · simpa [paddedPair_of_get?_eq_some h] using hb k p.b hk (partDen_eq_s_b h)
  clear hb
  induction n using Nat.twoStepInduction with
  | zero => simp [zeroth_cont_eq_h_one]
  | one =>
    rw [nth_cont_eq_succ_nth_contAux, nth_cont_eq_succ_nth_contAux,
      contsAux_recurrence (evenContraction_s_get?_zero g) rfl rfl, contsAux_add_two,
      contsAux_add_two]
    simp only [zeroth_contAux_eq_one_zero, first_contAux_eq_h_one, evenContraction_h, zero_add,
      mul_one]
    congr 1 <;> ring
  | more k ih₀ ih₁ =>
    have h₀ := ih₀ fun j hj ↦ hb' j (by omega)
    have h₁ := ih₁ fun j hj ↦ hb' j (by omega)
    have hne := hb' k (by omega)
    rw [conts_recurrence (evenContraction_s_get?_succ g k) h₀ h₁]
    simp only [nth_cont_eq_succ_nth_contAux, show 2 * (k + 2) + 1 = 2 * k + 3 + 2 by ring,
      show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
    rw [contsAux_add_two g (2 * k + 3), contsAux_add_two g (2 * k + 2),
      contsAux_add_two g (2 * k + 1)]
    congr 1 <;> · field_simp; ring

/-- **The even contraction**, numerators: if the partial denominators `b₂, b₄, …, b_{2n-2}` do
not vanish, `A_{2n}` is the `n`-th numerator. -/
theorem nums_evenContraction {n : ℕ}
    (hb : ∀ k b, k + 1 < n → g.partDens.get? (2 * k + 1) = some b → b ≠ 0) :
    g.evenContraction.nums n = g.nums (2 * n) := by
  rw [num_eq_conts_a, num_eq_conts_a, conts_evenContraction hb]

/-- **The even contraction**, denominators: if the partial denominators `b₂, b₄, …, b_{2n-2}` do
not vanish, `B_{2n}` is the `n`-th denominator. -/
theorem dens_evenContraction {n : ℕ}
    (hb : ∀ k b, k + 1 < n → g.partDens.get? (2 * k + 1) = some b → b ≠ 0) :
    g.evenContraction.dens n = g.dens (2 * n) := by
  rw [den_eq_conts_b, den_eq_conts_b, conts_evenContraction hb]

/-- **The even contraction**, convergents: if the partial denominators `b₂, b₄, …, b_{2n-2}` do not
vanish, the `n`-th convergent of the even contraction is the convergent of index `2n` of the
fraction. -/
theorem convs_evenContraction {n : ℕ}
    (hb : ∀ k b, k + 1 < n → g.partDens.get? (2 * k + 1) = some b → b ≠ 0) :
    g.evenContraction.convs n = g.convs (2 * n) := by
  rw [conv_eq_num_div_den, conv_eq_num_div_den, nums_evenContraction hb, dens_evenContraction hb]

end GenContFract

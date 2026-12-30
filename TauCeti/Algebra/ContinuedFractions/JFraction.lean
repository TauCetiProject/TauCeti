/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import TauCeti.Algebra.Polynomial.Reverse

/-!
# The J-fraction of a three-term recurrence

Given sequences `α β : ℕ → K`, the *J-fraction* (Jacobi continued fraction) is

  `1 / (z - α₀ - β₁ / (z - α₁ - β₂ / (z - α₂ - ⋯)))`,

the generalized continued fraction with head `0`, first partial pair `(1, z - α₀)` and
`k`-th partial pair `(-β_k, z - α_k)` for `k ≥ 1`. Its continuant recurrence is the three-term
recurrence of `Polynomial.monicThreeTerm α β`, so over a field its continuants are the values at
`z` of the corecursive polynomials `p_n^{(0)}` (numerators) and of the recurrence polynomials
`p_n` (denominators), and its `n`-th continuant quotient `GenContFract.convs` is
`p_n^{(0)}(z) / p_n(z)`.

The continuant quotient `convs` is not in general the nested approximant
`F_n = 1 / (z - α₀ - β₁ / (⋯ - β_{n-1} / (z - α_{n-1})))` of DLMF 18.2.35, obtained by truncating
the fraction, which is `GenContFract.convs'`. The two agree when the intermediate denominators
do not vanish (Mathlib's `GenContFract.convs_eq_convs'` gives this for fractions with positive
partial pairs over a linearly ordered field). With a vanishing intermediate denominator they can
differ even when `p_n(z) ≠ 0`, because `x / 0 = 0` in the nested form: for `n = 2` and `z = α₁`,
`convs' 2 = 1 / (z - α₀)` while `convs 2 = 0 / (-β₁) = 0`.

## Main definitions

* `TauCeti.jFraction α β z`: the J-fraction of the recurrence coefficients `α`, `β` at `z`.

## Main results

* `TauCeti.conts_jFraction`: the `n`-th continuants of `jFraction α β z` are
  `(p_n^{(0)}(z), p_n(z))`.
* `TauCeti.convs_jFraction`: the `n`-th continuant quotient `convs` of `jFraction α β z` is
  `p_n^{(0)}(z) / p_n(z)`.
* `TauCeti.convs_jFraction_eq_inv_mul_eval_reverse_div`: in the variable `w = z⁻¹` it is
  `w A(w) / B(w)`, for the reversed polynomials `A` of `p_n^{(0)}` and `B` of `p_n`.

## References

* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. III,
  (4.2)–(4.3), pp. 85–86.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorem 1.34, p. 16.
* *NIST Digital Library of Mathematical Functions*, equations 18.2.34–18.2.35.
-/

public section

open Polynomial

namespace TauCeti

section Ring

variable {K : Type*} [Ring K]

/-- The J-fraction `1 / (z - α₀ - β₁ / (z - α₁ - β₂ / (z - α₂ - ⋯)))` of the recurrence
coefficients `α β : ℕ → K` at `z` (DLMF 18.2.34): the generalized continued fraction with head
`0`, first partial pair `(1, z - α₀)` and `k`-th partial pair `(-β_k, z - α_k)` for `k ≥ 1`. The
coefficient `β₀` is never used. -/
def jFraction (α β : ℕ → K) (z : K) : GenContFract K :=
  ⟨0, Stream'.Seq.ofStream fun k => if k = 0 then ⟨1, z - α 0⟩ else ⟨-β k, z - α k⟩⟩

variable (α β : ℕ → K) (z : K)

/-- Unfolding `jFraction` to its head and its stream of partial pairs. -/
theorem jFraction_def :
    jFraction α β z =
      ⟨0, Stream'.Seq.ofStream fun k => if k = 0 then ⟨1, z - α 0⟩ else ⟨-β k, z - α k⟩⟩ :=
  (rfl)

/-- The head term of the J-fraction is `0`. -/
@[simp]
theorem jFraction_h : (jFraction α β z).h = 0 := (rfl)

/-- The first partial pair of the J-fraction is `(1, z - α₀)`. -/
@[simp]
theorem jFraction_s_get?_zero : (jFraction α β z).s.get? 0 = some ⟨1, z - α 0⟩ := (rfl)

/-- The `(n + 1)`-st partial pair of the J-fraction is `(-β_{n+1}, z - α_{n+1})`. -/
@[simp]
theorem jFraction_s_get?_succ (n : ℕ) :
    (jFraction α β z).s.get? (n + 1) = some ⟨-β (n + 1), z - α (n + 1)⟩ := (rfl)

end Ring

section Field

variable {K : Type*} [Field K] (α β : ℕ → K) (z : K)

/-- The continuants of the J-fraction are the values at `z` of the corecursive and of the
recurrence polynomials: `conts n = (p_n^{(0)}(z), p_n(z))` (Chihara, Ch. III, (4.2)–(4.3);
Gautschi, Theorem 1.34). -/
theorem conts_jFraction (n : ℕ) :
    (jFraction α β z).conts n = ⟨(corecursive α β n).eval z, (monicThreeTerm α β n).eval z⟩ := by
  induction n using Nat.twoStepInduction with
  | zero => simp [GenContFract.zeroth_cont_eq_h_one]
  | one => simp [GenContFract.first_cont_eq (jFraction_s_get?_zero α β z)]
  | more n ih₀ ih₁ =>
    rw [GenContFract.conts_recurrence (jFraction_s_get?_succ α β z n) ih₀ ih₁]
    simp only [corecursive_add_two, monicThreeTerm_add_two, eval_sub, eval_mul, eval_X, eval_C]
    congr 1 <;> ring

/-- The `n`-th continuant quotient `convs n = A_n / B_n` of the J-fraction is the quotient
`p_n^{(0)}(z) / p_n(z)` of the values at `z` of the corecursive and of the recurrence polynomials.
When `p_n(z) = 0` both sides are `0`, by the convention `x / 0 = 0`. DLMF 18.2.35 states this
quotient for the nested approximant `F_n`, which is `GenContFract.convs'`; identifying `convs`
with `convs'` requires the intermediate denominators to be nonzero. -/
theorem convs_jFraction (n : ℕ) :
    (jFraction α β z).convs n = (corecursive α β n).eval z / (monicThreeTerm α β n).eval z := by
  rw [GenContFract.conv_eq_num_div_den, GenContFract.num_eq_conts_a,
    GenContFract.den_eq_conts_b, conts_jFraction]

variable {z} in
/-- **The convergents in the variable `z⁻¹`.** At `z ≠ 0` the `n`-th continuant quotient of the
J-fraction is `w A(w) / B(w)` with `w = z⁻¹`, for the reversed polynomials `A` of the corecursive
polynomial `p_n^{(0)}` and `B` of the recurrence polynomial `p_n`. -/
theorem convs_jFraction_eq_inv_mul_eval_reverse_div (hz : z ≠ 0) (n : ℕ) :
    (jFraction α β z).convs n =
      z⁻¹ * ((corecursive α β n).reverse.eval z⁻¹ / (monicThreeTerm α β n).reverse.eval z⁻¹) := by
  rcases n with _ | n
  · simp
  have hA := (corecursive α β (n + 1)).eval₂_inv_reverse_mul_pow (RingHom.id K) hz
  have hB := (monicThreeTerm α β (n + 1)).eval₂_inv_reverse_mul_pow (RingHom.id K) hz
  rw [corecursive_succ_eq_monicThreeTerm, natDegree_monicThreeTerm,
    ← corecursive_succ_eq_monicThreeTerm] at hA
  rw [natDegree_monicThreeTerm] at hB
  simp only [eval₂_id] at hA hB
  rw [convs_jFraction, ← hA, ← hB, pow_succ']
  field_simp

end Field

end TauCeti

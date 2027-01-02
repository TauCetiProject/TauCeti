/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Binomial
public import TauCeti.Algebra.Group.ForwardDiff.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Newton's expansion and polynomial functions on the integers

A function `f` on `ℤ` with values in an abelian group is annihilated by the iterated forward
difference `Δ^(d + 1)` if and only if it is given on all of `ℤ` by Newton's expansion
`f n = ∑ j ≤ d, (n choose j) • Δ^j f 0`, where `n choose j` is the binomial coefficient
`Ring.choose` of an integer. Mathlib's Gregory–Newton formula `shift_eq_sum_fwdDiff_iter` is the
expansion for natural numbers `n`, where no condition on `f` is needed. When `d!` is invertible in
the ring of values, these functions are the polynomial functions of degree at most `d`. Over `ℤ`
they are not: `n choose 2` is annihilated by `Δ^3`, and is not a polynomial with integer
coefficients.

The restriction of `f` to `ℕ` does not suffice for these criteria. The function that is `n` for
`n ≥ 0` and `0` for `n < 0` satisfies `Δ^2 f n = 0` for all `n ≥ 0`, but it is not a polynomial
function on `ℤ`.

## Main results

* `TauCeti.fwdDiff_ringChoose`: `Δ (r choose (k + 1)) = (r choose k)` in every binomial ring.
* `TauCeti.eq_of_fwdDiff_iter_eq_zero_of_forall_natCast`: functions on `ℤ` that are annihilated by
  iterated differences with a common nonzero step are determined by their values on `ℕ`;
  `TauCeti.eq_of_fwdDiff_iter_eq_zero_of_eventually_natCast`: the values at all large natural
  numbers suffice.
* `TauCeti.fwdDiff_eq_zero_iff_exists_const` and
  `TauCeti.fwdDiff_iter_succ_eq_zero_iff_exists_const`: `Δ f = 0` if and only if `f` is constant,
  and `Δ^(d + 1) f = 0` if and only if `Δ^d f` is constant.
* `TauCeti.fwdDiff_iter_eq_zero_iff_newton`: `Δ^(d + 1) f = 0` if and only if `f` is given by
  Newton's expansion up to order `d`.
* `TauCeti.exists_polynomial_iff_fwdDiff_int`: over a `ℚ`-algebra, `Δ^(d + 1) f = 0` if and only if
  `f` is a polynomial function of degree at most `d`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Proposition 1.9.2
  (a)–(b).
* C. Defant / Axiom Math, *Enumerative Combinatorics in Lean 4*,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/Counting/FiniteDifference.lean`. The results are adapted from
  `fwdDiff_ringChoose`, `fwdDiff_iter_succ_eq_zero_iff`,
  `eq_sum_fwdDiff_iter_mul_choose_of_fwdDiff_iter_eq_zero` and
  `exists_polynomial_iff_fwdDiff_iter_eq_zero` there. Newton's expansion is stated there for values
  in a field of characteristic zero.
-/

public section

open Filter Finset Function
open scoped fwdDiff

namespace TauCeti

/-! ### Differences of binomial coefficients -/

section RingChoose

variable {R : Type*} [NonAssocRing R] [Pow R ℕ] [NatPowAssoc R] [BinomialRing R]

/-- **Pascal's rule** as a difference: `Δ (r choose (k + 1)) = (r choose k)`. -/
@[simp]
theorem fwdDiff_ringChoose (k : ℕ) :
    Δ_[1] (fun r : R ↦ Ring.choose r (k + 1)) = fun r ↦ Ring.choose r k := by
  ext r
  simp [fwdDiff, Ring.choose_succ_succ]

/-- The `k`-th difference of `r choose (k + j)` is `r choose j`. -/
theorem fwdDiff_iter_ringChoose (j k : ℕ) :
    Δ_[1]^[k] (fun r : R ↦ Ring.choose r (k + j)) = fun r ↦ Ring.choose r j := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply, add_right_comm, fwdDiff_ringChoose, ih]

/-- The differences of `r choose j` of order greater than `j` vanish. -/
theorem fwdDiff_iter_ringChoose_eq_zero_of_lt {j k : ℕ} (h : j < k) :
    Δ_[1]^[k] (fun r : R ↦ Ring.choose r j) = 0 := by
  refine fwdDiff_iter_eq_zero_of_le (m := j + 1) ?_ h
  have hj := fwdDiff_iter_ringChoose (R := R) 0 j
  simp only [add_zero, Ring.choose_zero_right] at hj
  rw [iterate_succ_apply', hj, fwdDiff_const, Pi.zero_def]

end RingChoose

variable {G : Type*} [AddCommGroup G]

/-! ### Functions on the integers annihilated by an iterated difference -/

/-- Two functions on `ℤ` that are annihilated by iterated differences with the same nonzero step
and agree at every natural number are equal. -/
theorem eq_of_fwdDiff_iter_eq_zero_of_forall_natCast {f g : ℤ → G} {s : ℤ} {m n : ℕ} (hs : s ≠ 0)
    (hf : Δ_[s]^[m] f = 0) (hg : Δ_[s]^[n] g = 0) (h : ∀ k : ℕ, f k = g k) : f = g := by
  refine sub_eq_zero.1 (eq_zero_of_fwdDiff_iter_eq_zero_of_forall_natCast (n := max m n) hs ?_
    fun k ↦ sub_eq_zero.2 (h k))
  rw [sub_eq_add_neg, ← neg_one_zsmul]
  simp only [fwdDiff_iter_add, fwdDiff_iter_const_smul, smul_zero, add_zero,
    fwdDiff_iter_eq_zero_of_le hf (le_max_left m n),
    fwdDiff_iter_eq_zero_of_le hg (le_max_right m n)]

/-- Two functions on `ℤ` that are annihilated by iterated differences with the same nonzero step
and agree at all large natural numbers are equal. -/
theorem eq_of_fwdDiff_iter_eq_zero_of_eventually_natCast {f g : ℤ → G} {s : ℤ} {m n : ℕ}
    (hs : s ≠ 0) (hf : Δ_[s]^[m] f = 0) (hg : Δ_[s]^[n] g = 0)
    (h : ∀ᶠ k : ℕ in atTop, f k = g k) : f = g := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  -- the translates of `f` and `g` by `K` agree at every natural number
  have hshift : (fun k : ℤ ↦ f (k + K)) = fun k ↦ g (k + K) :=
    eq_of_fwdDiff_iter_eq_zero_of_forall_natCast hs
      (funext fun k ↦ by rw [fwdDiff_iter_comp_add, hf, Pi.zero_apply, Pi.zero_apply])
      (funext fun k ↦ by rw [fwdDiff_iter_comp_add, hg, Pi.zero_apply, Pi.zero_apply])
      fun k ↦ mod_cast hK (k + K) (Nat.le_add_left K k)
  ext k
  simpa using congrFun hshift (k - K)

/-- The difference with step `1` of a function on `ℤ` vanishes if and only if the function is
constant. -/
theorem fwdDiff_eq_zero_iff_exists_const (f : ℤ → G) : Δ_[1] f = 0 ↔ ∃ c, f = fun _ ↦ c := by
  refine ⟨fun h ↦ ⟨f 0, funext fun n ↦ ?_⟩, ?_⟩
  · have hp : Periodic f 1 := fun n ↦ sub_eq_zero.1 (congrFun h n)
    simpa using hp.zsmul_eq n
  · rintro ⟨c, rfl⟩
    rw [fwdDiff_const, Pi.zero_def]

/-- For a function on `ℤ`, `Δ^(d + 1) f = 0` if and only if `Δ^d f` is constant. -/
theorem fwdDiff_iter_succ_eq_zero_iff_exists_const (f : ℤ → G) (d : ℕ) :
    Δ_[1]^[d + 1] f = 0 ↔ ∃ c, Δ_[1]^[d] f = fun _ ↦ c := by
  rw [iterate_succ_apply', fwdDiff_eq_zero_iff_exists_const]

/-! ### Newton's expansion -/

/-- **Newton's expansion on `ℤ`**: for a function `f` on `ℤ` with values in an abelian group,
`Δ^(d + 1) f = 0` if and only if `f n = ∑ j ≤ d, (n choose j) • Δ^j f 0` for every integer `n`. -/
theorem fwdDiff_iter_eq_zero_iff_newton (f : ℤ → G) (d : ℕ) :
    Δ_[1]^[d + 1] f = 0 ↔
      ∀ n, f n = ∑ j ∈ range (d + 1), Ring.choose n j • Δ_[1]^[j] f 0 := by
  have hnewton : Δ_[1]^[d + 1]
      (∑ j ∈ range (d + 1), fun n : ℤ ↦ Ring.choose n j • Δ_[1]^[j] f 0) = 0 := by
    rw [fwdDiff_iter_finsetSum]
    refine sum_eq_zero fun j hj ↦ ?_
    rw [fwdDiff_iter_smul_const, fwdDiff_iter_ringChoose_eq_zero_of_lt (mem_range.1 hj)]
    simp only [Pi.zero_apply, zero_smul, Pi.zero_def]
  rw [Finset.sum_fn] at hnewton
  refine ⟨fun hf ↦ congrFun <| eq_of_fwdDiff_iter_eq_zero_of_forall_natCast one_ne_zero hf hnewton
    fun m ↦ ?_, fun h ↦ by rwa [← funext h] at hnewton⟩
  -- at a natural number the expansion is the Gregory–Newton formula
  simpa [Ring.choose_natCast] using shift_eq_sum_fwdDiff_iter_of_fwdDiff_iter_eq_zero hf m 0

/-! ### Polynomial functions on the integers -/

section Polynomial

open Polynomial

variable {R : Type*} [Ring R]

/-- **Polynomial functions on `ℤ`**: when `d!` is a unit in the ring `R`, a function `f : ℤ → R` is
given on all of `ℤ` by a polynomial of degree at most `d` if and only if `Δ^(d + 1) f = 0`. -/
theorem exists_polynomial_iff_fwdDiff_int_of_isUnit_factorial (f : ℤ → R) (d : ℕ)
    (hd : IsUnit (d.factorial : R)) :
    (∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℤ, f n = p.eval (n : R)) ↔ Δ_[1]^[d + 1] f = 0 := by
  have hpoly {p : R[X]} (hp : p.natDegree ≤ d) :=
    fwdDiff_iter_eval_intCast_eq_zero_of_natDegree_lt (Nat.lt_succ_iff.2 hp)
  refine ⟨fun ⟨p, hp, hfp⟩ ↦ funext hfp ▸ hpoly hp, fun hf ↦ ?_⟩
  obtain ⟨p, hp, hfp⟩ := exists_eq_eval_natCast_of_fwdDiff_iter_eq_zero (f := fun n : ℕ ↦ f n) hd <|
    funext fun n ↦ by simpa [hf] using fwdDiff_iter_comp_natCast f 1 (d + 1) n
  exact ⟨p, hp, congrFun <| eq_of_fwdDiff_iter_eq_zero_of_forall_natCast one_ne_zero hf (hpoly hp)
    (by simpa using hfp)⟩

/-- **Polynomial functions on `ℤ`**: over a `ℚ`-algebra, a function `f` on `ℤ` is given on all of
`ℤ` by a polynomial of degree at most `d` if and only if `Δ^(d + 1) f = 0`. -/
theorem exists_polynomial_iff_fwdDiff_int [Algebra ℚ R] (f : ℤ → R) (d : ℕ) :
    (∃ p : R[X], p.natDegree ≤ d ∧ ∀ n : ℤ, f n = p.eval (n : R)) ↔ Δ_[1]^[d + 1] f = 0 :=
  exists_polynomial_iff_fwdDiff_int_of_isUnit_factorial f d
    (IsUnit.natCast_factorial_of_algebra ℚ d)

end Polynomial

end TauCeti

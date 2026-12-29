/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ForwardDiff.Basic
public import TauCeti.Algebra.Polynomial.Quasipolynomial.Basic
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Group.ForwardDiff.Int
import TauCeti.Algebra.Polynomial.Degree.Operations

/-!
# Quasipolynomials and iterated differences

Let `Δ_[N]` be the forward difference `f ↦ (n ↦ f (n + N) - f n)` with step `N`. A quasipolynomial
on `ℤ` of quasiperiod `N` whose constituents have degree at most `d` is annihilated by
`Δ_[N]^[d + 1]`, over every commutative ring. Conversely, if `N` and `d!` are invertible, every
function annihilated by `Δ_[N]^[d + 1]` is such a quasipolynomial: on each residue class modulo `N`
it is a polynomial function, by the criterion for polynomial functions on `ℤ`.

## Main results

* `TauCeti.fwdDiff_iter_eval_constituent_eq_zero`: a quasipolynomial of quasiperiod `N` with
  constituents of degree less than `m` is annihilated by `Δ_[N]^[m]`.
* `TauCeti.mem_fwdDiffNilpotentSubring_of_mem_quasipolynomials`: over every commutative ring, a
  function of quasiperiod `N` is annihilated by some iterate of `Δ_[N]`.
* `TauCeti.exists_quasipolynomial_iff_fwdDiff`: over a `ℚ`-algebra, the functions annihilated by
  `Δ_[N]^[d + 1]` are the quasipolynomials of quasiperiod `N` with constituents of degree at most
  `d`.
* `TauCeti.mem_quasipolynomials_iff_mem_fwdDiffNilpotentSubring`: over a `ℚ`-algebra, `f` has
  quasiperiod `N` if and only if some iterate of `Δ_[N]` annihilates `f`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Proposition 1.9.2 (a)
  for `N = 1`, and Section 4.4 for quasipolynomials.
* C. Defant / Axiom Math, *Enumerative Combinatorics in Lean 4*,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean`. The two directions of the
  criterion follow `satisfiesRecurrence_one_sub_X_pow_pow_of_isQuasipolynomialDegLE` (with
  `sum_neg_one_pow_choose_mul_eval_eq_zero`) and
  `isQuasipolynomialDegLE_of_satisfiesRecurrence_one_sub_X_pow_pow` there. These treat functions
  on `ℕ` with values in a field, of characteristic zero for the converse, and state the condition
  as the linear recurrence of `(1 - x ^ N) ^ (d + 1)`.
-/

public section

open Polynomial
open scoped fwdDiff

namespace TauCeti

variable {R : Type*} [CommRing R] {N : ℕ}

/-- A quasipolynomial of quasiperiod `N` whose constituents have degree less than `m` is annihilated
by the `m`-th iterate of the difference with step `N`. -/
theorem fwdDiff_iter_eval_constituent_eq_zero {c : ZMod N → R[X]} {m : ℕ}
    (hc : ∀ a, (c a).natDegree < m) :
    Δ_[(N : ℤ)]^[m] (fun n : ℤ ↦ (c n).eval (n : R)) = 0 := by
  ext n
  -- the values at `n + k * N`, for `k : ℕ`, are the values at `k` of the polynomial `p`
  set p : R[X] := (c n).comp (C (N : R) * X + C (n : R))
  have hp : p.natDegree < m :=
    (natDegree_comp_le_of_natDegree_le_one natDegree_linear_le).trans_lt (hc n)
  have h := congrFun (fwdDiff_iter_eval_natCast_eq_zero_of_natDegree_lt hp) 0
  rw [Pi.zero_apply, fwdDiff_iter_eq_sum_shift] at h ⊢
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [p, mul_comm, add_comm]

/-- A quasipolynomial of quasiperiod `N` is annihilated by some iterate of the difference with step
`N`. The converse over a `ℚ`-algebra is
`TauCeti.mem_quasipolynomials_iff_mem_fwdDiffNilpotentSubring`. -/
theorem mem_fwdDiffNilpotentSubring_of_mem_quasipolynomials {f : ℤ → R}
    (hf : f ∈ quasipolynomials R N) : f ∈ fwdDiffNilpotentSubring R (N : ℤ) := by
  rw [mem_fwdDiffNilpotentSubring]
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨1, by ext; simp [fwdDiff]⟩
  have : NeZero N := ⟨hN⟩
  obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 hf
  exact ⟨_, funext hc ▸ fwdDiff_iter_eval_constituent_eq_zero fun a ↦
    Nat.lt_succ_iff.2 (Finset.le_sup (f := fun a ↦ (c a).natDegree) (Finset.mem_univ a))⟩

/-- When `N` and `d!` are units in the commutative ring `R`, a function `f : ℤ → R` is a
quasipolynomial of quasiperiod `N` with constituents of degree at most `d` if and only if
`Δ_[N]^[d + 1] f = 0`. -/
theorem exists_quasipolynomial_iff_fwdDiff_of_isUnit (f : ℤ → R) (d : ℕ) (hN : IsUnit (N : R))
    (hd : IsUnit (d.factorial : R)) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℤ, f n = (c n).eval (n : R)) ↔
      Δ_[(N : ℤ)]^[d + 1] f = 0 := by
  refine ⟨fun ⟨c, hc, hfc⟩ ↦ funext hfc ▸
    fwdDiff_iter_eval_constituent_eq_zero fun a ↦ Nat.lt_succ_iff.2 (hc a), fun hf ↦ ?_⟩
  obtain ⟨u, hu⟩ := hN
  -- on the residue class of `r` the function is `k ↦ f (r + k * N)`, a polynomial function of `k`
  have hline (r : ℤ) :
      ∃ p : R[X], p.natDegree ≤ d ∧ ∀ k : ℤ, f (r + k • (N : ℤ)) = p.eval (k : R) :=
    (exists_polynomial_iff_fwdDiff_int_of_isUnit_factorial _ d hd).2 <| by
      rw [fwdDiff_iter_comp_add_zsmul, hf]
      simp only [Pi.zero_apply, Pi.zero_def]
  choose p hp hfp using hline
  refine ⟨fun a ↦ (p a.cast).comp (C (↑u⁻¹ : R) * X + C (-(↑u⁻¹ * ((a.cast : ℤ) : R)))),
    fun a ↦ (natDegree_comp_le_of_natDegree_le_one natDegree_linear_le).trans (hp _), fun n ↦ ?_⟩
  have hn : ((n : ZMod N).cast : ℤ) + (n / N) • (N : ℤ) = n := by
    rw [ZMod.coe_intCast, smul_eq_mul, Int.emod_add_ediv_mul]
  have hkn : (↑u⁻¹ : R) * n + -(↑u⁻¹ * (((n : ZMod N).cast : ℤ) : R)) = (n / N : ℤ) := by
    have hn' : (((n : ZMod N).cast : ℤ) : R) + (n / N : ℤ) * N = n := by
      exact_mod_cast congrArg (Int.cast : ℤ → R) hn
    linear_combination -(↑u⁻¹ : R) * hn' + (n / N : ℤ) * u.inv_mul - ↑u⁻¹ * (n / N : ℤ) * hu
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, hkn, ← hfp, hn]

section Algebra

variable [Algebra ℚ R]

/-- **Quasipolynomials on `ℤ` by iterated differences**: over a `ℚ`-algebra, a function `f` on `ℤ`
is a quasipolynomial of quasiperiod `N` with constituents of degree at most `d` if and only if
`Δ_[N]^[d + 1] f = 0`. For `N = 0` both conditions hold for every `f`. The case `N = 1` is
`TauCeti.exists_polynomial_iff_fwdDiff_int`. -/
theorem exists_quasipolynomial_iff_fwdDiff (f : ℤ → R) (N d : ℕ) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℤ, f n = (c n).eval (n : R)) ↔
      Δ_[(N : ℤ)]^[d + 1] f = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · refine iff_of_true ⟨fun a ↦ C (f a.cast), fun a ↦ by simp, fun n ↦ by simp⟩ ?_
    exact fwdDiff_iter_eq_zero_of_le (m := 1) (by ext; simp [fwdDiff]) (Nat.le_add_left 1 d)
  · refine exists_quasipolynomial_iff_fwdDiff_of_isUnit f d ?_
      (IsUnit.natCast_factorial_of_algebra ℚ d)
    exact isUnit_natCast_of_ne_zero ℚ hN

/-- Over a `ℚ`-algebra, `f` is a quasipolynomial of quasiperiod `N` if and only if it is annihilated
by some iterate of the difference with step `N`. -/
theorem mem_quasipolynomials_iff_mem_fwdDiffNilpotentSubring {f : ℤ → R} :
    f ∈ quasipolynomials R N ↔ f ∈ fwdDiffNilpotentSubring R (N : ℤ) := by
  refine ⟨mem_fwdDiffNilpotentSubring_of_mem_quasipolynomials, fun hf ↦ ?_⟩
  obtain ⟨m, hm⟩ := mem_fwdDiffNilpotentSubring.1 hf
  obtain ⟨c, -, hc⟩ := (exists_quasipolynomial_iff_fwdDiff f N m).2
    (fwdDiff_iter_eq_zero_of_le hm m.le_succ)
  exact mem_quasipolynomials_iff.2 ⟨c, hc⟩

end Algebra

end TauCeti

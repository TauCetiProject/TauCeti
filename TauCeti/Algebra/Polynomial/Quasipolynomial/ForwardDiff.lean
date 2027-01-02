/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ForwardDiff.Basic
public import TauCeti.Algebra.Polynomial.Quasipolynomial.Basic
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Group.ForwardDiff.Int
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Polynomial.Eval.IntCast

/-!
# Quasipolynomials and iterated differences

Let `Δ_[N]` be the forward difference `f ↦ (n ↦ f (n + N) - f n)` with step `N`. A quasipolynomial
on `ℤ` of quasiperiod `N` whose constituents have degree at most `d` is annihilated by
`Δ_[N]^[d + 1]`, over every ring. Conversely, if `N` and `d!` are invertible, every function
annihilated by `Δ_[N]^[d + 1]` is such a quasipolynomial. The same criterion holds for sequences on
`ℕ`, which are then polynomial functions on each residue class modulo `N`. For `N > 0`, a function
on `ℤ` annihilated by `Δ_[N]^[d + 1]` is determined by its values at all large natural numbers.
Hence, over every commutative ring, two quasipolynomials that agree at all large natural numbers are
equal.

## Main results

* `TauCeti.fwdDiff_iter_eval_constituent_eq_zero`: a quasipolynomial of quasiperiod `N` with
  constituents of degree less than `m` is annihilated by `Δ_[N]^[m]`. For `N ≠ 0` and over a ring
  without additive torsion, the converse holds
  (`TauCeti.fwdDiff_iter_eval_constituent_eq_zero_iff`).
* `TauCeti.mem_fwdDiffNilpotentSubring_of_mem_quasipolynomials`: over every commutative ring, a
  function of quasiperiod `N` is annihilated by some iterate of `Δ_[N]`.
* `TauCeti.IsQuasipolynomial.eq_of_eventually_eq`: over every commutative ring, two quasipolynomials
  that agree at all large natural numbers are equal.
  `TauCeti.isQuasipolynomial_and_eventually_eq_iff` characterizes the one that agrees with a given
  sequence at all large natural numbers.
* `TauCeti.exists_quasipolynomial_iff_fwdDiff`: over a `ℚ`-algebra, the functions annihilated by
  `Δ_[N]^[d + 1]` are the quasipolynomials of quasiperiod `N` with constituents of degree at most
  `d`; `TauCeti.exists_quasipolynomial_natCast_iff_fwdDiff` is the criterion for sequences on `ℕ`.
* `TauCeti.mem_quasipolynomials_iff_mem_fwdDiffNilpotentSubring`: over a commutative `ℚ`-algebra,
  `f` has quasiperiod `N` if and only if some iterate of `Δ_[N]` annihilates `f`.
* `TauCeti.IsQuasipolynomial.exists_fwdDiff_iter_eq_zero`: over every commutative ring, a
  quasipolynomial is annihilated by some iterate of `Δ_[N]` for some `N ≠ 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition (2012), Proposition 1.9.2 (a)
  for `N = 1`, and Section 4.4 for quasipolynomials.
* C. Defant / Axiom Math, *Enumerative Combinatorics in Lean 4*,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0),
  `EnumerativeCombinatorics/RationalSeries/Quasipolynomial.lean`. The two directions of the
  criterion are `satisfiesRecurrence_one_sub_X_pow_pow_of_isQuasipolynomialDegLE` and
  `isQuasipolynomialDegLE_of_satisfiesRecurrence_one_sub_X_pow_pow` there; the proof of the
  converse follows the latter. These treat functions
  on `ℕ` with values in a field, of characteristic zero for the converse, and state the condition
  as the linear recurrence of `(1 - x ^ N) ^ (d + 1)`. That a quasipolynomial on `ℤ` is determined
  by its values on `ℕ` is the uniqueness in `IsQuasipolynomial.existsUnique_isQuasipolynomialInt`
  there, over a field of characteristic zero.
-/

public section

open Filter Polynomial
open scoped fwdDiff

namespace TauCeti

section Ring

variable {R : Type*} [Ring R] {N : ℕ}

/-- The `m`-th iterated difference with step `N` of a quasipolynomial of quasiperiod `N`, at an
integer `n` whose constituent has degree at most `m`, is `N ^ m * m!` times the coefficient of
`X ^ m` in that constituent. -/
theorem fwdDiff_iter_eval_constituent_of_natDegree_le {c : ZMod N → R[X]} {m : ℕ} {n : ℤ}
    (hc : (c n).natDegree ≤ m) :
    Δ_[(N : ℤ)]^[m] (fun k : ℤ ↦ (c k).eval (k : R)) n =
      N ^ m * m.factorial * (c n).coeff m := by
  -- the difference with step `N` at `n` only involves the constituent `c n`
  have h : Δ_[(N : ℤ)]^[m] (fun k : ℤ ↦ (c k).eval (k : R)) n =
      Δ_[N • (1 : R)]^[m] (c n).eval n := by
    simp [fwdDiff_iter_eq_sum_shift]
  rw [h, fwdDiff_iter_nsmul_eq_sum]
  simp [fwdDiff_iter_eval_of_natDegree_le hc, mul_assoc]

/-- A quasipolynomial of quasiperiod `N` whose constituents have degree less than `m` is annihilated
by the `m`-th iterate of the difference with step `N`. -/
theorem fwdDiff_iter_eval_constituent_eq_zero {c : ZMod N → R[X]} {m : ℕ}
    (hc : ∀ a, (c a).degree < m) :
    Δ_[(N : ℤ)]^[m] (fun n : ℤ ↦ (c n).eval (n : R)) = 0 := by
  ext n
  simp [fwdDiff_iter_eval_constituent_of_natDegree_le (natDegree_le_of_degree_le (hc n).le),
    coeff_eq_zero_of_degree_lt (hc n)]

/-- Over a ring without additive torsion, the constituents of a quasipolynomial of nonzero
quasiperiod `N` have degree less than `m` if and only if the `m`-th iterate of the difference with
step `N` annihilates it. For `m = 0` this says that the constituents of the zero function are
zero. -/
theorem fwdDiff_iter_eval_constituent_eq_zero_iff [HasUniqueDiv R] (hN : N ≠ 0)
    {c : ZMod N → R[X]} {m : ℕ} :
    Δ_[(N : ℤ)]^[m] (fun n : ℤ ↦ (c n).eval (n : R)) = 0 ↔ ∀ a, (c a).degree < m := by
  refine ⟨fun h ↦ ZMod.intCast_surjective.forall.2 fun n ↦ ?_,
    fwdDiff_iter_eval_constituent_eq_zero⟩
  by_contra! hm
  -- otherwise the difference of order `natDegree (c n) ≥ m` detects the leading coefficient
  have hn := congrFun (fwdDiff_iter_eq_zero_of_le h (le_natDegree_of_coe_le_degree hm)) n
  have hlead : (N ^ (c n).natDegree * (c n).natDegree.factorial) • (c n).leadingCoeff = 0 := by
    simpa [fwdDiff_iter_eval_constituent_of_natDegree_le] using hn
  rw [nsmul_eq_zero_iff_right (by positivity), leadingCoeff_eq_zero] at hlead
  simp [hlead] at hm

/-- When `N` and `d!` are units in the ring `R`, a sequence `f : ℕ → R` agrees at every `n ≥ 0`
with a quasipolynomial of quasiperiod `N` with constituents of degree at most `d` if and only if
`Δ_[N]^[d + 1] f = 0`. -/
theorem exists_quasipolynomial_natCast_iff_fwdDiff_of_isUnit (f : ℕ → R) (d : ℕ)
    (hN : IsUnit (N : R)) (hd : IsUnit (d.factorial : R)) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℕ, f n = (c n).eval (n : R)) ↔
      Δ_[N]^[d + 1] f = 0 := by
  refine ⟨fun ⟨c, hc, hfc⟩ ↦ funext fun n ↦ ?_, fun hf ↦ ?_⟩
  · rw [funext hfc]
    have hΔ := fwdDiff_iter_eval_constituent_eq_zero fun a ↦
      (natDegree_le_iff_degree_le.1 (hc a)).trans_lt (Nat.cast_lt.2 d.lt_succ_self)
    simpa [hΔ] using fwdDiff_iter_comp_natCast (fun n : ℤ ↦ (c n).eval (n : R)) N (d + 1) n
  obtain ⟨u, hu⟩ := hN
  -- on the residue class of `r` the sequence is `k ↦ f (k * N + r)`, a polynomial function of `k`
  have hline (r : ℕ) :
      ∃ p : R[X], p.natDegree ≤ d ∧ ∀ k : ℕ, f (k * N + r) = p.eval (k : R) :=
    exists_eq_eval_natCast_of_fwdDiff_iter_eq_zero hd <| funext fun k ↦ by
      simpa [fwdDiff_iter_comp_add, hf] using
        fwdDiff_iter_natCast_mul (fun n : ℕ ↦ f (n + r)) N (d + 1) k
  choose p hp hfp using hline
  refine ⟨fun a ↦ (p a.val).comp (C (↑u⁻¹ : R) * X + C (-(↑u⁻¹ * (a.val : R)))),
    fun a ↦ (natDegree_comp_le_of_natDegree_le_one natDegree_linear_le).trans (hp _), fun n ↦ ?_⟩
  have hn : ((n / N : ℕ) : R) * N + (n % N : ℕ) = n := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod']
  have hkn : (↑u⁻¹ : R) * n + -(↑u⁻¹ * ((n % N : ℕ) : R)) = (n / N : ℕ) := by
    rw [← hn, mul_add, add_neg_cancel_right, Nat.cast_comm, ← hu, u.inv_mul_cancel_left]
  have hcomp := eval_comp_intCast (p (n % N))
    (C (↑u⁻¹ : R) * X + C (-(↑u⁻¹ * ((n % N : ℕ) : R)))) n
  simp only [Int.cast_natCast, eval_add, eval_C_mul, eval_C, eval_X, hkn] at hcomp
  simp only [ZMod.val_natCast]
  rw [hcomp, ← hfp, Nat.div_add_mod']

/-- When `N` and `d!` are units in the ring `R`, a function `f : ℤ → R` is a quasipolynomial of
quasiperiod `N` with constituents of degree at most `d` if and only if
`Δ_[N]^[d + 1] f = 0`. -/
theorem exists_quasipolynomial_iff_fwdDiff_of_isUnit (f : ℤ → R) (d : ℕ) (hN : IsUnit (N : R))
    (hd : IsUnit (d.factorial : R)) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℤ, f n = (c n).eval (n : R)) ↔
      Δ_[(N : ℤ)]^[d + 1] f = 0 := by
  have hquasi {c : ZMod N → R[X]} (hc : ∀ a, (c a).natDegree ≤ d) :=
    fwdDiff_iter_eval_constituent_eq_zero fun a ↦
      (natDegree_le_iff_degree_le.1 (hc a)).trans_lt (Nat.cast_lt.2 d.lt_succ_self)
  refine ⟨fun ⟨c, hc, hfc⟩ ↦ funext hfc ▸ hquasi hc, fun hf ↦ ?_⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (Nat.cast_zero (R := R) ▸ hN))
    exact ⟨0, by simp, fun n ↦ Subsingleton.elim _ _⟩
  -- the constituents of the restriction to `ℕ` are those of `f`
  obtain ⟨c, hc, hfc⟩ := (exists_quasipolynomial_natCast_iff_fwdDiff_of_isUnit
    (fun n : ℕ ↦ f n) d hN hd).2 <| funext fun n ↦ by
      simpa [hf] using fwdDiff_iter_comp_natCast f N (d + 1) n
  exact ⟨c, hc, congrFun <| eq_of_fwdDiff_iter_eq_zero_of_forall_natCast
    (Nat.cast_ne_zero.2 hN0) hf (hquasi hc) <| by simpa using hfc⟩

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
    rw [Nat.cast_zero, fwdDiff_iter_zero_step f d.succ_ne_zero]
  · refine exists_quasipolynomial_iff_fwdDiff_of_isUnit f d ?_
      (IsUnit.natCast_factorial_of_algebra ℚ d)
    exact isUnit_natCast_of_ne_zero ℚ hN

/-- **Quasipolynomials on `ℕ` by iterated differences**: over a `ℚ`-algebra, a sequence `f` agrees
at every `n ≥ 0` with a quasipolynomial of quasiperiod `N` with constituents of degree at most `d`
if and only if `Δ_[N]^[d + 1] f = 0`. For `N = 0` both conditions hold for every `f`. -/
theorem exists_quasipolynomial_natCast_iff_fwdDiff (f : ℕ → R) (N d : ℕ) :
    (∃ c : ZMod N → R[X], (∀ a, (c a).natDegree ≤ d) ∧ ∀ n : ℕ, f n = (c n).eval (n : R)) ↔
      Δ_[N]^[d + 1] f = 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · refine iff_of_true ⟨fun a ↦ C (f a.val), fun a ↦ by simp, fun n ↦ by simp⟩ ?_
    exact fwdDiff_iter_zero_step f d.succ_ne_zero
  · exact exists_quasipolynomial_natCast_iff_fwdDiff_of_isUnit f d (isUnit_natCast_of_ne_zero ℚ hN)
      (IsUnit.natCast_factorial_of_algebra ℚ d)

end Algebra

end Ring

section CommRing

variable {R : Type*} [CommRing R] {N : ℕ}

/-- A quasipolynomial of quasiperiod `N` is annihilated by some iterate of the difference with step
`N`. The converse over a commutative `ℚ`-algebra is
`TauCeti.mem_quasipolynomials_iff_mem_fwdDiffNilpotentSubring`. -/
theorem mem_fwdDiffNilpotentSubring_of_mem_quasipolynomials {f : ℤ → R}
    (hf : f ∈ quasipolynomials R N) : f ∈ fwdDiffNilpotentSubring R (N : ℤ) := by
  rw [mem_fwdDiffNilpotentSubring]
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨1, by rw [Nat.cast_zero, fwdDiff_iter_zero_step f one_ne_zero]⟩
  have : NeZero N := ⟨hN⟩
  obtain ⟨c, hc⟩ := mem_quasipolynomials_iff.1 hf
  exact ⟨_, funext hc ▸ fwdDiff_iter_eval_constituent_eq_zero fun a ↦
    degree_le_natDegree.trans_lt <| Nat.cast_lt.2 <| Nat.lt_succ_iff.2 <|
      Finset.le_sup (f := fun a ↦ (c a).natDegree) (Finset.mem_univ a)⟩

/-- Two quasipolynomials, possibly of different quasiperiods, that agree at all large natural
numbers are equal. In particular a quasipolynomial is determined by its restriction to `ℕ`. Over a
domain of characteristic zero so are its constituents
(`TauCeti.quasipolynomials.constituent_unique_of_eventually`), but not in general. -/
theorem IsQuasipolynomial.eq_of_eventually_eq {f g : ℤ → R} (hf : IsQuasipolynomial f)
    (hg : IsQuasipolynomial g) (h : ∀ᶠ n : ℕ in atTop, f n = g n) : f = g := by
  obtain ⟨N, hN, hfg⟩ := isQuasipolynomial_iff.1 (hf.sub hg)
  obtain ⟨m, hm⟩ := mem_fwdDiffNilpotentSubring.1 <|
    mem_fwdDiffNilpotentSubring_of_mem_quasipolynomials hfg
  exact sub_eq_zero.1 <| eq_of_fwdDiff_iter_eq_zero_of_eventually_natCast (g := 0) (n := 0)
    (Nat.cast_ne_zero.2 hN) hm rfl (h.mono fun _ hn ↦ sub_eq_zero.2 hn)

/-- If a sequence `f` is given at all large `n` by constituents `c` at a nonzero quasiperiod, then
the function on `ℤ` with these constituents is the only quasipolynomial that agrees with `f` at all
large `n`. -/
theorem isQuasipolynomial_and_eventually_eq_iff {f : ℕ → R} {c : ZMod N → R[X]} (hN : N ≠ 0)
    (hf : ∀ᶠ n : ℕ in atTop, f n = (c n).eval (n : R)) {q : ℤ → R} :
    (IsQuasipolynomial q ∧ ∀ᶠ n : ℕ in atTop, f n = q n) ↔
      q = fun n : ℤ ↦ (c n).eval (n : R) := by
  have hc : IsQuasipolynomial fun n : ℤ ↦ (c n).eval (n : R) :=
    isQuasipolynomial_iff.2 ⟨N, hN, mem_quasipolynomials_iff.2 ⟨c, fun _ ↦ rfl⟩⟩
  refine ⟨fun ⟨hq, hfq⟩ ↦ hq.eq_of_eventually_eq hc ?_, ?_⟩
  · filter_upwards [hf, hfq] with n hn hqn
    simpa [← hqn] using hn
  · rintro rfl
    exact ⟨hc, by simpa using hf⟩

/-- Over a commutative `ℚ`-algebra, `f` is a quasipolynomial of quasiperiod `N` if and only if it is
annihilated by some iterate of the difference with step `N`. -/
theorem mem_quasipolynomials_iff_mem_fwdDiffNilpotentSubring [Algebra ℚ R] {f : ℤ → R} :
    f ∈ quasipolynomials R N ↔ f ∈ fwdDiffNilpotentSubring R (N : ℤ) := by
  refine ⟨mem_fwdDiffNilpotentSubring_of_mem_quasipolynomials, fun hf ↦ ?_⟩
  obtain ⟨m, hm⟩ := mem_fwdDiffNilpotentSubring.1 hf
  obtain ⟨c, -, hc⟩ := (exists_quasipolynomial_iff_fwdDiff f N m).2
    (fwdDiff_iter_eq_zero_of_le hm m.le_succ)
  exact mem_quasipolynomials_iff.2 ⟨c, hc⟩

/-- Over every commutative ring, a quasipolynomial is annihilated by some iterate of the difference
with some step `N ≠ 0`. -/
theorem IsQuasipolynomial.exists_fwdDiff_iter_eq_zero {q : ℤ → R} (hq : IsQuasipolynomial q) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ k, Δ_[(N : ℤ)]^[k] q = 0 := by
  obtain ⟨N, hN, hqN⟩ := isQuasipolynomial_iff.1 hq
  exact ⟨N, hN, mem_fwdDiffNilpotentSubring.1
    (mem_fwdDiffNilpotentSubring_of_mem_quasipolynomials hqN)⟩

end CommRing

end TauCeti

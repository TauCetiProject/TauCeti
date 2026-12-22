/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Evaln
public import TauCeti.Computability.TuringDegree

/-!
# Pointwise representation does not give a uniform oracle program

For each set `Z`, the constant function with value `1` if `Z` is empty and `0` otherwise is
computable, and hence has an oracle program. There is nevertheless no single program computing
these functions for every `Z`, even at one fixed input. A successful computation against the
empty oracle reads only a finite prefix. Adding a singleton at the use leaves that computation
unchanged, although it changes whether the oracle set is empty.

This separates the pointwise representation theorem for oracle computability from the existence
of a program chosen independently of the oracle. The argument uses the finite-use principle;
see R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, III.1.7–9.
-/

public section

namespace TauCeti.Oracle.Single.Code

/-- For each fixed set oracle, a program computes the constant bit indicating its emptiness.
The program may depend on the set. -/
theorem exists_code_const_set_emptiness (Z : Set ℕ) :
    ∃ c : Code, ∀ n, eval Z.oracle c n = Part.some (if Z = ∅ then 1 else 0) := by
  classical
  obtain ⟨c, hc⟩ := exists_code_of_computable
    (Computable.const (if Z = ∅ then 1 else 0 : ℕ))
  exact ⟨c, hc Z.oracle⟩

/-- No oracle program decides whether its set oracle is empty, even at a single fixed input.
Thus pointwise representability cannot in general be made uniform in the oracle. -/
theorem not_exists_code_const_set_emptiness (n : ℕ) :
    ¬∃ c : Code, ∀ Z : Set ℕ,
      eval Z.oracle c n = Part.some (if Z = ∅ then 1 else 0) := by
  classical
  rintro ⟨c, hc⟩
  have hempty : 1 ∈ eval (∅ : Set ℕ).oracle c n := by rw [hc]; simp
  obtain ⟨k, d, hd, hout⟩ := exists_evaln_eq_some_of_mem_eval
    (σ := setAnswers ∅) (by simp [eq_comm]) hempty
  have hsingleton : evaln (setAnswers {d.use}) k c n = some d :=
    evaln_eq_some_of_eqOn hd <| eqOn_setAnswers_iff.2 fun z hz => by
      simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, false_iff]
      exact Nat.ne_of_lt hz
  have hvalue : d.output ∈ eval ({d.use} : Set ℕ).oracle c n :=
    evaln_sound hsingleton (by simp [eq_comm])
  simp [hc, hout] at hvalue

end TauCeti.Oracle.Single.Code

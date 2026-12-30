/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.TypeTwo.AdviceTable
public import TauCeti.Computability.TypeTwo.Computable
import TauCeti.Computability.TypeTwo.PrefixSearch

/-!
# The fixed interpreter and the characterization of continuity

**One program computes every continuous map on Baire space from its advice table.** The program
is chosen before the map, and only the advice depends on `F`:
`∃ e, ∀ F, Continuous F → ComputesIn (adviceTable F) e F`. The program is the prefix search, which
on input `n` looks along the prefixes of `x` for the first positive entry of the advice table.
That entry is `F x n + 1`, and some prefix has a positive entry because, for continuous `F`, the
value `F x n` is determined by a finite prefix of `x`.

Together with the continuity of relatively computable maps (`Type2ComputableIn.continuous`),
this characterizes continuity: a map `F : (ℕ → ℕ) → ℕ → ℕ` is continuous exactly when it is
computable relative to some advice stream (Moschovakis, Exercise 3D.21, stated there for his
recursive functions on product spaces).

## Main results

* `TauCeti.TypeTwo.exists_interpreter`: one program computes every continuous map from its advice
  table.
* `TauCeti.TypeTwo.turingReducible_adviceTable`: for continuous `F`, the stream `F x` is Turing
  reducible to the advice table of `F` when `x` is.
* `TauCeti.TypeTwo.continuous_iff_exists_type2ComputableIn`: a map on Baire space is continuous
  exactly when it is computable relative to some advice stream.

## References

* Y. N. Moschovakis, *Descriptive Set Theory*, 2nd ed., AMS, 2009, Exercise 3D.21, p. 117.
-/

public section

open TauCeti.Oracle.Single
open scoped Computability

namespace TauCeti.TypeTwo

/-- **The fixed interpreter.** One program computes every continuous map on Baire space from its
advice table. -/
theorem exists_interpreter :
    ∃ e : Code, ∀ F : (ℕ → ℕ) → ℕ → ℕ, Continuous F → ComputesIn (adviceTable F) e F := by
  obtain ⟨e, he, -⟩ := exists_prefixSearch
  refine ⟨e, fun F hF => computesIn_iff.2 fun x n => ?_⟩
  -- by continuity some prefix of `x` determines `F · n`, so its entry is positive
  have hex : ∃ m, 0 < adviceTable F (Nat.pair n (prefixCode x m)) :=
    (continuous_iff_forall_exists_cylinder.1 hF x n).imp fun m =>
      (adviceTable_pair_prefixCode_pos_iff F x n m).2
  -- the search stops at the first positive entry, which is `F x n + 1`
  have hfind := (adviceTable_pair_prefixCode_pos_iff F x n _).1 (Nat.find_spec hex)
  rw [he (adviceTable F) x n (Nat.find hex) (Nat.find_spec hex)
      (fun i hi => Nat.eq_zero_of_not_pos (Nat.find_min hex hi)),
    adviceTable_pair_prefixCode, ite_eq_left hfind, Nat.add_sub_cancel]

/-- **The advice table computes the values of a continuous map.** For continuous `F`, the stream
`F x` is Turing reducible to the advice table of `F` whenever `x` is, in particular when `x` is
computable. -/
theorem turingReducible_adviceTable {F : (ℕ → ℕ) → ℕ → ℕ} (hF : Continuous F) {x : ℕ → ℕ}
    (hx : (x : ℕ →. ℕ) ≤ᵀ (adviceTable F : ℕ →. ℕ)) :
    (F x : ℕ →. ℕ) ≤ᵀ (adviceTable F : ℕ →. ℕ) := by
  obtain ⟨e, he⟩ := exists_interpreter
  exact (type2ComputableIn_iff.2 ⟨e, he F hF⟩).turingReducible hx

/-- **Continuity is relative computability** (Moschovakis, Exercise 3D.21): a map on Baire space
is continuous exactly when it is computable relative to some advice stream. -/
theorem continuous_iff_exists_type2ComputableIn {F : (ℕ → ℕ) → ℕ → ℕ} :
    Continuous F ↔ ∃ p, Type2ComputableIn p F := by
  refine ⟨fun hF => ?_, fun ⟨_, hp⟩ => hp.continuous⟩
  obtain ⟨e, he⟩ := exists_interpreter
  exact ⟨adviceTable F, type2ComputableIn_iff.2 ⟨e, he F hF⟩⟩

end TauCeti.TypeTwo

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SAT.Language
public import TauCeti.Computability.SAT.ThreeSAT.Encoding

/-!
# The reduction from SAT to 3-SAT by splitting clauses

A fresh variable connects two consecutive pieces of a long clause. The streaming
encoder implements this split on canonical binary CNF codes and rejects malformed inputs.
-/

public section

namespace TauCeti.Propositional

open Std.Internal.Sat (Literal)
open ThreeCNF

/-- For any starting auxiliary index and any `k ≥ 3`, the split code belongs to `kSatLang k`
exactly when the input formula is satisfiable. -/
-- Simplify before `splitFormula_cons` expands a nonempty input and after `splitBits_encodeCNF`
-- reveals a split code, taking precedence over the general `encodeCNF_mem_kSatLang_iff`.
@[simp↓, simp high]
theorem encodeCNF_splitFormula_mem_kSatLang_iff {k : ℕ} (hk : 3 ≤ k)
    (i : ℕ) (F : List (List (Literal ℕ))) :
    encodeCNF (splitFormula originalNumber auxNumber i F) ∈ kSatLang k ↔
      Satisfiable (cnfOfLists F : Set (Clause ℕ)) := by
  rw [encodeCNF_mem_kSatLang_iff,
    satisfiable_splitFormula_iff _ _ originalNumber_injective auxNumber_injective
      originalNumber_ne_auxNumber]
  refine and_iff_right (fun C hC => ?_)
  obtain ⟨D, hD, rfl⟩ := mem_cnfOfLists_iff.mp hC
  exact D.toFinset_card_le.trans ((length_le_three_of_mem_splitFormula _ _ i F D hD).trans hk)

/-- The same splitting function reduces SAT to each bounded-width language with `3 ≤ k`.
On malformed inputs the output is empty, which belongs to none of these languages. -/
@[simp]
theorem splitBits_mem_kSatLang_iff {k : ℕ} (hk : 3 ≤ k) (bits : List Bool) :
    splitBits bits ∈ kSatLang k ↔ bits ∈ satLang := by
  by_cases h : bits ∈ Set.range encodeCNF
  · obtain ⟨F, rfl⟩ := h
    rw [splitBits_encodeCNF, encodeCNF_splitFormula_mem_kSatLang_iff hk, encodeCNF_mem_satLang_iff]
  · simp only [splitBits_of_notMem_range h, nil_notMem_kSatLang, notMem_satLang_of_notMem_range h]

/-- Every binary CNF instance reduces in polynomial time to one of width at most three. -/
theorem exists_isPolyTime_mem_satLang_iff_mem_kSatLang_three :
    ∃ f : List Bool → List Bool, Computability.IsPolyTime f ∧
      ∀ bits, bits ∈ satLang ↔ f bits ∈ kSatLang 3 :=
  ⟨splitBits, isPolyTime_splitBits, fun bits => (splitBits_mem_kSatLang_iff le_rfl bits).symm⟩

end TauCeti.Propositional

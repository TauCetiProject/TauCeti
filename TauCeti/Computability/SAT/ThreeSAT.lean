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

open ThreeCNF

/-- The output of the clause-splitting reduction belongs to 3-SAT exactly on SAT inputs. -/
@[simp]
theorem splitBits_mem_kSatLang_three_iff (bits : List Bool) :
    splitBits bits ∈ kSatLang 3 ↔ bits ∈ satLang := by
  by_cases h : bits ∈ Set.range encodeCNF
  · obtain ⟨F, rfl⟩ := h
    rw [splitBits_encodeCNF, encodeCNF_mem_kSatLang_iff, encodeCNF_mem_satLang_iff,
      satisfiable_splitFormula_iff _ _ originalNumber_injective auxNumber_injective
        originalNumber_ne_auxNumber]
    refine and_iff_right (fun C hC => ?_)
    obtain ⟨D, hD, rfl⟩ := mem_cnfOfLists_iff.mp hC
    exact D.toFinset_card_le.trans (length_le_three_of_mem_splitFormula _ _ 0 F D hD)
  · have hn : bits ∉ satLang := fun hs =>
      let ⟨F, hF, _⟩ := mem_satLang_iff.mp hs
      h ⟨F, hF⟩
    simp [splitBits_of_notMem_range h, hn]

/-- Every binary CNF instance reduces in polynomial time to one of width at most three. -/
theorem exists_isPolyTime_mem_satLang_iff_mem_kSatLang_three :
    ∃ f : List Bool → List Bool, Computability.IsPolyTime f ∧
      ∀ bits, bits ∈ satLang ↔ f bits ∈ kSatLang 3 :=
  ⟨splitBits, isPolyTime_splitBits, fun bits => (splitBits_mem_kSatLang_three_iff bits).symm⟩

end TauCeti.Propositional

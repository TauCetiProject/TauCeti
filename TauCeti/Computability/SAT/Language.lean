/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language
public import TauCeti.Computability.SAT.Encoding

/-!
# SAT and its bounded-width languages

A word belongs to SAT when it encodes a list of clauses with a common satisfying assignment.
`kSatLang k` also requires at most `k` distinct literals per clause. These languages increase
with `k` and are contained in SAT. At width zero the sole member is the code of the empty formula.
-/

public section

namespace TauCeti.Propositional

/-- The codes of satisfiable CNF formulas. -/
def satLang : Language Bool :=
  {bits | ∃ F, encodeCNF F = bits ∧ Satisfiable (cnfOfLists F : Set (Clause ℕ))}

/-- A string belongs to SAT exactly when it is the code of a satisfiable CNF. -/
theorem mem_satLang_iff {bits : List Bool} :
    bits ∈ satLang ↔ ∃ F, encodeCNF F = bits ∧ Satisfiable (cnfOfLists F : Set (Clause ℕ)) := by
  rfl

/-- The code of a given CNF presentation belongs to SAT exactly when that CNF is satisfiable. -/
@[simp]
theorem encodeCNF_mem_satLang_iff (F : List (List (Std.Internal.Sat.Literal ℕ))) :
    encodeCNF F ∈ satLang ↔ Satisfiable (cnfOfLists F : Set (Clause ℕ)) := by
  simp [mem_satLang_iff, encodeCNF_injective.eq_iff]

/-- Every SAT instance must be a canonical CNF code. -/
@[simp]
theorem notMem_satLang_of_notMem_range {bits : List Bool} (h : bits ∉ Set.range encodeCNF) :
    bits ∉ satLang := by
  intro hs
  obtain ⟨F, hF, _⟩ := mem_satLang_iff.mp hs
  exact h ⟨F, hF⟩

/-- The language of satisfiable CNF codes with at most `k` distinct literals per clause. -/
def kSatLang (k : ℕ) : Language Bool :=
  {bits | ∃ F, encodeCNF F = bits ∧ (∀ C ∈ cnfOfLists F, C.card ≤ k) ∧
    Satisfiable (cnfOfLists F : Set (Clause ℕ))}

/-- Membership in bounded-width SAT is witnessed by a satisfiable presentation of that width. -/
theorem mem_kSatLang_iff {k : ℕ} {bits : List Bool} :
    bits ∈ kSatLang k ↔ ∃ F, encodeCNF F = bits ∧ (∀ C ∈ cnfOfLists F, C.card ≤ k) ∧
      Satisfiable (cnfOfLists F : Set (Clause ℕ)) := by
  rfl

@[simp]
theorem encodeCNF_mem_kSatLang_iff (k : ℕ) (F : List (List (Std.Internal.Sat.Literal ℕ))) :
    encodeCNF F ∈ kSatLang k ↔ (∀ C ∈ cnfOfLists F, C.card ≤ k) ∧
      Satisfiable (cnfOfLists F : Set (Clause ℕ)) := by
  simp [mem_kSatLang_iff, encodeCNF_injective.eq_iff]

@[simp]
theorem nil_notMem_kSatLang (k : ℕ) : [] ∉ kSatLang k := by
  rintro ⟨F, hF, _⟩
  cases F <;> simp at hF

/-- Increasing the width bound preserves membership in bounded-width SAT. -/
theorem kSatLang_mono {k l : ℕ} (h : k ≤ l) : kSatLang k ≤ kSatLang l := by
  intro x hx
  obtain ⟨F, hf, hw, hs⟩ := mem_kSatLang_iff.mp hx
  exact mem_kSatLang_iff.mpr ⟨F, hf, fun C hc => (hw C hc).trans h, hs⟩

/-- Every satisfiable bounded-width formula is an instance of SAT. -/
theorem kSatLang_le_satLang (k : ℕ) : kSatLang k ≤ satLang := by
  intro x hx
  obtain ⟨F, hf, _, hs⟩ := mem_kSatLang_iff.mp hx
  exact mem_satLang_iff.mpr ⟨F, hf, hs⟩

/-- The empty formula is the only satisfiable width-zero presentation. -/
@[simp] theorem kSatLang_zero : kSatLang 0 = {encodeCNF []} := by
  ext x
  constructor
  · intro h
    obtain ⟨F, rfl, hw, hs⟩ := mem_kSatLang_iff.mp h
    cases F with
    | nil => rfl
    | cons C F =>
      have hc : C.toFinset ∈ cnfOfLists (C :: F) := by simp [cnfOfLists_cons]
      have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hw _ hc))
      exact (not_satisfiable_of_empty_mem (he ▸ hc) hs).elim
  · rintro rfl
    apply (encodeCNF_mem_kSatLang_iff 0 []).mpr
    simp [satisfiable_iff]

end TauCeti.Propositional

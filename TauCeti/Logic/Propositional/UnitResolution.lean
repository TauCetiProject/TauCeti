/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Propositional.Resolution.Basic

/-!
# Unit resolution

Unit resolution deletes the negation of a derived unit literal from a derived clause.
Unlike unrestricted resolution, this rule requires one premise to be a singleton clause.
Its derivations are sound because every unit-resolution step is a resolution step.
-/

public section

open Std.Internal.Sat (Literal)

namespace TauCeti.Propositional

variable {V : Type*} [DecidableEq V]

/-- A clause has a unit-resolution derivation from `S` if it is an input clause or follows
by deleting the negation of a derived unit literal from a derived clause. -/
inductive UnitDerivable (S : Set (Clause V)) : Clause V → Prop
  /-- Every input clause is unit derivable. -/
  | of_mem {C : Clause V} : C ∈ S → UnitDerivable S C
  /-- Resolve a derived unit clause against a derived clause containing its negation. -/
  | unit {D : Clause V} {l : Literal V} :
      UnitDerivable S {l} → UnitDerivable S D → l.negate ∈ D →
        UnitDerivable S (D.erase l.negate)

variable {S T : Set (Clause V)} {C : Clause V}

/-- Every unit-resolution derivation is a resolution derivation. -/
theorem UnitDerivable.derivable (h : UnitDerivable S C) : Derivable S C := by
  induction h with
  | of_mem hC => exact .of_mem hC
  | unit _ _ hn ihl ihD =>
    simpa [resolve_def] using ihl.resolve ihD (Finset.mem_singleton_self _) hn

/-- Unit derivations can be substituted for the input clauses of another derivation. -/
theorem UnitDerivable.trans (h : UnitDerivable T C) (hT : ∀ D ∈ T, UnitDerivable S D) :
    UnitDerivable S C := by
  induction h with
  | of_mem hC => exact hT _ hC
  | unit _ _ hn ihl ihD => exact ihl.unit ihD hn

/-- Unit derivability is monotone in its input clause set. -/
theorem UnitDerivable.mono (h : UnitDerivable S C) (hST : S ⊆ T) :
    UnitDerivable T C :=
  h.trans fun _ hD ↦ .of_mem (hST hD)

/-- Delete any collection of literals whose negations are unit derivable. -/
theorem UnitDerivable.sdiff {D : Clause V} (h : UnitDerivable S C)
    (hD : ∀ l ∈ C, l ∈ D → UnitDerivable S {l.negate}) : UnitDerivable S (C \ D) := by
  induction D using Finset.induction_on with
  | empty => simpa using h
  | @insert l D _ ih =>
    rw [Finset.sdiff_insert]
    have hd := ih fun k hk hkD ↦ hD k hk (Finset.mem_insert_of_mem hkD)
    by_cases hl : l ∈ C \ D
    · have hu := hD l (Finset.mem_sdiff.mp hl).1 (Finset.mem_insert_self ..)
      simpa using hu.unit hd (by simpa using hl)
    · rwa [Finset.erase_eq_of_notMem hl]

end TauCeti.Propositional

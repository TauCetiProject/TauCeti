/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.OrderClass
public import TauCeti.SetTheory.Descriptive.WellFoundedTree

/-!
# Examples: coded well-orders and their descending trees

In `Language.order`, whose one binary symbol is `leSymb`, the class `wellOrderClass leSymb` asks
the relation `codeRel leSymb c` of a code to be a strict well-order of `ℕ`.

* The code of `(ℕ, <)` lies in `wellOrderClass leSymb`, with order type `ω`. The code of `(ℤ, <)`
  transported to `ℕ` along `Equiv.intEquivNat` does not.
* The descending tree of the code of `(ℕ, <)` is the tree of strictly decreasing finite sequences
  in `ℕ`. Its rank is `ω + 1`, the successor of the order type
  (`Descriptive.Tree.rank_descendingTree_eq_succ_type`), and so bounds the order type `ω`.
* The descending tree of the transported code of `(ℤ, <)` has the branch `0, -1, -2, …`.
* The code of `(ℕ, ≤)` is not in `wellOrderClass leSymb`, since a coded well-order is strict, and
  its descending tree has the constant branch `0, 0, 0, …`.
-/

public section

open FirstOrder FirstOrder.Language TauCeti RelationalConfiguration Descriptive Tree
open scoped Ordinal

namespace TauCeti.Examples.ModelTheory.WellOrder

/-- The code of `(ℕ, <)` in `Language.order`, reading `leSymb` as the strict order. -/
noncomputable abbrev natLtCode : RelationalConfiguration Language.order ℕ :=
  ofRel fun x y : ℕ => x < y

/-- The code of `(ℤ, <)` transported to `ℕ` along `Equiv.intEquivNat`. -/
noncomputable abbrev intLtCode : RelationalConfiguration Language.order ℕ :=
  ofRel fun x y : ℕ => Equiv.intEquivNat.symm x < Equiv.intEquivNat.symm y

/-- The code of `(ℕ, ≤)` in `Language.order`. -/
noncomputable abbrev natLeCode : RelationalConfiguration Language.order ℕ :=
  @ofStructure Language.order ℕ (orderStructure ℕ)

/-- The code of `(ℕ, <)` is a coded well-order. -/
theorem natLtCode_mem_wellOrderClass : natLtCode ∈ wellOrderClass leSymb := by
  rw [mem_wellOrderClass, codeRel_ofRel]
  infer_instance

-- The code of `(ℕ, <)` has order type `ω`.
example :
    @Ordinal.type ℕ (codeRel leSymb natLtCode)
      (mem_wellOrderClass.1 natLtCode_mem_wellOrderClass) = ω := by
  have := mem_wellOrderClass.1 natLtCode_mem_wellOrderClass
  exact (RelIso.ordinalType_congr (s := ((· < ·) : ℕ → ℕ → Prop))
    ⟨Equiv.refl ℕ, by simp⟩).trans Ordinal.type_nat_lt

-- The descending tree of the code of `(ℕ, <)` is the tree of strictly decreasing sequences.
example : descendingTree (codeRel leSymb natLtCode) = descendingTree (· < ·) := by
  rw [codeRel_ofRel]

-- The descending tree of the code of `(ℕ, <)` has rank `ω + 1`.
example : rank (descendingTree (codeRel leSymb natLtCode)) = ω + 1 := by
  rw [codeRel_ofRel, rank_descendingTree_eq_succ_type, Ordinal.type_nat_lt, Order.succ_eq_add_one]

-- That rank bounds the order type `ω` of the code of `(ℕ, <)`.
example :
    @Ordinal.type ℕ (codeRel leSymb natLtCode)
      (mem_wellOrderClass.1 natLtCode_mem_wellOrderClass) ≤
        rank (descendingTree (codeRel leSymb natLtCode)) :=
  @type_le_rank_descendingTree ℕ _ (mem_wellOrderClass.1 natLtCode_mem_wellOrderClass)

/-- The descending tree of the code of `(ℤ, <)` transported to `ℕ` has the branch
`0, -1, -2, …`. -/
theorem intLtCode_mem_body_descendingTree :
    (fun n : ℕ => Equiv.intEquivNat (-n)) ∈ body (descendingTree (codeRel leSymb intLtCode)) := by
  rw [codeRel_ofRel, mem_body]
  simp only [initialSegment_def]
  exact (forall_ofFn_mem_descendingTree_iff fun n : ℕ => Equiv.intEquivNat (-n)).2 fun n => by simp

-- So its body is nonempty.
example : (body (descendingTree (codeRel leSymb intLtCode))).Nonempty :=
  ⟨_, intLtCode_mem_body_descendingTree⟩

-- The code of `(ℤ, <)` transported to `ℕ` is not a coded well-order.
example : intLtCode ∉ wellOrderClass leSymb := fun h =>
  (isWellFounded_iff_body_eq_empty.1 (isWellFounded_descendingTree_iff.2
    (@IsWellOrder.wf _ _ (mem_wellOrderClass.1 h)))).subset
    intLtCode_mem_body_descendingTree

-- The code of `(ℕ, ≤)` is not a coded well-order: a coded well-order is irreflexive.
example : natLeCode ∉ wellOrderClass leSymb := by
  rw [mem_wellOrderClass, codeRel_leSymb_ofStructure_orderStructure]
  intro h
  exact irrefl (r := ((· ≤ ·) : ℕ → ℕ → Prop)) 0 le_rfl

-- The descending tree of the code of `(ℕ, ≤)` has the constant branch `0, 0, 0, …`.
example : (fun _ : ℕ => 0) ∈ body (descendingTree (codeRel leSymb natLeCode)) := by
  rw [codeRel_leSymb_ofStructure_orderStructure, mem_body]
  simp only [initialSegment_def]
  exact (forall_ofFn_mem_descendingTree_iff fun _ : ℕ => (0 : ℕ)).2 fun _ => le_rfl

end TauCeti.Examples.ModelTheory.WellOrder

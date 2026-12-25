/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Submodule.RankGenFun
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.DeriveFintype

/-!
# Examples of rank-generating functions

* The lattice of subspaces of `𝔽₂²` has rank-generating function `1 + 3 X + X ^ 2`: there are three
  lines.
* Let `P` be the poset on `{0, 1, 2, 3}` whose strict relations are `0 < 2`, `1 < 2` and `1 < 3`.
  Its eight lower sets give the rank-generating function `1 + 2 X + 2 X ^ 2 + 2 X ^ 3 + X ^ 4`.
* In the lattice of lower sets of the two-element antichain, the whole poset is not a cover of the
  empty lower set.
-/

public section

open Finset Module Polynomial

namespace TauCeti.Examples.RankGenFun

/-! ### Subspaces of a plane over the field with two elements -/

example [Fintype (Submodule (ZMod 2) (Fin 2 → ZMod 2))] :
    rankGenFun ℕ (Submodule (ZMod 2) (Fin 2 → ZMod 2)) = 1 + 3 * X + X ^ 2 := by
  rw [rankGenFun_submodule]
  simp [sum_range_succ, gaussianBinomial_succ_succ]
  norm_num

-- A maximal chain of subspaces of the plane consists of `0`, a line and the plane.
example {C : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2))} (hC : IsMaxChain (· ≤ ·) C) :
    C.ncard = 3 := by
  simpa using hC.ncard_eq_of_submodule

/-! ### Lower sets of a poset with four elements -/

/-- The poset on `{0, 1, 2, 3}` whose strict relations are `0 < 2`, `1 < 2` and `1 < 3`. -/
inductive N
  | zero | one | two | three
  deriving DecidableEq, Fintype

namespace N

/-- The order relation of `N`, as a Boolean-valued function. -/
protected def le : N → N → Bool
  | zero, two | one, two | one, three => true
  | a, b => a = b

instance : PartialOrder N where
  le a b := N.le a b
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableLE N := fun a b => inferInstanceAs (Decidable (N.le a b = true))

/-- The lower sets of `N` are the finite sets that are closed downwards. -/
private noncomputable def lowerSetEquiv :
    LowerSet N ≃ {s : Finset N // ∀ a ∈ s, ∀ b ≤ a, b ∈ s} where
  toFun I := ⟨(I : Set N).toFinite.toFinset, by
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe]
    exact fun _ ha _ hba => I.lower hba ha⟩
  invFun s := ⟨s.val, fun a b hba ha => s.property a ha b hba⟩
  left_inv I := by ext; simp
  right_inv s := by ext; simp

example [Fintype (LowerSet N)] :
    rankGenFun ℕ (LowerSet N) = 1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + X ^ 4 := by
  have hsum : ∑ I : LowerSet N, (X : ℕ[X]) ^ (I : Set N).ncard =
      ∑ s : {s : Finset N // ∀ a ∈ s, ∀ b ≤ a, b ∈ s}, X ^ #s.val :=
    Fintype.sum_equiv lowerSetEquiv _ _ fun I => by
      rw [Set.ncard_eq_toFinset_card _ (I : Set N).toFinite, lowerSetEquiv, Equiv.coe_fn_mk]
  have hmap : (univ : Finset {s : Finset N // ∀ a ∈ s, ∀ b ≤ a, b ∈ s}).val.map (#·.val) =
      {0, 1, 1, 2, 2, 3, 3, 4} := by decide
  have hpow := congrArg (fun m => (m.map fun k => (X : ℕ[X]) ^ k).sum) hmap
  rw [rankGenFun_lowerSet, hsum]
  simp only [Multiset.map_map, Function.comp_def] at hpow
  refine hpow.trans ?_
  simp
  ring

end N

/-! ### Covers of lower sets -/

-- In the antichain `Unit ⊕ Unit` the whole poset is not a cover of the empty lower set.
example : ¬ (⊥ : LowerSet (Unit ⊕ Unit)) ⋖ ⊤ := by
  intro h
  simpa [LowerSet.grade_eq, Set.ncard_univ] using h.grade_eq_add_one

end TauCeti.Examples.RankGenFun

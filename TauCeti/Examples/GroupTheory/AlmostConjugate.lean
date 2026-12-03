/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.AlmostConjugate
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Examples: coset permutation characters of the order-two subgroups of `S₃`

In the symmetric group `S₃ = Equiv.Perm (Fin 3)`, the order-two subgroups `H₁ = ⟨(0 1)⟩` and
`H₂ = ⟨(1 2)⟩` are conjugate: conjugation by `(0 2)` carries `H₁` onto `H₂`. Hence they are almost
conjugate, and their coset permutation characters agree.

Here `G ⧸ H` is the set of left cosets `xH`, on which `G` acts by left multiplication, and the
coset permutation character of `H` is `g ↦ #(G ⧸ H)^g`, the number of cosets fixed by `g`. This is
the convention of `TauCeti.Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq`. The group
element `g` fixes the coset `xH` exactly when `x⁻¹ g x ∈ H`. As `H₁` is the stabilizer of `2` and
`H₂` the stabilizer of `0`, each coset space is `Fin 3` with its natural action of `S₃`. The
coset permutation characters are therefore `3, 1, 0` on the identity, the transpositions and the
three-cycles.
-/

public section

namespace TauCeti.Examples.AlmostConjugateSymmetricThree

open Equiv MulAction
open scoped Pointwise

/-- The order-two subgroup `⟨(0 1)⟩` of `S₃`. -/
abbrev H₁ : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 0 1)

/-- The order-two subgroup `⟨(1 2)⟩` of `S₃`. -/
abbrev H₂ : Subgroup (Perm (Fin 3)) := Subgroup.zpowers (swap 1 2)

/-- Conjugation by the transposition `(0 2)` carries `⟨(0 1)⟩` onto `⟨(1 2)⟩`. -/
theorem conj_smul_H₁ : MulAut.conj (swap 0 2 : Perm (Fin 3)) • H₁ = H₂ := by
  rw [Subgroup.pointwise_smul_def]
  exact (MonoidHom.map_zpowers _ _).trans (congrArg Subgroup.zpowers (by decide))

/-- The two order-two subgroups `⟨(0 1)⟩` and `⟨(1 2)⟩` of `S₃` are almost conjugate. -/
theorem almostConjugate_H₁_H₂ : H₁.AlmostConjugate H₂ :=
  conj_smul_H₁ ▸ Subgroup.almostConjugate_conj_smul _ H₁

/-- `⟨(0 1)⟩` is the stabilizer of `2`. -/
theorem stabilizer_two : stabilizer (Perm (Fin 3)) (2 : Fin 3) = H₁ := by
  simpa using stabilizer_perm_fin_three_eq_zpowers 2

/-- `⟨(1 2)⟩` is the stabilizer of `0`. -/
theorem stabilizer_zero : stabilizer (Perm (Fin 3)) (0 : Fin 3) = H₂ := by
  simpa using stabilizer_perm_fin_three_eq_zpowers 0

/-- **The coset permutation character of `⟨(0 1)⟩`** is the permutation character of `S₃` on
`Fin 3`: the coset `xH₁` corresponds to the point `x • 2`. -/
theorem natCard_fixedBy_quotient_H₁ (g : Perm (Fin 3)) :
    Nat.card (fixedBy (Perm (Fin 3) ⧸ H₁) g) = Nat.card (fixedBy (Fin 3) g) :=
  stabilizer_two ▸ natCard_fixedBy_quotient_stabilizer (Perm (Fin 3)) 2 g

/-- **The coset permutation character of `⟨(1 2)⟩`** is the permutation character of `S₃` on
`Fin 3`: the coset `xH₂` corresponds to the point `x • 0`. -/
theorem natCard_fixedBy_quotient_H₂ (g : Perm (Fin 3)) :
    Nat.card (fixedBy (Perm (Fin 3) ⧸ H₂) g) = Nat.card (fixedBy (Fin 3) g) :=
  stabilizer_zero ▸ natCard_fixedBy_quotient_stabilizer (Perm (Fin 3)) 0 g

/-- The number of points of `Fin 3` fixed by a permutation is `3` minus the size of its
support. -/
private theorem natCard_fixedBy_fin_three (g : Perm (Fin 3)) :
    Nat.card (fixedBy (Fin 3) g) = 3 - g.support.card := by
  have h : (fixedBy (Fin 3) g).toFinset = g.supportᶜ := by
    ext x
    simp [Perm.smul_def]
  rw [Nat.card_eq_card_toFinset, h, Finset.card_compl, Fintype.card_fin]

/-- The identity fixes the three points of `Fin 3`. -/
theorem natCard_fixedBy_fin_three_one : Nat.card (fixedBy (Fin 3) (1 : Perm (Fin 3))) = 3 := by
  rw [natCard_fixedBy_fin_three, Perm.support_one, Finset.card_empty]

/-- A transposition of `Fin 3` fixes one point. -/
theorem natCard_fixedBy_fin_three_of_isSwap {g : Perm (Fin 3)} (hg : g.IsSwap) :
    Nat.card (fixedBy (Fin 3) g) = 1 := by
  rw [natCard_fixedBy_fin_three, Perm.card_support_eq_two.2 hg]

/-- A three-cycle of `Fin 3` fixes no point. -/
theorem natCard_fixedBy_fin_three_of_isThreeCycle {g : Perm (Fin 3)} (hg : g.IsThreeCycle) :
    Nat.card (fixedBy (Fin 3) g) = 0 := by
  rw [natCard_fixedBy_fin_three, hg.card_support]

-- The coset permutation characters of `⟨(0 1)⟩` and `⟨(1 2)⟩` are `3` at the identity.
example : Nat.card (fixedBy (Perm (Fin 3) ⧸ H₁) (1 : Perm (Fin 3))) = 3 := by
  rw [natCard_fixedBy_quotient_H₁, natCard_fixedBy_fin_three_one]

example : Nat.card (fixedBy (Perm (Fin 3) ⧸ H₂) (1 : Perm (Fin 3))) = 3 := by
  rw [natCard_fixedBy_quotient_H₂, natCard_fixedBy_fin_three_one]

-- They are `1` at every transposition, including the generators `(0 1)` and `(1 2)` themselves.
example {g : Perm (Fin 3)} (hg : g.IsSwap) : Nat.card (fixedBy (Perm (Fin 3) ⧸ H₁) g) = 1 := by
  rw [natCard_fixedBy_quotient_H₁, natCard_fixedBy_fin_three_of_isSwap hg]

example {g : Perm (Fin 3)} (hg : g.IsSwap) : Nat.card (fixedBy (Perm (Fin 3) ⧸ H₂) g) = 1 := by
  rw [natCard_fixedBy_quotient_H₂, natCard_fixedBy_fin_three_of_isSwap hg]

-- They are `0` at every three-cycle.
example {g : Perm (Fin 3)} (hg : g.IsThreeCycle) :
    Nat.card (fixedBy (Perm (Fin 3) ⧸ H₁) g) = 0 := by
  rw [natCard_fixedBy_quotient_H₁, natCard_fixedBy_fin_three_of_isThreeCycle hg]

example {g : Perm (Fin 3)} (hg : g.IsThreeCycle) :
    Nat.card (fixedBy (Perm (Fin 3) ⧸ H₂) g) = 0 := by
  rw [natCard_fixedBy_quotient_H₂, natCard_fixedBy_fin_three_of_isThreeCycle hg]

-- Equal coset permutation characters recover the almost-conjugacy of `⟨(0 1)⟩` and `⟨(1 2)⟩`.
example : H₁.AlmostConjugate H₂ :=
  Subgroup.almostConjugate_iff_forall_natCard_fixedBy_eq.2 fun g ↦ by
    rw [natCard_fixedBy_quotient_H₁, natCard_fixedBy_quotient_H₂]

end TauCeti.Examples.AlmostConjugateSymmetricThree

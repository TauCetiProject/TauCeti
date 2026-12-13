/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import TauCeti.GroupTheory.AlmostConjugate
public import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.GroupTheory.Perm.FixedBy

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
three-cycles. Over any field `k` these are the values of the character of the permutation
representation `k[S₃ ⧸ Hᵢ]` (`char_ofMulAction_quotient_H₁`, `char_ofMulAction_quotient_H₂`).

Equal characters do not see the convention, but the fixed cosets themselves do. The transposition
`(0 1)` fixes exactly the identity coset among the cosets of `H₁`
(`fixedBy_swap_zero_one_quotient_H₁`), while among the cosets of `H₂` it fixes only `(0 2)H₂` and
not the identity coset (`fixedBy_swap_zero_one_quotient_H₂`).

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977), §2.3, Exercise
  2.6 (the character of a permutation representation is the number of fixed points).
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

/-- The identity fixes the three points of `Fin 3`. -/
theorem natCard_fixedBy_fin_three_one : Nat.card (fixedBy (Fin 3) (1 : Perm (Fin 3))) = 3 := by
  rw [Perm.natCard_fixedBy, Perm.supportFinset_one, Finset.card_empty, Fintype.card_fin]

/-- A transposition of `Fin 3` fixes one point. -/
theorem natCard_fixedBy_fin_three_of_isSwap {g : Perm (Fin 3)} (hg : g.IsSwap) :
    Nat.card (fixedBy (Fin 3) g) = 1 := by
  rw [hg.natCard_fixedBy, Fintype.card_fin]

/-- A three-cycle of `Fin 3` fixes no point. -/
theorem natCard_fixedBy_fin_three_of_isThreeCycle {g : Perm (Fin 3)} (hg : g.IsThreeCycle) :
    Nat.card (fixedBy (Fin 3) g) = 0 := by
  rw [hg.natCard_fixedBy, Fintype.card_fin]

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

/-! ### The permutation representations `k[S₃ ⧸ Hᵢ]` -/

section Character

variable (k : Type*) [Field k]

/-- **The character of the permutation representation `k[S₃ ⧸ ⟨(0 1)⟩]`** at `g` is the number of
points of `Fin 3` fixed by `g`. -/
theorem char_ofMulAction_quotient_H₁ (g : Perm (Fin 3)) :
    (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₁)).character g =
      Nat.card (fixedBy (Fin 3) g) := by
  rw [char_ofMulAction, ← natCard_fixedBy_quotient_H₁,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_fixedBy.symm)]

/-- **The character of the permutation representation `k[S₃ ⧸ ⟨(1 2)⟩]`** at `g` is the number of
points of `Fin 3` fixed by `g`. -/
theorem char_ofMulAction_quotient_H₂ (g : Perm (Fin 3)) :
    (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₂)).character g =
      Nat.card (fixedBy (Fin 3) g) := by
  rw [char_ofMulAction, ← natCard_fixedBy_quotient_H₂,
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_fixedBy.symm)]

-- The character of `k[S₃ ⧸ ⟨(0 1)⟩]` is `3, 1, 0` on the identity, transpositions, three-cycles.
example : (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₁)).character 1 = 3 := by
  rw [char_ofMulAction_quotient_H₁, natCard_fixedBy_fin_three_one, Nat.cast_ofNat]

example {g : Perm (Fin 3)} (hg : g.IsSwap) :
    (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₁)).character g = 1 := by
  rw [char_ofMulAction_quotient_H₁, natCard_fixedBy_fin_three_of_isSwap hg, Nat.cast_one]

example {g : Perm (Fin 3)} (hg : g.IsThreeCycle) :
    (Representation.ofMulAction k (Perm (Fin 3)) (Perm (Fin 3) ⧸ H₁)).character g = 0 := by
  rw [char_ofMulAction_quotient_H₁, natCard_fixedBy_fin_three_of_isThreeCycle hg, Nat.cast_zero]

end Character

/-! ### The left action on cosets -/

/-- For a transposition `τ` of `S₃`, the cosets of `⟨τ⟩` fixed by `g` are exactly the coset `y⟨τ⟩`
when `x⁻¹ g x ∈ {1, τ}` holds exactly for the `x` with `x⁻¹ y ∈ {1, τ}`. Both conditions are
decidable statements about `S₃`, so instances are checked by enumeration. -/
private theorem fixedBy_quotient_zpowers_eq_singleton {τ : Perm (Fin 3)} (hτ : τ.IsSwap)
    (g y : Perm (Fin 3))
    (h : ∀ x : Perm (Fin 3),
      (x⁻¹ * g * x = 1 ∨ x⁻¹ * g * x = τ) ↔ (x⁻¹ * y = 1 ∨ x⁻¹ * y = τ)) :
    fixedBy (Perm (Fin 3) ⧸ Subgroup.zpowers τ) g = {(y : Perm (Fin 3) ⧸ Subgroup.zpowers τ)} := by
  ext q
  induction q using QuotientGroup.induction_on with | H x => ?_
  rw [mem_fixedBy, smul_quotientGroup_mk_eq_self_iff, Set.mem_singleton_iff, QuotientGroup.eq,
    Subgroup.mem_zpowers_iff_of_orderOf_eq_two hτ.orderOf,
    Subgroup.mem_zpowers_iff_of_orderOf_eq_two hτ.orderOf]
  exact h x

/-- Among the cosets of `⟨(0 1)⟩`, the transposition `(0 1)` fixes exactly the identity coset. -/
theorem fixedBy_swap_zero_one_quotient_H₁ :
    fixedBy (Perm (Fin 3) ⧸ H₁) (swap 0 1 : Perm (Fin 3)) =
      {((1 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H₁)} :=
  fixedBy_quotient_zpowers_eq_singleton (Perm.swap_isSwap_iff.2 (by decide)) _ _ (by decide)

/-- Among the cosets of `⟨(1 2)⟩`, the transposition `(0 1)` fixes exactly the coset
`(0 2)⟨(1 2)⟩`, and not the identity coset: the action is by left multiplication, under which
`g` fixes `x⟨(1 2)⟩` exactly when `x⁻¹ g x ∈ ⟨(1 2)⟩`. -/
theorem fixedBy_swap_zero_one_quotient_H₂ :
    fixedBy (Perm (Fin 3) ⧸ H₂) (swap 0 1 : Perm (Fin 3)) =
      {((swap 0 2 : Perm (Fin 3)) : Perm (Fin 3) ⧸ H₂)} :=
  fixedBy_quotient_zpowers_eq_singleton (Perm.swap_isSwap_iff.2 (by decide)) _ _ (by decide)

end TauCeti.Examples.AlmostConjugateSymmetricThree

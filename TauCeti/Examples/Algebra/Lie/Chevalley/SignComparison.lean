/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Chevalley.SignComparison
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD.RootDatum

import Mathlib.Tactic.FinCases

/-!
# Sign twists of Chevalley constants of small root data

Three checks of the comparison of two tables of Chevalley constants.

* A root-free datum has one table and one sign function.
* The root datum of `SO₄` has type `A₁ × A₁`. No root is a sum of two roots, so each
  opposition-invariant sign function gives the same table.
* The root datum of `GL₃` has type `A₂`. There are exactly two tables, and they differ by
  the sign of the root `e₀ - e₂` and its opposite.
-/

public section

open RootPairing RootPairing.ChevalleyConstants

namespace TauCeti.Examples.ChevalleySignComparison

section RootFree

variable {ι X Y : Type*} [IsEmpty ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

example (c c' : P.ChevalleyConstants) (b : P.Base) :
    ∃! s : ι → ℤˣ, ∃ hs : ∀ i, s (P.reflectionPerm i i) = s i, c' = c.twist s hs := by
  simpa [Subsingleton.elim _ (1 : b.support → ℤˣ)] using existsUnique_eq_twist c c' b 1

end RootFree

section TypeAOneTimesAOne

open DynkinType

/-- The two coordinates of a root of `SO₄` are odd. -/
private theorem odd_val_zero (x : TypeDRoot 2) : Odd (x.val 0) := by
  obtain ⟨i, j, hij, hx⟩ := x.exists_eq_single_sub_or_add_or_neg_add
  rcases hx with hx | hx | hx <;> rw [hx] <;> fin_cases i <;> fin_cases j <;> simp_all

/-- In type `A₁ × A₁` each opposition-invariant sign function gives the same table. -/
theorem twist_eq_self_of_typeD_two (c : (typeDClassicalRootDatum 2).ChevalleyConstants)
    (s : TypeDRoot 2 → ℤˣ)
    (hs : ∀ i, s ((typeDClassicalRootDatum 2).reflectionPerm i i) = s i) : c.twist s hs = c := by
  refine (c.twist_eq_self_iff hs).mpr fun i j k hk ↦ ?_
  have h0 : k.val 0 = i.val 0 + j.val 0 := by simpa using congrFun hk 0
  exact absurd (h0 ▸ (odd_val_zero i).add_odd (odd_val_zero j))
    (Int.not_even_iff_odd.mpr (odd_val_zero k))

end TypeAOneTimesAOne

section TypeATwo

open GeneralLinear

/-- The root `e₀ - e₂` of `GL₃`. -/
private def highestRoot : DiagonalRootIndex.{0} 3 := ⟨(ULift.up 0, ULift.up 2), by decide⟩

/-- The sign function that is `-1` on `±(e₀ - e₂)` and `1` on the other roots. -/
def highestRootSign (i : DiagonalRootIndex.{0} 3) : ℤˣ :=
  if i.val.1.down = 1 ∨ i.val.2.down = 1 then 1 else -1

/-- `highestRootSign` is invariant under opposition of roots. -/
theorem highestRootSign_reflectionPerm (i : DiagonalRootIndex.{0} 3) :
    highestRootSign ((diagonalRootDatum.{0} 3).reflectionPerm i i) = highestRootSign i := by
  rw [diagonalRootDatum_reflectionPerm]
  simp [highestRootSign, or_comm]

/-- Opposition-invariant sign functions of type `A₂` are equal if they agree on the two simple roots
and on `e₀ - e₂`. -/
private theorem sign_ext {s t : DiagonalRootIndex.{0} 3 → ℤˣ}
    (hs : ∀ i, s ((diagonalRootDatum.{0} 3).reflectionPerm i i) = s i)
    (ht : ∀ i, t ((diagonalRootDatum.{0} 3).reflectionPerm i i) = t i)
    (h : ∀ i, s (diagonalSimpleRootIndex 2 i) = t (diagonalSimpleRootIndex 2 i))
    (h' : s highestRoot = t highestRoot) : s = t := by
  have key (i : DiagonalRootIndex.{0} 3) (hi : i.val.1.down < i.val.2.down) : s i = t i := by
    have : i = diagonalSimpleRootIndex 2 0 ∨ i = diagonalSimpleRootIndex 2 1 ∨
        i = highestRoot := by
      obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, hab⟩ := i
      fin_cases a <;> fin_cases b <;> simp_all [Subtype.ext_iff, Prod.ext_iff, highestRoot]
    rcases this with rfl | rfl | rfl
    exacts [h 0, h 1, h']
  funext i
  rcases lt_or_gt_of_ne fun h ↦ i.property (ULift.down_injective h) with hi | hi
  · exact key i hi
  · rw [← hs, ← ht]
    exact key _ (by simpa using hi)

private theorem root_highestRoot : (diagonalRootDatum.{0} 3).root highestRoot =
    (diagonalRootDatum.{0} 3).root (diagonalSimpleRootIndex 2 0) +
      (diagonalRootDatum.{0} 3).root (diagonalSimpleRootIndex 2 1) := by
  ext ⟨a⟩
  fin_cases a <;> simp [highestRoot, diagonalRoot_apply]

/-- The sign change of the root `e₀ - e₂` and its opposite changes each table of type `A₂`. -/
theorem twist_highestRootSign_ne (c : (diagonalRootDatum.{0} 3).ChevalleyConstants) :
    c.twist highestRootSign highestRootSign_reflectionPerm ≠ c := fun h ↦ by
  have := (c.twist_eq_self_iff _).mp h _ _ _ root_highestRoot
  simp [highestRootSign, highestRoot] at this

/-- **In type `A₂` there are exactly two tables**: any table is a given one or its twist by the
sign of the root `e₀ - e₂` and its opposite. -/
theorem eq_or_eq_twist_highestRootSign (c c' : (diagonalRootDatum.{0} 3).ChevalleyConstants) :
    c' = c ∨ c' = c.twist highestRootSign highestRootSign_reflectionPerm := by
  obtain ⟨s, ⟨⟨hs, hc⟩, hε⟩, -⟩ := existsUnique_eq_twist c c' (diagonalRootBase.{0} 2) 1
  have hsimple (i : Fin 2) : s (diagonalSimpleRootIndex 2 i) = 1 :=
    hε ⟨_, (bijOn_diagonalSimpleRootIndex 2).mapsTo (Set.mem_univ i)⟩
  subst hc
  rcases Int.units_eq_one_or (s highestRoot) with h | h
  · obtain rfl : s = 1 := sign_ext hs (fun _ ↦ rfl) hsimple h
    exact .inl c.twist_one
  · obtain rfl : s = highestRootSign := sign_ext hs highestRootSign_reflectionPerm
      (fun i ↦ by rw [hsimple]; fin_cases i <;> simp [highestRootSign])
      (by rw [h]; simp [highestRootSign, highestRoot])
    exact .inr rfl

end TypeATwo

end TauCeti.Examples.ChevalleySignComparison

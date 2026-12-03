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
# Sign comparison of Chevalley constants on small root data

* A root-free datum has one table of Chevalley constants.
* The root datum of `SO₄`, of type `A₁ × A₁`, has no root that is a sum of two roots. Every
  opposition-invariant sign function gives the same table.
* The root datum of `GL₃`, of type `A₂`, has two tables. They differ by the sign of the highest
  root `e₀ - e₂` and of its opposite.
-/

public section

open RootPairing

namespace TauCeti.Examples.ChevalleySignComparison

section RootFree

variable {ι X Y : Type*} [IsEmpty ι] [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}

example (c c' : P.ChevalleyConstants) (s : ι → ℤˣ) : c' = c.twist s isEmptyElim :=
  Subsingleton.elim _ _

example (c c' : P.ChevalleyConstants) (b : P.Base) :
    ∃! s : ι → ℤˣ, ∃ hs : ∀ i, s (P.reflectionPerm i i) = s i, c' = c.twist s hs := by
  simpa [Subsingleton.elim _ (1 : b.support → ℤˣ)] using c.existsUnique_eq_twist c' b 1

end RootFree

section TypeAOneTimesAOne

open DynkinType

private theorem odd_apply_zero (x : TypeDRoot 2) : Odd (x.val 0) := by
  obtain ⟨i, j, hij, hx⟩ := x.exists_eq_single_sub_or_add_or_neg_add
  rcases hx with hx | hx | hx <;> rw [hx] <;> fin_cases i <;> fin_cases j <;> simp_all

/-- For type `A₁ × A₁` each opposition-invariant sign function gives the same table. -/
theorem twist_typeDClassicalRootDatum_two (c : (typeDClassicalRootDatum 2).ChevalleyConstants)
    (s : TypeDRoot 2 → ℤˣ) (hs) : c.twist s hs = c :=
  ChevalleyConstants.ext_of_mem_range fun i j ⟨k, hk⟩ ↦ by
    have h := congrFun hk 0
    simp only [typeDClassicalRootDatum_root, Pi.add_apply] at h
    exact absurd (odd_apply_zero k) (by
      rw [h, Int.not_odd_iff_even]; exact (odd_apply_zero i).add_odd (odd_apply_zero j))

end TypeAOneTimesAOne

section TypeATwo

/-- The root datum of `GL₃`, of type `A₂`. -/
noncomputable abbrev glThreeDatum := GeneralLinear.diagonalRootDatum.{0} 3

private abbrev idx (i j : Fin 3) (h : i ≠ j) : GeneralLinear.DiagonalRootIndex.{0} 3 :=
  ⟨(ULift.up i, ULift.up j), by simpa using h⟩

/-- The sign `-1` on the highest root `e₀ - e₂` and its opposite, and `1` on the other roots. -/
def highestRootSign (p : GeneralLinear.DiagonalRootIndex.{0} 3) : ℤˣ :=
  if p.val.1.down = 1 ∨ p.val.2.down = 1 then 1 else -1

private theorem reflectionPerm_idx (i j : Fin 3) (h : i ≠ j) :
    glThreeDatum.reflectionPerm (idx i j h) (idx i j h) = idx j i h.symm :=
  Subtype.ext (by simp)

private theorem forall_index {p : GeneralLinear.DiagonalRootIndex.{0} 3 → Prop}
    (h : ∀ i j h, p (idx i j h)) (a) : p a :=
  h a.val.1.down a.val.2.down fun h ↦ a.property (ULift.down_injective h)

/-- The signs `highestRootSign` are invariant under opposition. -/
theorem highestRootSign_reflectionPerm (p : GeneralLinear.DiagonalRootIndex.{0} 3) :
    highestRootSign (glThreeDatum.reflectionPerm p p) = highestRootSign p :=
  forall_index (p := fun p ↦ highestRootSign (glThreeDatum.reflectionPerm p p) = highestRootSign p)
    (fun i j h ↦ by rw [reflectionPerm_idx]; simp [highestRootSign, or_comm]) p

/-- Opposition-invariant signs are determined by their values on the positive roots. -/
private theorem signs_ext {s s' : GeneralLinear.DiagonalRootIndex.{0} 3 → ℤˣ}
    (hs : ∀ p, s (glThreeDatum.reflectionPerm p p) = s p)
    (hs' : ∀ p, s' (glThreeDatum.reflectionPerm p p) = s' p)
    (h01 : s (idx 0 1 (by decide)) = s' (idx 0 1 (by decide)))
    (h12 : s (idx 1 2 (by decide)) = s' (idx 1 2 (by decide)))
    (h02 : s (idx 0 2 (by decide)) = s' (idx 0 2 (by decide))) : s = s' := by
  have hop (i j : Fin 3) (h : i ≠ j) (h' : s (idx i j h) = s' (idx i j h)) :
      s (idx j i h.symm) = s' (idx j i h.symm) := by
    rw [← reflectionPerm_idx i j h, hs, hs', h']
  refine funext <| forall_index fun i j hij ↦ ?_
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h01
  · exact h02
  · exact hop 0 1 _ h01
  · exact absurd rfl hij
  · exact h12
  · exact hop 0 2 _ h02
  · exact hop 1 2 _ h12
  · exact absurd rfl hij

private theorem highest_root :
    glThreeDatum.root (idx 0 2 (by decide)) =
      glThreeDatum.root (idx 0 1 (by decide)) + glThreeDatum.root (idx 1 2 (by decide)) := by
  simp [GeneralLinear.diagonalRoot_eq_coordinateRoot, SplitTorus.coordinateRoot_def]

variable (c : glThreeDatum.ChevalleyConstants)

/-- For type `A₂` the sign of the highest root changes the table. -/
theorem twist_highestRootSign_ne :
    c.twist highestRootSign highestRootSign_reflectionPerm ≠ c := by
  intro h
  have h' := c.twist_structConst_of_root_eq_add _ highestRootSign_reflectionPerm highest_root
  rw [h] at h'
  have := c.structConst_ne_zero highest_root
  simp [highestRootSign] at h'
  omega

/-- For type `A₂` there are two tables. They differ by the sign of the highest root. -/
theorem eq_or_eq_twist_highestRootSign (c' : glThreeDatum.ChevalleyConstants) :
    c' = c ∨ c' = c.twist highestRootSign highestRootSign_reflectionPerm := by
  obtain ⟨s, ⟨hb, hs, rfl⟩, -⟩ :=
    c.existsUnique_eq_twist c' (GeneralLinear.diagonalRootBase.{0} 2) 1
  have h01 : s (idx 0 1 (by decide)) = 1 :=
    hb ⟨_, (GeneralLinear.mem_diagonalRootBase_support 2 _).mpr ⟨0, Subtype.ext
      (Prod.ext (by simp) (by simp))⟩⟩
  have h12 : s (idx 1 2 (by decide)) = 1 :=
    hb ⟨_, (GeneralLinear.mem_diagonalRootBase_support 2 _).mpr ⟨1, Subtype.ext
      (Prod.ext (by simp) (by simp))⟩⟩
  rcases Int.units_eq_one_or (s (idx 0 2 (by decide))) with h | h
  · left
    obtain rfl : s = 1 := signs_ext hs (fun _ ↦ rfl) h01 h12 h
    exact c.twist_one
  · right
    obtain rfl : s = highestRootSign :=
      signs_ext hs highestRootSign_reflectionPerm (by simp [h01, highestRootSign])
        (by simp [h12, highestRootSign]) (by simp [h, highestRootSign])
    rfl

end TypeATwo

end TauCeti.Examples.ChevalleySignComparison

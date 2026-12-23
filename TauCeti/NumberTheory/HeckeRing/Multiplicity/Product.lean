/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TauCeti.NumberTheory.HeckeRing.Associativity

import TauCeti.GroupTheory.Coset.Pi
import TauCeti.GroupTheory.DoubleCoset.Pi
import TauCeti.GroupTheory.DoubleCoset.Prod
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic

/-!
# Hecke multiplicities in products of groups

Shimura's multiplicity `m(g, h; d)` counts the left cosets `x Γ₂` in `Γ₁ g Γ₂` with
`x⁻¹ d ∈ Γ₂ h Γ₃` (`DoubleCoset.multiplicity_eq_natCard_image`). In a product of groups, with
product subgroups, both conditions are conditions on the coordinates, so the multiplicity is the
product of the multiplicities of the coordinates. These numbers are the structure constants of the
Hecke ring, so this is why the Hecke ring of a product is the tensor product of the Hecke rings of
the factors.

## Main results

* `DoubleCoset.multiplicity_eq_natCard_image`: the multiplicity as a count of left cosets,
  independent of any choice of representatives.
* `DoubleCoset.multiplicity_prod`: multiplicities in a product of two groups.
* `DoubleCoset.multiplicity_pi`: multiplicities in a finite product of groups.

## References

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.1.
-/

public section

open Subgroup

namespace DoubleCoset

/-- **The multiplicity counts left cosets**: `m(g, h; d)` is the number of left cosets `x Γ₂`
contained in `Γ₁ g Γ₂` with `x⁻¹ d ∈ Γ₂ h Γ₃`. Unlike the definition, this involves no choice of
representatives. -/
theorem multiplicity_eq_natCard_image {G : Type*} [Group G] (Γ₁ Γ₂ Γ₃ : Subgroup G) (g h d : G) :
    multiplicity Γ₁ Γ₂ Γ₃ g h d =
      Nat.card (QuotientGroup.mk ''
        (doubleCoset g Γ₁ Γ₂ ∩ {x | x⁻¹ * d ∈ doubleCoset h Γ₂ Γ₃}) : Set (G ⧸ Γ₂)) := by
  rw [multiplicity_eq_card_filter]
  refine (isCosetSystem_out_mul Γ₁ Γ₂ g).natCard_setOf_mem
    (S := {x | x⁻¹ * d ∈ doubleCoset h Γ₂ Γ₃}) fun x hx k hk ↦ ?_
  simpa [mul_assoc] using (mul_mem_doubleCoset_iff (inv_mem hk)).mpr hx

/-- **Multiplicities in a product of two groups** are the products of the multiplicities of the
coordinates. No finiteness hypothesis is needed. -/
@[simp]
theorem multiplicity_prod {G G' : Type*} [Group G] [Group G'] (Γ₁ Γ₂ Γ₃ : Subgroup G)
    (Γ₁' Γ₂' Γ₃' : Subgroup G') (g h d : G × G') :
    multiplicity (Γ₁.prod Γ₁') (Γ₂.prod Γ₂') (Γ₃.prod Γ₃') g h d =
      multiplicity Γ₁ Γ₂ Γ₃ g.1 h.1 d.1 * multiplicity Γ₁' Γ₂' Γ₃' g.2 h.2 d.2 := by
  simp only [multiplicity_eq_natCard_image]
  rw [← Nat.card_prod, ← Nat.card_congr (Equiv.Set.prod _ _), ← Set.prodMap_image_prod,
    ← Nat.card_image_of_injective (QuotientGroup.prodEquiv Γ₂ Γ₂').injective, Set.image_image]
  congr! 3 with x
  ext x
  simp only [coe_prod, doubleCoset_prod, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq,
    Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
  tauto

/-- **Multiplicities in a finite product of groups** are the products of the multiplicities of the
coordinates. -/
@[simp]
theorem multiplicity_pi {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    (Γ₁ Γ₂ Γ₃ : ∀ i, Subgroup (G i)) (g h d : ∀ i, G i) :
    multiplicity (Subgroup.pi Set.univ Γ₁) (Subgroup.pi Set.univ Γ₂) (Subgroup.pi Set.univ Γ₃)
        g h d =
      ∏ i, multiplicity (Γ₁ i) (Γ₂ i) (Γ₃ i) (g i) (h i) (d i) := by
  -- the coset space of the product subgroup embeds into the product of the coset spaces
  let f (q : (∀ i, G i) ⧸ Subgroup.pi Set.univ Γ₂) (i : ι) : G i ⧸ Γ₂ i :=
    Set.quotientPiEquiv Set.univ Γ₂ q ⟨i, Set.mem_univ i⟩
  have hf : Function.Injective f := fun p q hpq ↦
    (Set.quotientPiEquiv Set.univ Γ₂).injective (funext fun i ↦ congrFun hpq i)
  have hmk (x : ∀ i, G i) :
      f (x : (∀ i, G i) ⧸ Subgroup.pi Set.univ Γ₂) =
        Pi.map (fun i ↦ (QuotientGroup.mk : G i → G i ⧸ Γ₂ i)) x :=
    funext fun i ↦ Set.quotientPiEquiv_mk Set.univ Γ₂ x ⟨i, Set.mem_univ i⟩
  simp only [multiplicity_eq_natCard_image]
  rw [← Nat.card_pi, ← Nat.card_congr (Equiv.Set.univPi _), ← Set.piMap_image_univ_pi,
    ← Nat.card_image_of_injective hf, Set.image_image]
  simp only [hmk]
  congr! 3
  ext x
  simp only [coe_pi, doubleCoset_pi, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_ofPred_eq,
    Pi.mul_apply, Pi.inv_apply, forall_and]

end DoubleCoset

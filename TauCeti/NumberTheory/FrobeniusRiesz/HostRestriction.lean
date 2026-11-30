/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
import TauCeti.FieldTheory.Galois.FixingSubgroup
import TauCeti.NumberTheory.Cyclotomic.CoprimeCompositum

/-!
# Restriction to the base-and-dyadic part of a cyclic CM host

The cyclic host is a compositum of a base-and-dyadic part and two auxiliary quadratic fields.
When the auxiliary primes are prime to the base-and-dyadic level, the subgroup fixing both
auxiliary fields identifies by restriction with the Galois group of the base-and-dyadic part.
In particular, the size of this subgroup can be controlled before the auxiliary primes are
chosen. Neither of the two factors needs to be the full cyclotomic field at its level.

For the cyclic host setup, see Levent Alpöge's `UpperTheory.Top.IsChiField`.
-/

public section

open IntermediateField

namespace TauCeti.FrobeniusRiesz

variable {Ω : Type*} [Field Ω] [CharZero Ω] {m n : ℕ} {C D S B : IntermediateField ℚ Ω}
  [IsCyclotomicExtension {m} ℚ C] [IsCyclotomicExtension {n} ℚ D]

/-- In a compositum of subfields of cyclotomic extensions of coprime orders, the subgroup
fixing the second factor restricts isomorphically to the Galois group of the first factor.
For a cyclic CM host, `S` is the base-and-dyadic compositum and `B` is the compositum of
its auxiliary quadratic fields. -/
noncomputable def cyclicHostFixingSubgroupEquiv (hS : S ≤ C) (hB : B ≤ D)
    (hcop : m.Coprime n) : (B.restrict (le_sup_right : B ≤ S ⊔ B)).fixingSubgroup ≃* Gal(S/ℚ) := by
  haveI := IsCyclotomicExtension.isAbelianGalois {m} ℚ C
  haveI := IsCyclotomicExtension.isAbelianGalois {n} ℚ D
  haveI := IsAbelianGalois.of_algHom (inclusion hS)
  haveI := IsAbelianGalois.of_algHom (inclusion hB)
  let f := inclusion (le_sup_left : S ≤ S ⊔ B)
  let B' := B.restrict (le_sup_right : B ≤ S ⊔ B)
  have hC : C ⊓ D = ⊥ := IsCyclotomicExtension.inf_eq_bot_of_coprime hcop
  have hSB : S ⊓ B = ⊥ := eq_bot_iff.mpr (hC ▸ inf_le_inf hS hB)
  have hS' : lift f.fieldRange = S := by
    rw [lift, AlgHom.map_fieldRange]
    exact fieldRange_val S
  refine MulEquiv.ofBijective (f.restrictNormalHom.domRestrict B'.fixingSubgroup) ⟨?_, ?_⟩
  · apply (f.restrictNormalHom_fixingSubgroup_injective_iff B').mpr
    exact lift_injective (S ⊔ B) (by rw [lift_sup, hS', lift_restrict, lift_top])
  · apply (f.restrictNormalHom_fixingSubgroup_surjective_iff B').mpr
    exact lift_injective (S ⊔ B) (by rw [lift_inf, hS', lift_restrict, lift_bot, hSB])

/-- The cyclic host equivalence acts on the first factor by restricting the given automorphism. -/
@[simp] theorem inclusion_cyclicHostFixingSubgroupEquiv_apply (hS : S ≤ C) (hB : B ≤ D)
    (hcop : m.Coprime n) (σ : (B.restrict (le_sup_right : B ≤ S ⊔ B)).fixingSubgroup) (x : S) :
    inclusion le_sup_left (cyclicHostFixingSubgroupEquiv hS hB hcop σ x) =
      (σ : Gal(↑(S ⊔ B)/ℚ)) (inclusion le_sup_left x) := by
  have := IsCyclotomicExtension.isAbelianGalois {m} ℚ C
  have := IsAbelianGalois.of_algHom (inclusion hS)
  exact (inclusion (le_sup_left : S ≤ S ⊔ B)).restrictNormalHom_commutes σ x

end TauCeti.FrobeniusRiesz

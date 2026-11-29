/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Basic
public import TauCeti.GroupTheory.Complement.Retraction

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Projection

/-!
# Splitting divisible subgroups of abelian groups

A divisible subgroup of an abelian group is a direct summand. Equivalently, it admits an
additive retraction, and the ambient group is noncanonically isomorphic to the product of the
subgroup and its quotient. The kernel of any retraction supplies a complement.

## Main results

* `AddSubgroup.IsDivisible.exists_retraction`: a divisible subgroup admits a retraction.
* `AddSubgroup.IsDivisible.exists_isCompl`: a divisible subgroup has a complement.
* `AddSubgroup.IsDivisible.exists_addEquiv_prod_quotient`: splitting as the product of a
  divisible subgroup and its quotient, compatible with the inclusion and quotient maps.

## References

* L. Fuchs, *Infinite abelian groups*, Vol. I, §§20–21.
-/

public section

namespace AddSubgroup

variable {A : Type*} [AddCommGroup A]

namespace IsDivisible

/-- A divisible subgroup of an abelian group admits a retraction: divisible abelian groups are
injective `ℤ`-modules. -/
theorem exists_retraction {D : AddSubgroup A} (hD : D.IsDivisible) :
    ∃ r : A →+ D, ∀ x : D, r x = x := by
  obtain ⟨_⟩ := isDivisible_iff_nonempty_divisibleBy.1 hD
  let : DivisibleBy D ℤ := AddGroup.divisibleByIntOfDivisibleByNat D
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible D).extension_property_addMonoidHom D.subtype
    Subtype.val_injective (AddMonoidHom.id D)
  exact ⟨r, fun x ↦ DFunLike.congr_fun hr x⟩

/-- A divisible subgroup of an abelian group is a direct summand: it has a complement. The
complement is not canonical. -/
theorem exists_isCompl {D : AddSubgroup A} (hD : D.IsDivisible) :
    ∃ C : AddSubgroup A, IsCompl D C := by
  obtain ⟨r, hr⟩ := hD.exists_retraction
  exact ⟨r.ker, isCompl_ker_of_retraction r hr⟩

/-- An abelian group splits, noncanonically, as the product of a divisible subgroup and the
quotient by it. The second projection is the quotient map, and the inverse on the first
factor is the inclusion of the subgroup. -/
theorem exists_addEquiv_prod_quotient {D : AddSubgroup A} (hD : D.IsDivisible) :
    ∃ e : A ≃+ D × (A ⧸ D),
      (∀ x : A, (e x).2 = QuotientAddGroup.mk x) ∧
      ∀ x : D, e.symm (x, 0) = (x : A) := by
  obtain ⟨r, hr⟩ := hD.exists_retraction
  -- As in `isCompl_ker_of_retraction`, `↥D.toIntSubmodule` is `↥D` by definition, so `r` is a
  -- retraction onto `D.toIntSubmodule` and the `ℤ`-linear splitting lemma applies.
  have hcompl : IsCompl r.toIntLinearMap.ker D.toIntSubmodule.mkQ.ker := by
    rw [Submodule.ker_mkQ]
    exact (toIntSubmodule.isCompl_iff.1 (isCompl_ker_of_retraction r hr)).symm
  have hrange : r.toIntLinearMap.range = ⊤ :=
    LinearMap.range_eq_of_proj (p := D.toIntSubmodule) hr
  let e : A ≃+ D × (A ⧸ D) := (r.toIntLinearMap.equivProdOfSurjectiveOfIsCompl
    D.toIntSubmodule.mkQ hrange D.toIntSubmodule.range_mkQ hcompl).toAddEquiv
  have he (x : A) : e x = (r x, QuotientAddGroup.mk x) :=
    LinearMap.equivProdOfSurjectiveOfIsCompl_apply hrange D.toIntSubmodule.range_mkQ hcompl x
  refine ⟨e, fun x ↦ congrArg Prod.snd (he x), fun x ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, he, hr, (QuotientAddGroup.eq_zero_iff _).2 x.property]

end IsDivisible

end AddSubgroup

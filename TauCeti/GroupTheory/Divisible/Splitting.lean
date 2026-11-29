/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Basic

import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.LinearAlgebra.Projection

/-!
# Splitting divisible subgroups of abelian groups

A divisible subgroup of an abelian group is a direct summand. Equivalently, it admits an
additive retraction, and the ambient group is noncanonically isomorphic to the product of the
subgroup and its quotient. The kernel of any retraction supplies a complement.

## Main results

* `AddSubgroup.isCompl_ker_of_retraction`: the kernel of a retraction complements its target.
* `AddSubgroup.IsDivisible.exists_retraction`: a divisible subgroup admits a retraction.
* `AddSubgroup.IsDivisible.exists_isCompl`: a divisible subgroup has a complement.
* `AddSubgroup.IsDivisible.nonempty_addEquiv_prod_quotient`: splitting as the product of a
  divisible subgroup and its quotient.

## References

* L. Fuchs, *Infinite abelian groups*, Vol. I, §§20–21.
-/

public section

namespace AddSubgroup

variable {A : Type*} [AddCommGroup A]

/-- The kernel of a retraction `r : A →+ D` onto a subgroup `D` of an abelian group
is a complement of `D`. -/
theorem isCompl_ker_of_retraction {D : AddSubgroup A} (r : A →+ D) (hr : ∀ x : D, r x = x) :
    IsCompl D r.ker :=
  -- `LinearMap.isCompl_of_proj` for the `ℤ`-linear map `r.toIntLinearMap`. The carrier of
  -- `D.toIntSubmodule` is that of `D`, so `↥D.toIntSubmodule` is `↥D` by definition. Thus `r` is
  -- a retraction onto `D.toIntSubmodule`; likewise `ker r.toIntLinearMap` is
  -- `r.ker.toIntSubmodule`.
  toIntSubmodule.isCompl_iff.2 <|
    LinearMap.isCompl_of_proj (p := D.toIntSubmodule) (f := r.toIntLinearMap) hr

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
quotient by it. -/
theorem nonempty_addEquiv_prod_quotient {D : AddSubgroup A} (hD : D.IsDivisible) :
    Nonempty (A ≃+ D × (A ⧸ D)) := by
  obtain ⟨r, hr⟩ := hD.exists_retraction
  -- As in `isCompl_ker_of_retraction`, `↥D.toIntSubmodule` is `↥D` by definition, so `r` is a
  -- retraction onto `D.toIntSubmodule` and the `ℤ`-linear splitting lemma applies.
  refine ⟨(r.toIntLinearMap.equivProdOfSurjectiveOfIsCompl D.toIntSubmodule.mkQ
    (LinearMap.range_eq_of_proj (p := D.toIntSubmodule) hr) D.toIntSubmodule.range_mkQ
    ?_).toAddEquiv⟩
  rw [Submodule.ker_mkQ]
  exact (toIntSubmodule.isCompl_iff.1 (isCompl_ker_of_retraction r hr)).symm

end IsDivisible

end AddSubgroup

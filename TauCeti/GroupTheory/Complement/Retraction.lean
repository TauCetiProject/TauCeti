/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.LinearAlgebra.Projection

/-!
# Complements from additive retractions

The kernel of an additive retraction onto a subgroup of an abelian group is a complement of
that subgroup. The retraction and quotient map together identify the ambient group with the
product of the subgroup and its quotient.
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

/-- A retraction onto `D` splits the ambient group as the product of `D` and its quotient.
The forward map pairs the retraction with the quotient map. -/
noncomputable def addEquivProdQuotientOfRetraction (D : AddSubgroup A) (r : A →+ D)
    (hr : ∀ x : D, r x = x) : A ≃+ D × (A ⧸ D) :=
  -- The carriers of `D.toIntSubmodule` and its quotient carry the same additive group
  -- structures as `D` and its additive quotient, so the integer-linear splitting applies.
  (r.toIntLinearMap.equivProdOfSurjectiveOfIsCompl D.toIntSubmodule.mkQ
    (LinearMap.range_eq_of_proj (p := D.toIntSubmodule) hr) D.toIntSubmodule.range_mkQ
    (by
      rw [Submodule.ker_mkQ]
      exact (toIntSubmodule.isCompl_iff.1 (isCompl_ker_of_retraction r hr)).symm)).toAddEquiv

/-- The equivalence from a retraction pairs it with the quotient map. -/
theorem addEquivProdQuotientOfRetraction_apply (D : AddSubgroup A) (r : A →+ D)
    (hr : ∀ x : D, r x = x) (x : A) :
    D.addEquivProdQuotientOfRetraction r hr x = (r x, QuotientAddGroup.mk x) := by
  -- The additive quotient map is definitionally the integer-submodule quotient map.
  simp only [addEquivProdQuotientOfRetraction, LinearEquiv.coe_toAddEquiv]
  rfl

/-- The inverse on the first factor is the subgroup inclusion. -/
theorem addEquivProdQuotientOfRetraction_symm_apply_inl (D : AddSubgroup A) (r : A →+ D)
    (hr : ∀ x : D, r x = x) (x : D) :
    (D.addEquivProdQuotientOfRetraction r hr).symm (x, 0) = (x : A) := by
  apply (D.addEquivProdQuotientOfRetraction r hr).injective
  rw [AddEquiv.apply_symm_apply, addEquivProdQuotientOfRetraction_apply, hr,
    (QuotientAddGroup.eq_zero_iff _).2 x.property]

end AddSubgroup

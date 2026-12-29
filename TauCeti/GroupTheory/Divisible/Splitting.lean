/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Divisible.Basic
public import TauCeti.GroupTheory.Complement.Retraction

import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.Algebra.Group.Prod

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
* `AddSubgroup.IsDivisible.exists_addEquiv_prod_of_ker_eq`: splitting by a surjective homomorphism
  with divisible kernel, as the product of the kernel and the codomain.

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
  have := isDivisible_iff_isDivisibleBy.1 hD
  obtain ⟨r, hr⟩ := (Module.Baer.of_isDivisibleBy D).extension_property_addMonoidHom D.subtype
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
  exact ⟨D.addEquivProdQuotientOfRetraction r hr,
    fun x ↦ congrArg Prod.snd (D.addEquivProdQuotientOfRetraction_apply r hr x),
    D.addEquivProdQuotientOfRetraction_symm_apply_inl r hr⟩

/-- An abelian group with a surjective homomorphism `f` whose kernel `D` is divisible splits,
noncanonically, as the product of `D` and the codomain of `f`. The isomorphism sends `x` in `D` to
`(x, 0)`, and its second component is `f`. -/
theorem exists_addEquiv_prod_of_ker_eq {B : Type*} [AddGroup B] {D : AddSubgroup A}
    (hD : D.IsDivisible) {f : A →+ B} (hf : Function.Surjective f) (hker : f.ker = D) :
    ∃ e : A ≃+ D × B, (∀ x : D, e x = (x, 0)) ∧ ∀ x : A, (e x).2 = f x := by
  obtain ⟨e, he₂, he₁⟩ := hD.exists_addEquiv_prod_quotient
  let g := QuotientAddGroup.liftEquiv D hf hker.symm
  refine ⟨e.trans (.prodCongr (.refl D) g), fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx : e x = (x, 0) := by rw [← he₁ x, e.apply_symm_apply]
    rw [AddEquiv.trans_apply, hx, AddEquiv.prodCongr_apply, map_zero, AddEquiv.refl_apply]
  · rw [AddEquiv.trans_apply, AddEquiv.prodCongr_apply, he₂ x]
    exact QuotientAddGroup.liftEquiv_coe D hf hker.symm x

end IsDivisible

end AddSubgroup

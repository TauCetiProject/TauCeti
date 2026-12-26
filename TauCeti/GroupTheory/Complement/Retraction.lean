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
# Complements from sections and retractions

The kernel of a group homomorphism with a homomorphic section is a complement of the range of the
section. In particular, the kernel of an additive retraction onto a subgroup of an abelian group is
a complement of that subgroup. The retraction and quotient map together identify the ambient group
with the product of the subgroup and its quotient.
-/

public section

namespace MonoidHom

/-- If `s` is a section of a group homomorphism `f`, the kernel of `f` and the range of `s` are
complements in the lattice of subgroups. -/
@[to_additive /-- If `s` is a section of a homomorphism `f` of additive groups, the kernel of `f`
and the range of `s` are complements in the lattice of additive subgroups. -/]
theorem isCompl_ker_range_of_comp_eq_id {G H : Type*} [Group G] [Group H] {f : G →* H}
    {s : H →* G} (h : f.comp s = .id H) : IsCompl f.ker s.range := by
  have hs (x : H) : f (s x) = x := DFunLike.congr_fun h x
  refine ⟨Subgroup.disjoint_def.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
  · rintro _ hx ⟨a, rfl⟩
    rw [← hs a, mem_ker.1 hx, map_one]
  · rw [← inv_mul_cancel_right x (s (f x))]
    exact Subgroup.mul_mem_sup (by simp [mem_ker, hs]) ⟨f x, rfl⟩

end MonoidHom

namespace AddSubgroup

variable {A : Type*} [AddCommGroup A]

/-- The kernel of a retraction `r : A →+ D` onto a subgroup `D` of an abelian group
is a complement of `D`. -/
theorem isCompl_ker_of_retraction {D : AddSubgroup A} (r : A →+ D) (hr : ∀ x : D, r x = x) :
    IsCompl D r.ker := by
  simpa using (AddMonoidHom.isCompl_ker_range_of_comp_eq_id (s := D.subtype)
    (AddMonoidHom.ext hr)).symm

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

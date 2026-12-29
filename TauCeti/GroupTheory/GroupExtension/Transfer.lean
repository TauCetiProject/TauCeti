/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Transfer
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Transfer.Basic

/-!
# The transfer of a group extension with abelian kernel

Let `1 → M → E → G → 1` be a group extension of a finite group `G` by an abelian group `M`. The
image of `M` has finite index in `E`, so the transfer is a homomorphism `E → M`. This file computes
it. On `M` it is the norm `m ↦ ∏ g, g • m`. On the value at `g` of a section with factor set `α` it
is the product `∏ h, α (h, g)`, which is the formula of Nakayama for the reciprocity map. The values
are fixed by `G`, so the transfer gives a homomorphism from the abelianization of `E` to `Mᴳ`.

For the relative Weil group of a Galois extension `L/K` of number fields, `M` is the idele class
group of `L`, and this homomorphism compares the abelianization with the idele class group of `K`.

## Main definitions

* `GroupExtension.transfer`: the transfer `E →* M`.
* `GroupExtension.InducesAction.abelianizationTransfer`: the induced map from the
  abelianization of `E` to the fixed points of `G` in `M`.

## Main results

* `GroupExtension.Section.transfer_eq_prod`: the transfer computed with a section.
* `GroupExtension.InducesAction.transfer_inl`: on the kernel the transfer is the norm.
* `GroupExtension.Section.transfer_section`: on a section the transfer is a product of values of
  the factor set.
* `GroupExtension.InducesAction.smul_transfer`: the values of the transfer are fixed by `G`.
* `GroupExtension.InducesAction.ker_transfer_eq_commutator`,
  `GroupExtension.InducesAction.range_transfer_eq_fixedPoints`: if the induced map is injective, the
  kernel of the transfer is the commutator subgroup; if it is surjective, the values of the transfer
  are the fixed points of `G`.
* `GroupExtension.InducesAction.exists_transfer_eq_prod_smul_iff`: if the induced map is injective,
  the transfer of `e` is a norm from `M` exactly when the image of `e` in `G` is a product of
  commutators.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XIII, Section 2.
* J.-P. Serre, *Local Fields*, Chapter VII, Section 8, and Chapter XI, Section 3.
-/

public section

open TauCeti.GroupExtension

namespace GroupExtension

variable {M E G : Type*} [CommGroup M] [Group E] [Group G] (S : GroupExtension M E G)

/-- The **transfer** `E →* M` of an extension of a finite group `G` by an abelian group `M`. -/
noncomputable def transfer [Finite G] : E →* M :=
  haveI := S.finiteIndex_range_inl
  MonoidHom.transfer (MonoidHom.ofInjective S.inl_injective).symm.toMonoidHom

/-- The transfer of an extension is `MonoidHom.transfer` for the image of the kernel. -/
theorem transfer_def [Finite G] :
    haveI := S.finiteIndex_range_inl
    S.transfer = MonoidHom.transfer (MonoidHom.ofInjective S.inl_injective).symm.toMonoidHom :=
  (rfl)

variable {S}

/-- **The transfer computed with a section** `σ`. If `σ g * e = m g * σ (g * ē)` for all `g`, where
`ē` is the image of `e` in `G`, then the transfer of `e` is the product of the elements `m g`. -/
theorem Section.transfer_eq_prod [Fintype G] (σ : S.Section) {e : E} {m : G → M}
    (hm : ∀ g, σ g * e = S.inl (m g) * σ (g * S.rightHom e)) : S.transfer e = ∏ g, m g := by
  rw [S.transfer_def, MonoidHom.transfer_eq_prod_mul_of_bijective _ σ σ.mk_section_bijective e
    (· * S.rightHom e) fun g ↦ by
      rw [eq_comm, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, hm, mul_inv_cancel_right]
      exact ⟨_, rfl⟩]
  refine Fintype.prod_congr _ _ fun g ↦ (MulEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
  simp [MonoidHom.ofInjective_apply, hm g]

/-- **On a section the transfer is the product of Nakayama** of the factor set `α`: the transfer of
`σ g` is the product of the values `α (h, g)`. -/
theorem Section.transfer_section [Fintype G] (σ : S.Section) (g : G) :
    S.transfer (σ g) = ∏ h, factorSetFun σ (h, g) :=
  σ.transfer_eq_prod fun h ↦ by rw [section_mul, σ.rightHom_section]

variable [MulDistribMulAction G M]

/-- **On the kernel the transfer is the norm.** -/
theorem InducesAction.transfer_inl [Fintype G] (hS : S.InducesAction) (m : M) :
    S.transfer (S.inl m) = ∏ g : G, g • m :=
  S.surjInvRightHom.transfer_eq_prod fun g ↦ by
    rw [S.surjInvRightHom.inl_smul hS, S.rightHom_inl, mul_one, inv_mul_cancel_right]

/-- The values of the transfer are fixed by `G`. -/
theorem InducesAction.smul_transfer [Finite G] (hS : S.InducesAction) (g : G) (e : E) :
    g • S.transfer e = S.transfer e := by
  have := S.finiteIndex_range_inl
  refine MonoidHom.apply_transfer_eq_self_of_conj _ (S.surjInvRightHom g)
    (MulDistribMulAction.toMonoidHom M g) (fun x ↦ ?_) e
  obtain ⟨m, rfl⟩ := (MonoidHom.ofInjective S.inl_injective).surjective x
  refine Eq.symm ((MulEquiv.symm_apply_eq _).2 (Subtype.ext ?_))
  simp [MulAut.conjNormal_apply, MonoidHom.ofInjective_apply, S.surjInvRightHom.inl_smul hS]

/-- Two elements of `E` with the same image in `G` have transfers that differ by a norm. -/
theorem InducesAction.exists_transfer_eq_prod_smul_mul [Fintype G] (hS : S.InducesAction) {e e' : E}
    (h : S.rightHom e = S.rightHom e') :
    ∃ m : M, S.transfer e = (∏ g : G, g • m) * S.transfer e' := by
  obtain ⟨m, rfl⟩ := S.exists_eq_inl_mul_of_rightHom_eq h
  exact ⟨m, by rw [map_mul, hS.transfer_inl]⟩

/-- The transfer as a homomorphism from the abelianization of `E` to the fixed points `Mᴳ`. -/
noncomputable def InducesAction.abelianizationTransfer [Finite G] (hS : S.InducesAction) :
    Group.Abelianization E →* FixedPoints.subgroup G M :=
  Group.Abelianization.lift (S.transfer.codRestrict _ fun e g ↦ hS.smul_transfer g e)

@[simp]
theorem InducesAction.coe_abelianizationTransfer_of [Finite G] (hS : S.InducesAction) (e : E) :
    (hS.abelianizationTransfer (Group.Abelianization.of e) : M) = S.transfer e := by
  rw [abelianizationTransfer, Group.Abelianization.lift_apply_of]
  exact congrArg Subtype.val (MonoidHom.codRestrict_apply S.transfer (FixedPoints.subgroup G M) _ e)

/-- If the transfer is injective on the abelianization, its kernel is the commutator subgroup. -/
theorem InducesAction.ker_transfer_eq_commutator [Finite G] (hS : S.InducesAction)
    (h : Function.Injective hS.abelianizationTransfer) : S.transfer.ker = commutator E := by
  ext e
  rw [MonoidHom.mem_ker, ← hS.coe_abelianizationTransfer_of, OneMemClass.coe_eq_one,
    map_eq_one_iff _ h, Group.Abelianization.of_eq_one_iff]

/-- If the transfer maps the abelianization onto the fixed points of `G` in the kernel, these are
the values of the transfer. -/
theorem InducesAction.range_transfer_eq_fixedPoints [Finite G] (hS : S.InducesAction)
    (h : Function.Surjective hS.abelianizationTransfer) :
    S.transfer.range = FixedPoints.subgroup G M := by
  refine le_antisymm ?_ fun m hm ↦ ?_
  · rintro _ ⟨e, rfl⟩ g
    exact hS.smul_transfer g e
  · obtain ⟨x, hx⟩ := h ⟨m, hm⟩
    obtain ⟨e, rfl⟩ := Group.Abelianization.surjective_of E x
    exact ⟨e, by rw [← hS.coe_abelianizationTransfer_of, hx]⟩

/-- If the transfer is injective on the abelianization, the transfer of `e` is a norm from the
kernel exactly when the image of `e` in the quotient lies in the commutator subgroup. -/
theorem InducesAction.exists_transfer_eq_prod_smul_iff [Fintype G] (hS : S.InducesAction)
    (h : Function.Injective hS.abelianizationTransfer) (e : E) :
    (∃ m : M, S.transfer e = ∏ g : G, g • m) ↔ S.rightHom e ∈ commutator G := by
  rw [← map_commutator_of_surjective S.rightHom_surjective, ← hS.ker_transfer_eq_commutator h]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨(S.inl m)⁻¹ * e, ?_, by simp⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hS.transfer_inl, hm, inv_mul_cancel]
  · rintro ⟨k, hk, hke⟩
    obtain ⟨m, hm⟩ := hS.exists_transfer_eq_prod_smul_mul hke.symm
    exact ⟨m, by rw [hm, MonoidHom.mem_ker.1 hk, mul_one]⟩

end GroupExtension

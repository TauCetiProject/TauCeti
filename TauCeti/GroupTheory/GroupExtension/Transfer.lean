/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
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
* `GroupExtension.abelianizationTransfer`: the induced map from the abelianization of `E` to the
  fixed points of `G` in `M`.

## Main results

* `GroupExtension.transfer_eq_prod`: the transfer computed with a section.
* `GroupExtension.transfer_inl`: on the kernel the transfer is the norm.
* `GroupExtension.transfer_section`: on a section the transfer is a product of values of the factor
  set.
* `GroupExtension.smul_transfer`: the values of the transfer are fixed by `G`.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XIII, Section 2.
* J.-P. Serre, *Local Fields*, Chapter VII, Section 8, and Chapter XI, Section 3.
-/

public section

open TauCeti.GroupExtension

namespace GroupExtension

variable {M E G : Type*} [CommGroup M] [Group E] [Group G] (S : GroupExtension M E G)

/-- The kernel of an extension of a finite group has finite index. -/
theorem finiteIndex_range_inl [Finite G] : S.inl.range.FiniteIndex :=
  ⟨by rw [S.index_range_inl]; exact Nat.card_pos.ne'⟩

/-- The **transfer** `E →* M` of an extension of a finite group `G` by an abelian group `M`. -/
noncomputable def transfer [Finite G] : E →* M :=
  haveI := S.finiteIndex_range_inl
  MonoidHom.transfer (MonoidHom.ofInjective S.inl_injective).symm.toMonoidHom

variable {S}

/-- The inverses of the values of a section represent the cosets of the kernel. -/
private theorem Section.bijective_mk_inv (σ : S.Section) :
    Function.Bijective fun g ↦ (((σ g)⁻¹ : E) : E ⧸ S.inl.range) := by
  refine ⟨fun a b h ↦ ?_, fun q ↦ ?_⟩
  · have h := QuotientGroup.eq.1 h
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker] at h
    simpa [mul_inv_eq_one] using h
  · obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨(S.rightHom e)⁻¹, QuotientGroup.eq.2 ?_⟩
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    simp

/-- **The transfer computed with a section** `σ`. If `σ g * e = m g * σ (g * ē)` for all `g`, where
`ē` is the image of `e` in `G`, then the transfer of `e` is the product of the elements `m g`. -/
theorem transfer_eq_prod [Fintype G] (σ : S.Section) {e : E} {m : G → M}
    (hm : ∀ g, σ g * e = S.inl (m g) * σ (g * S.rightHom e)) : S.transfer e = ∏ g, m g := by
  have hm' (g : G) : σ (g * (S.rightHom e)⁻¹) * (e * (σ g)⁻¹) =
      S.inl (m (g * (S.rightHom e)⁻¹)) := by
    rw [← mul_assoc, hm, inv_mul_cancel_right, mul_inv_cancel_right]
  have h := MonoidHom.transfer_eq_prod_of_bijective
    (MonoidHom.ofInjective S.inl_injective).symm.toMonoidHom (fun g ↦ (σ g)⁻¹) σ.bijective_mk_inv e
    (fun g ↦ g * (S.rightHom e)⁻¹) fun g ↦ QuotientGroup.eq.2 (by
      rw [inv_inv, hm']
      exact ⟨_, rfl⟩)
  refine h.trans (Fintype.prod_equiv (Equiv.mulRight (S.rightHom e)⁻¹) _ _ fun g ↦ ?_)
  exact (MulEquiv.symm_apply_eq _).2 (Subtype.ext (by
    simpa [MonoidHom.ofInjective_apply] using hm' g))

/-- **On a section the transfer is the product of Nakayama** of the factor set `α`: the transfer of
`σ g` is the product of the values `α (h, g)`. -/
theorem transfer_section [Fintype G] (σ : S.Section) (g : G) :
    S.transfer (σ g) = ∏ h, factorSetFun σ (h, g) :=
  transfer_eq_prod σ fun h ↦ by rw [section_mul, σ.rightHom_section]

variable [MulDistribMulAction G M]

/-- **On the kernel the transfer is the norm.** -/
theorem transfer_inl [Fintype G] (hS : S.InducesAction) (m : M) :
    S.transfer (S.inl m) = ∏ g : G, g • m :=
  transfer_eq_prod S.surjInvRightHom fun g ↦ by
    rw [S.surjInvRightHom.inl_smul hS, S.rightHom_inl, mul_one, inv_mul_cancel_right]

/-- The values of the transfer are fixed by `G`. -/
theorem smul_transfer [Finite G] (hS : S.InducesAction) (g : G) (e : E) :
    g • S.transfer e = S.transfer e := by
  have := S.finiteIndex_range_inl
  refine MonoidHom.apply_transfer_eq_self_of_conj _ (S.surjInvRightHom g)
    (MulDistribMulAction.toMonoidHom M g) (fun x ↦ ?_) e
  obtain ⟨m, rfl⟩ := (MonoidHom.ofInjective S.inl_injective).surjective x
  refine Eq.symm ((MulEquiv.symm_apply_eq _).2 (Subtype.ext ?_))
  simp [MulAut.conjNormal_apply, MonoidHom.ofInjective_apply, S.surjInvRightHom.inl_smul hS]

/-- Two elements of `E` with the same image in `G` have transfers that differ by a norm. -/
theorem exists_transfer_eq_prod_smul_mul [Fintype G] (hS : S.InducesAction) {e e' : E}
    (h : S.rightHom e = S.rightHom e') :
    ∃ m : M, S.transfer e = (∏ g : G, g • m) * S.transfer e' := by
  obtain ⟨m, hm⟩ : e * e'⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  exact ⟨m, by rw [← transfer_inl hS, hm, ← map_mul, inv_mul_cancel_right]⟩

/-- The transfer as a homomorphism from the abelianization of `E` to the fixed points `Mᴳ`. -/
noncomputable def abelianizationTransfer [Finite G] (hS : S.InducesAction) :
    Group.Abelianization E →* FixedPoints.subgroup G M :=
  Group.Abelianization.lift (S.transfer.codRestrict _ fun e g ↦ smul_transfer hS g e)

@[simp]
theorem coe_abelianizationTransfer_of [Finite G] (hS : S.InducesAction) (e : E) :
    (abelianizationTransfer hS (Group.Abelianization.of e) : M) = S.transfer e := by
  rw [abelianizationTransfer, Group.Abelianization.lift_apply_of]
  -- The value of a corestricted homomorphism is the old value, by the definition of `codRestrict`.
  rfl

end GroupExtension

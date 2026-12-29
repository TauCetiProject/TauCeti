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
public import TauCeti.GroupTheory.GroupExtension.Restriction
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

* `GroupExtension.transfer_eq_prod_of_bijective`, `GroupExtension.Section.transfer_eq_prod`: the
  transfer computed with representatives of the elements of `G`, and with a section.
* `GroupExtension.InducesAction.transfer_inl`: on the kernel the transfer is the norm.
* `GroupExtension.Section.transfer_section`: on a section the transfer is a product of values of
  the factor set.
* `GroupExtension.InducesAction.smul_transfer`: the values of the transfer are fixed by `G`.
* `GroupExtension.transfer_restrict_ker_comp`: transitivity of the transfer.
* `GroupExtension.InducesAction.transfer_restrict_conjNormal`: over a normal subgroup `H` of `G`,
  the transfer is equivariant for conjugation by `E`.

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

/-- **The transfer computed with representatives** `f i ∈ E` of the elements of `G`, indexed by a
finite type `ι`. If `f i * e = m i * f (π i)` with `m i ∈ M` for all `i`, then the transfer of `e`
is the product of the elements `m i`. -/
theorem transfer_eq_prod_of_bijective [Finite G] {ι : Type*} [Fintype ι] (f : ι → E)
    (hf : Function.Bijective fun i ↦ S.rightHom (f i)) {e : E} (π : ι → ι) {m : ι → M}
    (hm : ∀ i, f i * e = S.inl (m i) * f (π i)) : S.transfer e = ∏ i, m i := by
  have hcoe (x y : E) : (x : E ⧸ S.inl.range) = y ↔ S.rightHom x = S.rightHom y := by
    rw [QuotientGroup.eq_iff_div_mem, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div,
      div_eq_one]
  rw [S.transfer_def, MonoidHom.transfer_eq_prod_mul_of_bijective _ f
    ⟨fun i j h ↦ hf.1 ((hcoe _ _).1 h), fun x ↦ by
      induction x using QuotientGroup.induction_on with
      | H x => exact (hf.2 (S.rightHom x)).imp fun _ h ↦ (hcoe _ _).2 h⟩ e π fun i ↦ by
      rw [hm, hcoe, map_mul, S.rightHom_inl, one_mul]]
  refine Fintype.prod_congr _ _ fun i ↦ (MulEquiv.symm_apply_eq _).2 (Subtype.ext ?_)
  simp [MonoidHom.ofInjective_apply, hm i]

/-- **The transfer computed with a section** `σ`. If `σ g * e = m g * σ (g * ē)` for all `g`, where
`ē` is the image of `e` in `G`, then the transfer of `e` is the product of the elements `m g`. -/
theorem Section.transfer_eq_prod [Fintype G] (σ : S.Section) {e : E} {m : G → M}
    (hm : ∀ g, σ g * e = S.inl (m g) * σ (g * S.rightHom e)) : S.transfer e = ∏ g, m g :=
  transfer_eq_prod_of_bijective σ (by simp only [σ.rightHom_section]; exact Function.bijective_id)
    _ hm

/-- **On a section the transfer is the product of Nakayama** of the factor set `α`: the transfer of
`σ g` is the product of the values `α (h, g)`. -/
theorem Section.transfer_section [Fintype G] (σ : S.Section) (g : G) :
    S.transfer (σ g) = ∏ h, factorSetFun σ (h, g) :=
  σ.transfer_eq_prod fun h ↦ by rw [section_mul, σ.rightHom_section]

/-- **Transitivity of the transfer.** For `q : G →* Q` and `r : Q →* R`, let `σ k ∈ E` be
representatives of the elements `k` of `ker r`. If `x` lies over `ker (r ∘ q)` and
`σ k * x = z k * σ (k * y)`, where `z k` lies over `ker q`, then the transfer of `x` over
`ker (r ∘ q)` is the product of the transfers of the `z k` over `ker q`. -/
theorem transfer_restrict_ker_comp {Q R : Type*} [Group Q] [Group R] (q : G →* Q) (r : Q →* R)
    [Finite q.ker] [Fintype r.ker] [Finite (r.comp q).ker] (σ : r.ker → E)
    (hσ : ∀ k, q (S.rightHom (σ k)) = k) (x : (r.comp q).ker.comap S.rightHom) (y : r.ker)
    (z : r.ker → q.ker.comap S.rightHom) (hz : ∀ k, (z k : E) * σ (k * y) = σ k * x) :
    (S.restrict (r.comp q).ker).transfer x = ∏ k, (S.restrict q.ker).transfer (z k) := by
  have := Fintype.ofFinite q.ker
  let ρ := (S.restrict q.ker).surjInvRightHom
  choose m hm using fun (k : r.ker) (n : q.ker) ↦
    (S.restrict q.ker).exists_eq_inl_mul_of_rightHom_eq
      (e := ρ n * z k) (e' := ρ (n * (S.restrict q.ker).rightHom (z k))) (by simp)
  simp only [ρ.transfer_eq_prod (hm _)]
  rw [← Fintype.prod_prod_type']
  -- The products `ρ n * σ k` represent the elements of `ker (r ∘ q)`.
  let f (p : r.ker × q.ker) : (r.comp q).ker.comap S.rightHom := ⟨ρ p.2 * σ p.1, by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, map_mul, MonoidHom.comp_apply, map_mul,
      (ρ p.2).property, one_mul, hσ]
    exact p.1.property⟩
  have hf (p) : ((S.restrict (r.comp q).ker).rightHom (f p) : G) = p.2 * S.rightHom (σ p.1) := by
    rw [restrict_rightHom, map_mul, ← restrict_rightHom, ρ.rightHom_section]
  refine transfer_eq_prod_of_bijective (S := S.restrict (r.comp q).ker) f
    ⟨fun p p' hpp ↦ ?_, fun g ↦ ?_⟩
    (fun p ↦ (p.1 * y, p.2 * (S.restrict q.ker).rightHom (z p.1))) fun p ↦ Subtype.ext ?_
  · have hpp := (hf p).symm.trans ((congrArg Subtype.val hpp).trans (hf p'))
    have h₁ : p.1 = p'.1 := Subtype.ext <| by
      simpa only [map_mul, MonoidHom.mem_ker.1 (Subtype.prop _), one_mul, hσ] using congrArg q hpp
    rw [h₁, mul_left_inj] at hpp
    exact Prod.ext h₁ (Subtype.ext hpp)
  · let k : r.ker := ⟨q g, g.property⟩
    refine ⟨(k, ⟨g * (S.rightHom (σ k))⁻¹, ?_⟩), Subtype.ext ?_⟩
    · rw [MonoidHom.mem_ker, map_mul, map_inv, hσ, mul_inv_cancel]
    · rw [hf, inv_mul_cancel_right]
  · have := congrArg Subtype.val (hm p.1 p.2)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, restrict_inl] at this ⊢
    simp only [f, mul_assoc, ← hz]
    rw [← mul_assoc, this, mul_assoc]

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

/-- **The transfer over a normal subgroup is equivariant.** Let `H` be a finite normal subgroup of
`G`. The transfer of the restricted extension of `H` takes conjugation by `e : E` on the inverse
image of `H` to the action on `M` of the image of `e` in `G`. -/
theorem InducesAction.transfer_restrict_conjNormal (hS : S.InducesAction) (H : Subgroup G)
    [H.Normal] [Finite H] (e : E) (x : H.comap S.rightHom) :
    (S.restrict H).transfer (MulAut.conjNormal e x) =
      S.rightHom e • (S.restrict H).transfer x := by
  have := Fintype.ofFinite H
  let σ := (S.restrict H).surjInvRightHom
  choose m hm using fun h : H ↦ (S.restrict H).exists_eq_inl_mul_of_rightHom_eq
    (e := σ h * x) (e' := σ (h * (S.restrict H).rightHom x)) (by simp)
  -- Compute the right-hand side with the section `σ` and the left-hand side with its conjugate.
  rw [σ.transfer_eq_prod hm, Finset.smul_prod']
  refine transfer_eq_prod_of_bijective (fun h ↦ MulAut.conjNormal e (σ h)) ?_
    (· * (S.restrict H).rightHom x) fun h ↦ ?_
  · simp only [restrict_rightHom_conjNormal, σ.rightHom_section]
    exact (MulAut.conjNormal (S.rightHom e)).bijective
  · rw [← inducesAction_iff.1 hS, ← conjNormal_restrict_inl, ← map_mul, ← map_mul, hm]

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

end GroupExtension

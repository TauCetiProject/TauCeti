/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.GroupTheory.WildInertialParameter.TwistedCentralizer

import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.Subgroup.Centralizer

/-!
# Wild enhancement groups

Let `π : L →* W` be a homomorphism of groups, thought of as the projection of an L-group
`L = G^∨ ⋊ W_F` onto the Weil group, let `P` be a normal subgroup of `W`, thought of as wild
inertia, and let `ρ : P →* L` be a wild inertial parameter (`TauCeti.WildInertialParameter`). The
**wild enhancement group** of `ρ` is

`S_ρ = Z(C_L(ρ)) / (Z(L) ∩ ker π)`,

where `C_L(ρ)` is the twisted centralizer of `ρ` (`MonoidHom.twistedCentralizer`). For
`L = H ⋊[α] W` the subgroup `Z(L) ∩ ker π` consists of the `(z, 1)` with `z` central in `H` and
fixed by `W`, so for `L = G^∨ ⋊ W_F` this is the group `S_ρ = Z(C_L(ρ)) / Z(G^∨)^{W_F}` of
Kurinczuk, Skodlerack and Stevens.

The group `S_ρ` is defined from `ρ` alone. If `W` has trivial centre, as the Weil group of a
nonarchimedean local field does, and `φ` is a section of `π` extending `ρ`, then `Z(C_L(ρ))` is the
subgroup of `Z(C(ρ))` fixed by conjugation by `φ`, where `C(ρ)` is the centralizer of `ρ` in the
kernel of `π`. So `S_ρ` is in general not the group of components of `C(ρ)`.

The kernel of `π` acts on wild inertial parameters by conjugation. If `x • ρ = ρ'`, then
conjugation by `x` is an isomorphism `S_ρ ≃* S_ρ'`, and this isomorphism does not depend on `x`: an
element with `x • ρ = ρ` lies in `C_L(ρ)`, so it commutes with `Z(C_L(ρ))`. So the wild enhancement
group is attached to the conjugacy class of `ρ`, up to a unique isomorphism of this kind.

## Main definitions

* `TauCeti.WildInertialParameter.wildEnhancementKernel`: the subgroup `Z(L) ∩ ker π` of
  `Z(C_L(ρ))`.
* `TauCeti.WildInertialParameter.WildEnhancementGroup`: the wild enhancement group `S_ρ`.
* `TauCeti.WildInertialParameter.centerMulEquiv`: `Z(C_L(ρ))` is the part of `Z(C(ρ))` fixed by an
  extension `φ` of `ρ`.
* `TauCeti.WildInertialParameter.wildEnhancementGroupMulEquiv`: the resulting description of `S_ρ`.
* `TauCeti.WildInertialParameter.wildEnhancementGroupConj`: the isomorphism `S_ρ ≃* S_ρ'` given by
  conjugation by `x` when `x • ρ = ρ'`.

## Main results

* `TauCeti.WildInertialParameter.mem_wildEnhancementKernel_iff_exists_inl`: for a semidirect
  product, the elements of `wildEnhancementKernel` are the invariant central elements of the normal
  factor.
* `TauCeti.WildInertialParameter.subsingleton_wildEnhancementGroup_ofSection_inr`: if `W` has
  trivial centre and `P` acts trivially on `H`, the wild enhancement group of `p ↦ (1, p)` is
  trivial.
* `TauCeti.WildInertialParameter.wildEnhancementGroupConj_eq`: the isomorphism `S_ρ ≃* S_ρ'` does
  not depend on the conjugating element.

## References

* R. Kurinczuk, D. Skodlerack, S. Stevens, *Endo-parameters for p-adic classical groups*,
  Invent. Math. 223 (2021), §1.21.
-/

public section

open SemidirectProduct

namespace TauCeti.WildInertialParameter

variable {L W : Type*} [Group L] [Group W] {P : Subgroup W} [P.Normal] {π : L →* W}
  (ρ : WildInertialParameter π P.subtype)

/-! ### The wild enhancement group -/

/-- The central elements of `L` in the kernel of `π`, as a subgroup of the centre of the twisted
centralizer of `ρ`. For `L = G^∨ ⋊ W_F` this is the group `Z(G^∨)^{W_F}`, embedded by `z ↦ (z, 1)`
(`TauCeti.WildInertialParameter.mem_wildEnhancementKernel_iff_exists_inl`). -/
def wildEnhancementKernel : Subgroup (Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :=
  (Subgroup.center L ⊓ π.ker).comap ((Subgroup.subtype _).comp (Subgroup.subtype _))

variable {ρ} in
@[simp]
theorem mem_wildEnhancementKernel {z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)} :
    z ∈ ρ.wildEnhancementKernel ↔
      ((z : ρ.toMonoidHom.twistedCentralizer π) : L) ∈ Subgroup.center L ∧
        π (z : ρ.toMonoidHom.twistedCentralizer π) = 1 :=
  Iff.rfl

/-- `TauCeti.WildInertialParameter.wildEnhancementKernel` contains all central elements of `L` in
the kernel of `π`. -/
theorem map_wildEnhancementKernel :
    ρ.wildEnhancementKernel.map ((Subgroup.subtype _).comp (Subgroup.subtype _)) =
      Subgroup.center L ⊓ π.ker := by
  refine Subgroup.map_comap_eq_self fun z hz ↦ ?_
  have hzC := MonoidHom.center_inf_ker_le_twistedCentralizer (ρ := ρ.toMonoidHom) hz
  exact ⟨⟨⟨z, hzC⟩, Subgroup.mem_center_iff.mpr fun y ↦
    Subtype.ext (by simpa using Subgroup.mem_center_iff.mp hz.1 y)⟩, rfl⟩

/-- For `L = H ⋊[α] W`, the elements of `TauCeti.WildInertialParameter.wildEnhancementKernel` are
the `(h, 1)` with `h` central in `H` and fixed by `W`. -/
theorem mem_wildEnhancementKernel_iff_exists_inl {H : Type*} [Group H] {α : W →* MulAut H}
    {ρ : WildInertialParameter (rightHom : H ⋊[α] W →* W) P.subtype}
    {z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer rightHom)} :
    z ∈ ρ.wildEnhancementKernel ↔ ∃ h ∈ Subgroup.center H, (∀ w, α w h = h) ∧
      inl h = ((z : ρ.toMonoidHom.twistedCentralizer rightHom) : H ⋊[α] W) := by
  rw [mem_wildEnhancementKernel]
  constructor
  · rintro ⟨hz, hz1⟩
    rw [rightHom_eq_right] at hz1
    have h := inl_left_of_right_eq_one hz1
    rw [← h, inl_mem_center_iff] at hz
    exact ⟨_, hz.1, hz.2, h⟩
  · rintro ⟨h, hh, hα, hz⟩
    rw [← hz]
    exact ⟨inl_mem_center_iff.mpr ⟨hh, hα⟩, rightHom_inl h⟩

/-- The **wild enhancement group** `S_ρ` of a wild inertial parameter `ρ`: the quotient of the
centre of the twisted centralizer of `ρ` by the central elements of `L` in the kernel of `π`. -/
abbrev WildEnhancementGroup : Type _ :=
  Subgroup.center (ρ.toMonoidHom.twistedCentralizer π) ⧸ ρ.wildEnhancementKernel

/-- If the twisted centralizer of `ρ` is all of `L` and `W` has trivial centre, then the wild
enhancement group of `ρ` is trivial. -/
theorem subsingleton_wildEnhancementGroup_of_twistedCentralizer_eq_top
    (h : ρ.toMonoidHom.twistedCentralizer π = ⊤) (hW : Subgroup.center W = ⊥) :
    Subsingleton ρ.WildEnhancementGroup := by
  rw [QuotientGroup.subsingleton_iff, eq_top_iff]
  refine fun z _ ↦ mem_wildEnhancementKernel.mpr ⟨Subgroup.mem_center_iff.mpr fun x ↦ ?_,
    MonoidHom.mem_ker.mp (ρ.coe_mem_ker_of_mem_center hW z.property)⟩
  simpa using
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨x, h ▸ Subgroup.mem_top x⟩)

/-- If `P` acts trivially on `H` and `W` has trivial centre, then the wild enhancement group of the
parameter `p ↦ (1, p)` of `H ⋊[α] W` is trivial. -/
theorem subsingleton_wildEnhancementGroup_ofSection_inr {H : Type*} [Group H] {α : W →* MulAut H}
    (hα : P ≤ α.ker) (hW : Subgroup.center W = ⊥) :
    Subsingleton (ofSection (π := (rightHom : H ⋊[α] W →* W)) (i := P.subtype) inr
      rightHom_comp_inr).WildEnhancementGroup :=
  subsingleton_wildEnhancementGroup_of_twistedCentralizer_eq_top _
    (by rw [toMonoidHom_ofSection, MonoidHom.twistedCentralizer_inr_comp_subtype_eq_top hα]) hW

/-! ### Description by an extension of the parameter -/

section Extension

variable {φ : W →* L} (hφ : π.comp φ = MonoidHom.id W) (hρ : φ.comp P.subtype = ρ.toMonoidHom)
  (hW : Subgroup.center W = ⊥)

/-- If `W` has trivial centre and `φ` is a section of `π` extending `ρ`, then the centre of the
twisted centralizer of `ρ` is the part of the centre of `C(ρ)` fixed by conjugation by `φ`. The
isomorphism is the identity on elements of `L`. -/
noncomputable def centerMulEquiv :
    Subgroup.center (ρ.toMonoidHom.twistedCentralizer π) ≃*
      ↥((Subgroup.center ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)).map
        (Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker).subtype ⊓
          Subgroup.centralizer (Set.range φ)) :=
  (Subgroup.centerEquivOfMapSubtypeEq (ρ.map_center_twistedCentralizer hφ hρ hW)).symm

@[simp]
theorem coe_centerMulEquiv_apply (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    (ρ.centerMulEquiv hφ hρ hW z : L) = (z : ρ.toMonoidHom.twistedCentralizer π) :=
  Subgroup.coe_centerEquivOfMapSubtypeEq_symm _ z

@[simp]
theorem coe_centerMulEquiv_symm_apply
    (z : ↥((Subgroup.center ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)).map
      (Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker).subtype ⊓
        Subgroup.centralizer (Set.range φ))) :
    (((ρ.centerMulEquiv hφ hρ hW).symm z : ρ.toMonoidHom.twistedCentralizer π) : L) = z := by
  rw [centerMulEquiv, MulEquiv.symm_symm, Subgroup.coe_centerEquivOfMapSubtypeEq]

/-- If `W` has trivial centre and `φ` is a section of `π` extending `ρ`, then the wild enhancement
group of `ρ` is `Z(C(ρ))^{φ(W)} / (Z(L) ∩ ker π)`. -/
noncomputable def wildEnhancementGroupMulEquiv :
    ρ.WildEnhancementGroup ≃*
      ↥((Subgroup.center ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)).map
        (Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker).subtype ⊓
          Subgroup.centralizer (Set.range φ)) ⧸
        (Subgroup.center L ⊓ π.ker).subgroupOf _ :=
  QuotientGroup.congr _ _ (ρ.centerMulEquiv hφ hρ hW) <|
    Subgroup.map_equiv_eq_of_forall_mem_iff _ fun z ↦ by
      rw [mem_wildEnhancementKernel, Subgroup.mem_subgroupOf, coe_centerMulEquiv_apply,
        Subgroup.mem_inf, MonoidHom.mem_ker]

@[simp]
theorem wildEnhancementGroupMulEquiv_mk
    (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    ρ.wildEnhancementGroupMulEquiv hφ hρ hW (z : ρ.WildEnhancementGroup) =
      (ρ.centerMulEquiv hφ hρ hW z : _ ⧸ (Subgroup.center L ⊓ π.ker).subgroupOf _) :=
  (rfl)

@[simp]
theorem wildEnhancementGroupMulEquiv_symm_mk
    (z : ↥((Subgroup.center ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)).map
      (Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker).subtype ⊓
        Subgroup.centralizer (Set.range φ))) :
    (ρ.wildEnhancementGroupMulEquiv hφ hρ hW).symm (z : _ ⧸ _) =
      ((ρ.centerMulEquiv hφ hρ hW).symm z : ρ.WildEnhancementGroup) := by
  rw [MulEquiv.symm_apply_eq, wildEnhancementGroupMulEquiv_mk, MulEquiv.apply_symm_apply]

end Extension

/-! ### Conjugation -/

variable {ρ} {ρ' ρ'' : WildInertialParameter π P.subtype}

/-- If `x • ρ = ρ'`, conjugation by `x` as an isomorphism from the centre of the twisted centralizer
of `ρ` to that of `ρ'`. -/
def centerConj (x : π.ker) (h : x • ρ = ρ') :
    Subgroup.center (ρ.toMonoidHom.twistedCentralizer π) ≃*
      Subgroup.center (ρ'.toMonoidHom.twistedCentralizer π) :=
  Subgroup.centerCongr (Subgroup.congrOfMapEq (MulAut.conj (x : L)) (map_conj_twistedCentralizer h))

@[simp]
theorem coe_centerConj_apply (x : π.ker) (h : x • ρ = ρ')
    (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    ((centerConj x h z : ρ'.toMonoidHom.twistedCentralizer π) : L) =
      x * (z : ρ.toMonoidHom.twistedCentralizer π) * (x : L)⁻¹ :=
  (congrArg Subtype.val (Subgroup.centerCongr_apply_coe _ z)).trans
    ((Subgroup.coe_congrOfMapEq_apply _ _ _).trans (MulAut.conj_apply _ _))

/-- An element `x` with `x • ρ = ρ` lies in the twisted centralizer of `ρ`, so conjugation by `x`
is trivial on the centre of the twisted centralizer. -/
@[simp]
theorem centerConj_self (x : π.ker) (h : x • ρ = ρ) : centerConj x h = MulEquiv.refl _ := by
  ext z
  have hz := Subgroup.mem_center_iff.mp z.property
    ⟨x, smul_eq_self_iff_mem_twistedCentralizer.mp h⟩
  rw [coe_centerConj_apply, MulEquiv.refl_apply, mul_inv_eq_iff_eq_mul]
  simpa using congrArg Subtype.val hz

theorem centerConj_trans (x y : π.ker) (h : x • ρ = ρ') (h' : y • ρ' = ρ'') :
    (centerConj x h).trans (centerConj y h') =
      centerConj (y * x) (by rw [mul_smul, h, h']) := by
  ext z
  simp [mul_assoc]

theorem centerConj_symm (x : π.ker) (h : x • ρ = ρ') :
    (centerConj x h).symm = centerConj x⁻¹ (by rw [← h, inv_smul_smul]) :=
  MulEquiv.ext fun z ↦ (centerConj x h).injective <| by
    ext
    simp [mul_assoc]

@[simp]
theorem coe_centerConj_symm_apply (x : π.ker) (h : x • ρ = ρ')
    (z : Subgroup.center (ρ'.toMonoidHom.twistedCentralizer π)) :
    (((centerConj x h).symm z : ρ.toMonoidHom.twistedCentralizer π) : L) =
      (x : L)⁻¹ * (z : ρ'.toMonoidHom.twistedCentralizer π) * x := by
  simp [centerConj_symm]

/-- The isomorphism between the centres of the twisted centralizers of two conjugate parameters does
not depend on the conjugating element. -/
theorem centerConj_eq (x y : π.ker) (h : x • ρ = ρ') (h' : y • ρ = ρ') :
    centerConj x h = centerConj y h' := by
  have hs : (y⁻¹ * x) • ρ = ρ := by rw [mul_smul, h, ← h', inv_smul_smul]
  ext z
  have ht := DFunLike.congr_fun (centerConj_trans (y⁻¹ * x) y hs h') z
  rw [MulEquiv.trans_apply, centerConj_self, MulEquiv.refl_apply] at ht
  simp only [ht, mul_inv_cancel_left]

/-- Conjugation by the kernel of `π` fixes the central elements of `L`, so it preserves
`TauCeti.WildInertialParameter.wildEnhancementKernel`. -/
theorem map_centerConj_wildEnhancementKernel (x : π.ker) (h : x • ρ = ρ') :
    ρ.wildEnhancementKernel.map (centerConj x h : _ →* _) = ρ'.wildEnhancementKernel := by
  refine Subgroup.map_equiv_eq_of_forall_mem_iff _ fun z ↦ ?_
  rw [mem_wildEnhancementKernel, mem_wildEnhancementKernel, coe_centerConj_apply,
    ← MulAut.conj_apply]
  refine and_congr (MulEquivClass.apply_mem_center_iff _) ?_
  simp [MonoidHom.mem_ker.mp x.property]

/-- If `x • ρ = ρ'`, conjugation by `x` as an isomorphism of wild enhancement groups. It does not
depend on `x` (`TauCeti.WildInertialParameter.wildEnhancementGroupConj_eq`). -/
def wildEnhancementGroupConj (x : π.ker) (h : x • ρ = ρ') :
    ρ.WildEnhancementGroup ≃* ρ'.WildEnhancementGroup :=
  QuotientGroup.congr _ _ (centerConj x h) (map_centerConj_wildEnhancementKernel x h)

@[simp]
theorem wildEnhancementGroupConj_mk (x : π.ker) (h : x • ρ = ρ')
    (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    wildEnhancementGroupConj x h (z : ρ.WildEnhancementGroup) =
      (centerConj x h z : ρ'.WildEnhancementGroup) :=
  (rfl)

@[simp]
theorem wildEnhancementGroupConj_symm_mk (x : π.ker) (h : x • ρ = ρ')
    (z : Subgroup.center (ρ'.toMonoidHom.twistedCentralizer π)) :
    (wildEnhancementGroupConj x h).symm (z : ρ'.WildEnhancementGroup) =
      ((centerConj x h).symm z : ρ.WildEnhancementGroup) := by
  rw [MulEquiv.symm_apply_eq, wildEnhancementGroupConj_mk, MulEquiv.apply_symm_apply]

/-- Conjugation by an element `x` with `x • ρ = ρ` is trivial on the wild enhancement group. -/
@[simp]
theorem wildEnhancementGroupConj_self (x : π.ker) (h : x • ρ = ρ) :
    wildEnhancementGroupConj x h = MulEquiv.refl ρ.WildEnhancementGroup := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp

theorem wildEnhancementGroupConj_trans (x y : π.ker) (h : x • ρ = ρ') (h' : y • ρ' = ρ'') :
    (wildEnhancementGroupConj x h).trans (wildEnhancementGroupConj y h') =
      wildEnhancementGroupConj (y * x) (by rw [mul_smul, h, h']) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp [← centerConj_trans x y h h']

theorem wildEnhancementGroupConj_symm (x : π.ker) (h : x • ρ = ρ') :
    (wildEnhancementGroupConj x h).symm =
      wildEnhancementGroupConj x⁻¹ (by rw [← h, inv_smul_smul]) := by
  simp only [wildEnhancementGroupConj, QuotientGroup.congr_symm, centerConj_symm]

/-- The isomorphism of the wild enhancement groups of two conjugate parameters does not depend on
the conjugating element. -/
theorem wildEnhancementGroupConj_eq (x y : π.ker) (h : x • ρ = ρ') (h' : y • ρ = ρ') :
    wildEnhancementGroupConj x h = wildEnhancementGroupConj y h' := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp [centerConj_eq x y h h']

end TauCeti.WildInertialParameter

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

* `TauCeti.WildInertialParameter.dualCenter`: the subgroup `Z(L) ∩ ker π` of `Z(C_L(ρ))`.
* `TauCeti.WildInertialParameter.EnhancementGroup`: the wild enhancement group `S_ρ`.
* `TauCeti.WildInertialParameter.centerMulEquiv`: `Z(C_L(ρ))` is the part of `Z(C(ρ))` fixed by an
  extension `φ` of `ρ`.
* `TauCeti.WildInertialParameter.enhancementGroupMulEquiv`: the resulting description of `S_ρ`.
* `TauCeti.WildInertialParameter.enhancementGroupConj`: the isomorphism `S_ρ ≃* S_ρ'` given by
  conjugation by `x` when `x • ρ = ρ'`.

## Main results

* `TauCeti.WildInertialParameter.mem_dualCenter_iff_exists_inl`: for a semidirect product, the
  elements of `dualCenter` are the invariant central elements of the normal factor.
* `TauCeti.WildInertialParameter.subsingleton_enhancementGroup_ofSection_inr`: if `P` acts trivially
  on `H`, the wild enhancement group of `p ↦ (1, p)` is trivial.
* `TauCeti.WildInertialParameter.enhancementGroupConj_eq`: the isomorphism `S_ρ ≃* S_ρ'` does not
  depend on the conjugating element.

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

/-- If `W` has trivial centre, the centre of the twisted centralizer of `ρ` lies in the kernel of
`π`. -/
theorem apply_eq_one_of_mem_center (hW : Subgroup.center W = ⊥)
    (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    π (z : ρ.toMonoidHom.twistedCentralizer π) = 1 := by
  rw [← ρ.twistedCentralizerExtension_rightHom_apply]
  exact ρ.twistedCentralizerExtension.rightHom.center_le_ker
    ρ.twistedCentralizerExtension.rightHom_surjective hW z.property

/-- The central elements of `L` in the kernel of `π`, as a subgroup of the centre of the twisted
centralizer of `ρ`. For `L = G^∨ ⋊ W_F` this is the group `Z(G^∨)^{W_F}`, embedded by `z ↦ (z, 1)`
(`TauCeti.WildInertialParameter.mem_dualCenter_iff_exists_inl`). -/
def dualCenter : Subgroup (Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :=
  (Subgroup.center L ⊓ π.ker).comap ((Subgroup.subtype _).comp (Subgroup.subtype _))

variable {ρ} in
@[simp]
theorem mem_dualCenter {z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)} :
    z ∈ ρ.dualCenter ↔ ((z : ρ.toMonoidHom.twistedCentralizer π) : L) ∈ Subgroup.center L ∧
      π (z : ρ.toMonoidHom.twistedCentralizer π) = 1 :=
  Iff.rfl

/-- The central elements of `L` in the kernel of `π` lie in the twisted centralizer of `ρ`. -/
theorem center_inf_ker_le_twistedCentralizer :
    Subgroup.center L ⊓ π.ker ≤ ρ.toMonoidHom.twistedCentralizer π :=
  (inf_le_inf_right _ (Subgroup.center_le_centralizer _)).trans
    MonoidHom.centralizer_inf_ker_le_twistedCentralizer

/-- `TauCeti.WildInertialParameter.dualCenter` contains all central elements of `L` in the kernel
of `π`. -/
theorem map_dualCenter :
    ρ.dualCenter.map ((Subgroup.subtype _).comp (Subgroup.subtype _)) =
      Subgroup.center L ⊓ π.ker := by
  refine Subgroup.map_comap_eq_self fun z hz ↦ ?_
  have hzC := ρ.center_inf_ker_le_twistedCentralizer hz
  exact ⟨⟨⟨z, hzC⟩, Subgroup.mem_center_iff.mpr fun y ↦
    Subtype.ext (Subgroup.mem_center_iff.mp hz.1 y)⟩, rfl⟩

/-- For `L = H ⋊[α] W`, the elements of `TauCeti.WildInertialParameter.dualCenter` are the `(h, 1)`
with `h` central in `H` and fixed by `W`. -/
theorem mem_dualCenter_iff_exists_inl {H : Type*} [Group H] {α : W →* MulAut H}
    {ρ : WildInertialParameter (rightHom : H ⋊[α] W →* W) P.subtype}
    {z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer rightHom)} :
    z ∈ ρ.dualCenter ↔ ∃ h ∈ Subgroup.center H, (∀ w, α w h = h) ∧
      inl h = ((z : ρ.toMonoidHom.twistedCentralizer rightHom) : H ⋊[α] W) := by
  rw [mem_dualCenter]
  constructor
  · rintro ⟨hz, hz1⟩
    have h := inl_left_of_right_eq_one hz1
    rw [← h, inl_mem_center_iff] at hz
    exact ⟨_, hz.1, hz.2, h⟩
  · rintro ⟨h, hh, hα, hz⟩
    rw [← hz]
    exact ⟨inl_mem_center_iff.mpr ⟨hh, hα⟩, rightHom_inl h⟩

/-- The **wild enhancement group** `S_ρ` of a wild inertial parameter `ρ`: the quotient of the
centre of the twisted centralizer of `ρ` by the central elements of `L` in the kernel of `π`. -/
abbrev EnhancementGroup : Type _ :=
  Subgroup.center (ρ.toMonoidHom.twistedCentralizer π) ⧸ ρ.dualCenter

/-- If the twisted centralizer of `ρ` is all of `L` and `W` has trivial centre, then the wild
enhancement group of `ρ` is trivial. -/
theorem subsingleton_enhancementGroup_of_twistedCentralizer_eq_top
    (h : ρ.toMonoidHom.twistedCentralizer π = ⊤) (hW : Subgroup.center W = ⊥) :
    Subsingleton ρ.EnhancementGroup := by
  rw [QuotientGroup.subsingleton_iff, eq_top_iff]
  exact fun z _ ↦ mem_dualCenter.mpr ⟨Subgroup.mem_center_iff.mpr fun x ↦
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨x, h ▸ Subgroup.mem_top x⟩),
      ρ.apply_eq_one_of_mem_center hW z⟩

/-- If `P` acts trivially on `H` and `W` has trivial centre, then the wild enhancement group of the
parameter `p ↦ (1, p)` of `H ⋊[α] W` is trivial. -/
theorem subsingleton_enhancementGroup_ofSection_inr {H : Type*} [Group H] {α : W →* MulAut H}
    (hα : P ≤ α.ker) (hW : Subgroup.center W = ⊥) :
    Subsingleton (ofSection (π := (rightHom : H ⋊[α] W →* W)) (i := P.subtype) inr
      rightHom_comp_inr).EnhancementGroup :=
  subsingleton_enhancementGroup_of_twistedCentralizer_eq_top _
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
  (Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).trans
    (MulEquiv.subgroupCongr (ρ.map_center_twistedCentralizer hφ hρ hW))

@[simp]
theorem coe_centerMulEquiv_apply (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    (ρ.centerMulEquiv hφ hρ hW z : L) = (z : ρ.toMonoidHom.twistedCentralizer π) := by
  simp [centerMulEquiv]

@[simp]
theorem coe_centerMulEquiv_symm_apply
    (z : ↥((Subgroup.center ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)).map
      (Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker).subtype ⊓
        Subgroup.centralizer (Set.range φ))) :
    (((ρ.centerMulEquiv hφ hρ hW).symm z : ρ.toMonoidHom.twistedCentralizer π) : L) = z := by
  rw [← ρ.coe_centerMulEquiv_apply hφ hρ hW, MulEquiv.apply_symm_apply]

/-- If `W` has trivial centre and `φ` is a section of `π` extending `ρ`, then the wild enhancement
group of `ρ` is `Z(C(ρ))^{φ(W)} / (Z(L) ∩ ker π)`. -/
noncomputable def enhancementGroupMulEquiv :
    ρ.EnhancementGroup ≃*
      ↥((Subgroup.center ↥(Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker)).map
        (Subgroup.centralizer (Set.range ρ.toMonoidHom) ⊓ π.ker).subtype ⊓
          Subgroup.centralizer (Set.range φ)) ⧸
        (Subgroup.center L ⊓ π.ker).subgroupOf _ :=
  QuotientGroup.congr _ _ (ρ.centerMulEquiv hφ hρ hW) <|
    Subgroup.map_equiv_eq_of_forall_mem_iff _ fun z ↦ by
      rw [mem_dualCenter, Subgroup.mem_subgroupOf, coe_centerMulEquiv_apply, Subgroup.mem_inf,
        MonoidHom.mem_ker]

@[simp]
theorem enhancementGroupMulEquiv_mk
    (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    ρ.enhancementGroupMulEquiv hφ hρ hW (z : ρ.EnhancementGroup) =
      (ρ.centerMulEquiv hφ hρ hW z : _ ⧸ (Subgroup.center L ⊓ π.ker).subgroupOf _) :=
  (rfl)

end Extension

/-! ### Conjugation -/

variable {ρ} {ρ' ρ'' : WildInertialParameter π P.subtype}

/-- If `x • ρ = ρ'`, conjugation by `x` maps the twisted centralizer of `ρ` onto that of `ρ'`. -/
theorem map_conj_twistedCentralizer {x : π.ker} (h : x • ρ = ρ') :
    (ρ.toMonoidHom.twistedCentralizer π).map (MulAut.conj (x : L)).toMonoidHom =
      ρ'.toMonoidHom.twistedCentralizer π := by
  rw [← h, toMonoidHom_smul, MonoidHom.twistedCentralizer_conj_comp x.property]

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
    (Subgroup.coe_congrOfMapEq_apply _ _ _)

/-- An element `x` of the kernel of `π` satisfies `x • ρ = ρ` exactly when it lies in the twisted
centralizer of `ρ`. -/
theorem smul_eq_self_iff_mem_twistedCentralizer {x : π.ker} :
    x • ρ = ρ ↔ (x : L) ∈ ρ.toMonoidHom.twistedCentralizer π := by
  simp [MonoidHom.mem_twistedCentralizer, MonoidHom.mem_ker.mp x.property,
    WildInertialParameter.ext_iff]

/-- An element `x` with `x • ρ = ρ` lies in the twisted centralizer of `ρ`, so conjugation by `x`
is trivial on the centre of the twisted centralizer. -/
@[simp]
theorem centerConj_self (x : π.ker) (h : x • ρ = ρ) : centerConj x h = MulEquiv.refl _ := by
  ext z
  have hz := Subgroup.mem_center_iff.mp z.property
    ⟨x, smul_eq_self_iff_mem_twistedCentralizer.mp h⟩
  rw [coe_centerConj_apply, MulEquiv.refl_apply, mul_inv_eq_iff_eq_mul]
  exact congrArg Subtype.val hz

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
`TauCeti.WildInertialParameter.dualCenter`. -/
theorem map_centerConj_dualCenter (x : π.ker) (h : x • ρ = ρ') :
    ρ.dualCenter.map (centerConj x h : _ →* _) = ρ'.dualCenter := by
  refine Subgroup.map_equiv_eq_of_forall_mem_iff _ fun z ↦ ?_
  rw [mem_dualCenter, mem_dualCenter, coe_centerConj_apply, ← MulAut.conj_apply]
  refine and_congr (MulEquivClass.apply_mem_center_iff _) ?_
  simp [MonoidHom.mem_ker.mp x.property]

/-- If `x • ρ = ρ'`, conjugation by `x` as an isomorphism of wild enhancement groups. It does not
depend on `x` (`TauCeti.WildInertialParameter.enhancementGroupConj_eq`). -/
def enhancementGroupConj (x : π.ker) (h : x • ρ = ρ') :
    ρ.EnhancementGroup ≃* ρ'.EnhancementGroup :=
  QuotientGroup.congr _ _ (centerConj x h) (map_centerConj_dualCenter x h)

@[simp]
theorem enhancementGroupConj_mk (x : π.ker) (h : x • ρ = ρ')
    (z : Subgroup.center (ρ.toMonoidHom.twistedCentralizer π)) :
    enhancementGroupConj x h (z : ρ.EnhancementGroup) = (centerConj x h z : ρ'.EnhancementGroup) :=
  (rfl)

/-- Conjugation by an element `x` with `x • ρ = ρ` is trivial on the wild enhancement group. -/
@[simp]
theorem enhancementGroupConj_self (x : π.ker) (h : x • ρ = ρ) :
    enhancementGroupConj x h = MulEquiv.refl ρ.EnhancementGroup := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp

theorem enhancementGroupConj_trans (x y : π.ker) (h : x • ρ = ρ') (h' : y • ρ' = ρ'') :
    (enhancementGroupConj x h).trans (enhancementGroupConj y h') =
      enhancementGroupConj (y * x) (by rw [mul_smul, h, h']) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp [← centerConj_trans x y h h']

theorem enhancementGroupConj_symm (x : π.ker) (h : x • ρ = ρ') :
    (enhancementGroupConj x h).symm = enhancementGroupConj x⁻¹ (by rw [← h, inv_smul_smul]) := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => rw [MulEquiv.symm_apply_eq]; simp [← centerConj_symm x h]

/-- The isomorphism of the wild enhancement groups of two conjugate parameters does not depend on
the conjugating element. -/
theorem enhancementGroupConj_eq (x y : π.ker) (h : x • ρ = ρ') (h' : y • ρ = ρ') :
    enhancementGroupConj x h = enhancementGroupConj y h' := by
  ext z
  induction z using QuotientGroup.induction_on with
  | H z => simp [centerConj_eq x y h h']

end TauCeti.WildInertialParameter

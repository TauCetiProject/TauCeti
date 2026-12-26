/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Conjugation

/-!
# The finite Weyl group inside the extended affine Weyl group

The Weyl group `W` of a root pairing `P` is defined by its action on the weights. It also acts on
the coweight space `N`, by the contragredient action, and this embeds it in the extended affine Weyl
group `W_ext` of affine automorphisms of `N` (`RootPairing.weylGroupToExtendedAffine`). The image is
the stabilizer of the origin (`RootPairing.mem_range_weylGroupToExtendedAffine_iff`), and the
embedding is equivariant for the conjugation actions of the automorphisms of `P` preserving a base
(`RootPairing.weylGroupToExtendedAffine_conjWeylGroup`).

Conversely the linear part of an element of `W_ext` is the action of a unique element of `W`, its
finite part. This is a homomorphism `W_ext →* W` (`RootPairing.extendedAffineWeylGroupToWeylGroup`),
a retraction of the embedding, and it is equivariant for the same automorphisms.

For a root datum, a root pairing over `ℤ`, the extended affine Weyl group is `N ⋊ W`. Every element
is uniquely a product `w tₓ` with `w ∈ W` and `tₓ` the translation by a cocharacter `x`
(`RootPairing.exists_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq` and
`RootPairing.weylGroupToExtendedAffine_mul_cocharacterTranslation_inj`), and `w tₓ = t_{w x} w`.

## Main definitions

* `RootPairing.weylGroupToExtendedAffine`: the embedding `W →* W_ext`.
* `RootPairing.extendedAffineWeylGroupToWeylGroup`: the projection `W_ext →* W` to the finite part.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §2.1 and §2.3.
-/

public section

open Function Set

namespace RootPairing

section

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- **The embedding of the Weyl group in the extended affine Weyl group**: the element `w` acts on
the coweight space by the contragredient `w.coweightEquiv.symm` of its action on the weights. -/
noncomputable def weylGroupToExtendedAffine : P.weylGroup →* P.extendedAffineWeylGroup :=
  (P.coweightAffineHom.comp P.weylGroup.subtype).codRestrict _ fun w ↦
    P.mem_extendedAffineWeylGroup_iff.mpr ⟨P.mem_closure_range_coreflection_iff.mpr
      ⟨w, w.property, (P.linear_coweightAffineHom w).symm⟩, by simp⟩

/-- The underlying affine automorphism is the action of `w` on the coweight space. -/
@[simp]
theorem coe_weylGroupToExtendedAffine (w : P.weylGroup) :
    (P.weylGroupToExtendedAffine w : N ≃ᵃ[R] N) = P.coweightAffineHom w :=
  (rfl)

/-- The Weyl group embeds in the extended affine Weyl group. -/
theorem weylGroupToExtendedAffine_injective : Injective P.weylGroupToExtendedAffine :=
  fun _ _ h ↦ Subtype.val_injective <| P.coweightAffineHom_injective <| by
    simpa only [coe_weylGroupToExtendedAffine] using congr(($h).val)

variable {P} in
/-- **The Weyl group is the stabilizer of the origin** in the extended affine Weyl group. -/
theorem mem_range_weylGroupToExtendedAffine_iff {f : P.extendedAffineWeylGroup} :
    f ∈ P.weylGroupToExtendedAffine.range ↔ f.val 0 = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    simp
  · obtain ⟨w, hw, hwf⟩ := P.mem_closure_range_coreflection_iff.mp
      (P.mem_extendedAffineWeylGroup_iff.mp f.property).1
    refine ⟨⟨w, hw⟩, Subtype.ext <| AffineEquiv.ext fun x ↦ ?_⟩
    rw [f.val.apply_eq_linear_add x, h, ← hwf]
    simp

/-- **The embedding is equivariant for the based automorphisms**, which act on both groups by
conjugation. -/
theorem weylGroupToExtendedAffine_conjWeylGroup {b : P.Base} (δ : b.basedAut) (w : P.weylGroup) :
    P.weylGroupToExtendedAffine (b.conjWeylGroup δ w) =
      P.conjExtendedAffineWeylGroup δ (P.weylGroupToExtendedAffine w) :=
  Subtype.ext <| by
    simp only [coe_weylGroupToExtendedAffine, coe_conjExtendedAffineWeylGroup_apply,
      Base.coe_conjWeylGroup_apply, map_mul, map_inv]

/-- The action of the Weyl group on the coweight space, by linear automorphisms. -/
private noncomputable def weylGroupLinearHom : P.weylGroup →* N ≃ₗ[R] N :=
  AffineEquiv.linearHom.comp (P.coweightAffineHom.comp P.weylGroup.subtype)

private theorem weylGroupLinearHom_apply (w : P.weylGroup) :
    P.weylGroupLinearHom w = (w : P.Aut).coweightEquiv.symm := by
  simp [weylGroupLinearHom]

private theorem weylGroupLinearHom_injective : Injective P.weylGroupLinearHom := fun v w h ↦ by
  rw [weylGroupLinearHom_apply, weylGroupLinearHom_apply] at h
  exact P.weylGroupToExtendedAffine_injective (Subtype.ext <| AffineEquiv.ext fun x ↦ by simp [h])

/-- The linear parts of the elements of the extended affine Weyl group are the actions of the
elements of the Weyl group. -/
private theorem linearHom_mem_range_weylGroupLinearHom (f : P.extendedAffineWeylGroup) :
    AffineEquiv.linearHom.comp P.extendedAffineWeylGroup.subtype f ∈
      P.weylGroupLinearHom.range := by
  obtain ⟨w, hw, hwf⟩ := P.mem_closure_range_coreflection_iff.mp
    (P.mem_extendedAffineWeylGroup_iff.mp f.property).1
  exact MonoidHom.mem_range.mpr ⟨⟨w, hw⟩, by simp [weylGroupLinearHom_apply, hwf]⟩

/-- **The finite part** of an element of the extended affine Weyl group: the element of the Weyl
group which acts on the coweight space by its linear part. This is a retraction of the embedding
of the Weyl group (`RootPairing.extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine`). -/
noncomputable def extendedAffineWeylGroupToWeylGroup : P.extendedAffineWeylGroup →* P.weylGroup :=
  (MonoidHom.ofInjective P.weylGroupLinearHom_injective).symm.toMonoidHom.comp
    ((AffineEquiv.linearHom.comp P.extendedAffineWeylGroup.subtype).codRestrict _
      P.linearHom_mem_range_weylGroupLinearHom)

/-- The finite part of `f` acts on the coweight space by the linear part of `f`. -/
@[simp]
theorem coweightEquiv_symm_extendedAffineWeylGroupToWeylGroup (f : P.extendedAffineWeylGroup) :
    (P.extendedAffineWeylGroupToWeylGroup f : P.Aut).coweightEquiv.symm = f.val.linear := by
  rw [← weylGroupLinearHom_apply]
  simp [extendedAffineWeylGroupToWeylGroup]

/-- An element `w` of the Weyl group is the finite part of `f` exactly when `w` acts on the
coweight space by the linear part of `f`. -/
theorem extendedAffineWeylGroupToWeylGroup_eq_iff {f : P.extendedAffineWeylGroup}
    {w : P.weylGroup} :
    P.extendedAffineWeylGroupToWeylGroup f = w ↔
      (w : P.Aut).coweightEquiv.symm = f.val.linear := by
  refine ⟨fun h ↦ h ▸ P.coweightEquiv_symm_extendedAffineWeylGroupToWeylGroup f, fun h ↦ ?_⟩
  refine P.weylGroupToExtendedAffine_injective (Subtype.ext <| AffineEquiv.ext fun x ↦ ?_)
  simp [h]

/-- The finite part of `f` is trivial exactly when `f` is a translation, that is when its linear
part is the identity. -/
theorem extendedAffineWeylGroupToWeylGroup_eq_one_iff {f : P.extendedAffineWeylGroup} :
    P.extendedAffineWeylGroupToWeylGroup f = 1 ↔ f.val.linear = LinearEquiv.refl R N := by
  rw [extendedAffineWeylGroupToWeylGroup_eq_iff, Subgroup.coe_one, ← linear_coweightAffineHom,
    map_one, AffineEquiv.one_def, AffineEquiv.linear_refl, eq_comm]

/-- The Weyl group is a retract of the extended affine Weyl group. -/
@[simp]
theorem extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine (w : P.weylGroup) :
    P.extendedAffineWeylGroupToWeylGroup (P.weylGroupToExtendedAffine w) = w := by
  simp [extendedAffineWeylGroupToWeylGroup_eq_iff]

/-- The projection to the Weyl group is surjective. -/
theorem extendedAffineWeylGroupToWeylGroup_surjective :
    Surjective P.extendedAffineWeylGroupToWeylGroup :=
  RightInverse.surjective P.extendedAffineWeylGroupToWeylGroup_weylGroupToExtendedAffine

/-- The projection to the Weyl group is equivariant for the based automorphisms, which act on both
groups by conjugation. -/
theorem extendedAffineWeylGroupToWeylGroup_conjExtendedAffineWeylGroup {b : P.Base}
    (δ : b.basedAut) (f : P.extendedAffineWeylGroup) :
    P.extendedAffineWeylGroupToWeylGroup (P.conjExtendedAffineWeylGroup δ f) =
      b.conjWeylGroup δ (P.extendedAffineWeylGroupToWeylGroup f) := by
  rw [extendedAffineWeylGroupToWeylGroup_eq_iff, ← linear_coweightAffineHom]
  simp only [Base.coe_conjWeylGroup_apply, coe_conjExtendedAffineWeylGroup_apply, map_mul, map_inv,
    AffineEquiv.linear_mul, linear_coweightAffineHom,
    coweightEquiv_symm_extendedAffineWeylGroupToWeylGroup]

/-- The root functional `αⱼ` composed with the linear part of `f` is `α_{w⁻¹ j}`, for the finite
part `w` of `f`. -/
theorem root'_linear_extendedAffineWeylGroup (f : P.extendedAffineWeylGroup) (j : ι) (x : N) :
    P.root' j (f.val.linear x) =
      P.root' ((P.weylGroupToPerm (P.extendedAffineWeylGroupToWeylGroup f)).symm j) x := by
  rw [← coweightEquiv_symm_extendedAffineWeylGroupToWeylGroup,
    Equiv.root'_coweightEquiv_symm_apply]
  simp

end

/-! ### Root data -/

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

/-- The finite part of a translation is trivial. -/
@[simp]
theorem extendedAffineWeylGroupToWeylGroup_cocharacterTranslation (x : Multiplicative N) :
    P.extendedAffineWeylGroupToWeylGroup (P.cocharacterTranslation x) = 1 :=
  P.extendedAffineWeylGroupToWeylGroup_eq_one_iff.mpr (P.linear_cocharacterTranslation x)

/-- **The commutation rule** `w tₓ = t_{w x} w`. -/
theorem weylGroupToExtendedAffine_mul_cocharacterTranslation (w : P.weylGroup) (x : N) :
    P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd x) =
      P.cocharacterTranslation (.ofAdd ((w : P.Aut).coweightEquiv.symm x)) *
        P.weylGroupToExtendedAffine w := by
  rw [← mul_inv_eq_iff_eq_mul, mul_cocharacterTranslation_mul_inv, coe_weylGroupToExtendedAffine,
    linear_coweightAffineHom]

/-- Every element of `N ⋊ W` is a product `w tₓ`. -/
theorem exists_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq
    (f : P.extendedAffineWeylGroup) :
    ∃ (w : P.weylGroup) (x : N),
      P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd x) = f := by
  -- Moving `f⁻¹ 0` to the origin turns `f` into an element of `W`.
  obtain ⟨w, hw⟩ := mem_range_weylGroupToExtendedAffine_iff
    (f := f * P.cocharacterTranslation (.ofAdd (f⁻¹.val 0))) |>.mpr (by simp [AffineEquiv.inv_def])
  exact ⟨w, -(f⁻¹.val 0), by rw [hw, ofAdd_neg, map_inv, mul_inv_cancel_right]⟩

/-- **The factors of a product `w tₓ` are unique.** -/
@[simp]
theorem weylGroupToExtendedAffine_mul_cocharacterTranslation_inj {v w : P.weylGroup} {x y : N} :
    P.weylGroupToExtendedAffine v * P.cocharacterTranslation (.ofAdd x) =
      P.weylGroupToExtendedAffine w * P.cocharacterTranslation (.ofAdd y) ↔ v = w ∧ x = y := by
  refine ⟨fun h ↦ ?_, fun ⟨hv, hx⟩ ↦ hv ▸ hx ▸ rfl⟩
  obtain rfl : v = w := by
    refine P.weylGroupToExtendedAffine_injective (Subtype.ext <| AffineEquiv.ext fun z ↦ ?_)
    have hl := congr(AffineEquiv.linearHom (Subtype.val $h))
    simp only [Subgroup.coe_mul, map_mul] at hl
    simpa using congr($hl z)
  simpa using P.cocharacterTranslation_injective (mul_left_cancel h)

end RootPairing

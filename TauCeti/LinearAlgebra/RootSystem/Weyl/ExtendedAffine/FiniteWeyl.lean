/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Automorphism
public import TauCeti.LinearAlgebra.RootSystem.Weyl.BasedAut
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Basic

/-!
# The finite Weyl group inside the extended affine Weyl group

The Weyl group `W` of a root pairing `P` is defined by its action on the weights. It also acts on
the coweight space `N`, by the contragredient action, and this embeds it in the extended affine Weyl
group `W_ext` of affine automorphisms of `N` (`RootPairing.weylGroupToExtendedAffine`). The image is
the stabilizer of the origin (`RootPairing.mem_range_weylGroupToExtendedAffine_iff`), and an
automorphism of `P` preserving a base conjugates the image of `w` as it conjugates `w`
(`RootPairing.coe_weylGroupToExtendedAffine_conjWeylGroup`).

For a root datum, a root pairing over `ℤ`, the extended affine Weyl group is `N ⋊ W`. Every element
is uniquely a product `w tₓ` with `w ∈ W` and `tₓ` the translation by a cocharacter `x`
(`RootPairing.exists_weylGroupToExtendedAffine_mul_cocharacterTranslation_eq` and
`RootPairing.weylGroupToExtendedAffine_mul_cocharacterTranslation_inj`), and `w tₓ = t_{w x} w`.

## Main definitions

* `RootPairing.weylGroupToExtendedAffine`: the embedding `W →* W_ext`.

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

/-- The Weyl-group reflection in `αᵢ` acts by the coreflection in `αᵢ^∨`. -/
theorem coe_weylGroupToExtendedAffine_ofIdx (i : ι) :
    (P.weylGroupToExtendedAffine (weylGroup.ofIdx P i) : N ≃ᵃ[R] N) =
      (P.coreflection i).toAffineEquiv := by
  rw [coe_weylGroupToExtendedAffine, weylGroup.coe_ofIdx, coweightAffineHom_reflection]

/-- The Weyl group embeds in the extended affine Weyl group. -/
theorem weylGroupToExtendedAffine_injective : Injective P.weylGroupToExtendedAffine :=
  fun _ _ h ↦ Subtype.val_injective (P.coweightAffineHom_injective congr(($h).val))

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

/-- The embedding is equivariant for the based automorphisms: the image of `δ w δ⁻¹` is the
conjugate of the image of `w` by the action of `δ` on the coweight space. -/
theorem coe_weylGroupToExtendedAffine_conjWeylGroup {b : P.Base} (δ : b.basedAut)
    (w : P.weylGroup) :
    (P.weylGroupToExtendedAffine (b.conjWeylGroup δ w) : N ≃ᵃ[R] N) =
      P.coweightAffineHom δ * P.weylGroupToExtendedAffine w * (P.coweightAffineHom δ)⁻¹ := by
  simp only [coe_weylGroupToExtendedAffine, Base.coe_conjWeylGroup_apply, map_mul, map_inv]

end

/-! ### Root data -/

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}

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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.Algebra.Category.CommAlgCat.Away
import TauCeti.Algebra.Category.CommAlgCat.Basic
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Gluing principal localizations along a weakly regular pair

For a weakly regular sequence `[f, g]` on a commutative `R`-algebra `A`, morphisms of commutative
`R`-algebras into `A[1/f]` and `A[1/g]` that agree in `A[1/(f g)]` glue to a unique morphism into
`A`. This is the morphism form of the ring-level gluing theorem
`RingTheory.Sequence.IsWeaklyRegular.existsUnique_algebraMap_eq`.

## Main declarations

* `CommAlgCat.injective_principalLocalizationMap`: `A ⟶ A[1/f]` is injective when `f` is regular.
* `CommAlgCat.awayToAwayRight_toRingHom`, `CommAlgCat.awayToAwayLeft_toRingHom`: the overlap maps
  `A[1/f] ⟶ A[1/(f g)]` and `A[1/g] ⟶ A[1/(f g)]` are Mathlib's
  `IsLocalization.Away.awayToAwayRight` and `IsLocalization.Away.awayToAwayLeft`.
* `CommAlgCat.existsUnique_comp_principalLocalizationMap_eq_of_isWeaklyRegular`: the gluing.
-/

public section

open CategoryTheory

universe u

namespace CommAlgCat

variable {R : Type u} [CommRing R] {A : CommAlgCat.{u} R}

/-- The localization map `A ⟶ A[1/f]` is injective when `f` is a non-zero-divisor on `A`. -/
theorem injective_principalLocalizationMap {f : A} (hf : IsSMulRegular A f) :
    Function.Injective (principalLocalizationMap A f).hom := fun a b hab ↦ by
  rw [principalLocalizationMap_apply, principalLocalizationMap_apply, ← sub_eq_zero, ← map_sub,
    IsLocalization.map_eq_zero_iff (Submonoid.powers f)] at hab
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hab
  exact sub_eq_zero.1 ((hf.pow n).right_eq_zero_of_smul (by rwa [smul_eq_mul]))

/-- The overlap map `A[1/f] ⟶ A[1/(f g)]` is `IsLocalization.Away.awayToAwayRight`. -/
theorem awayToAwayRight_toRingHom (f g : A) :
    (awayToAwayRight f g).hom.toRingHom =
      IsLocalization.Away.awayToAwayRight f g (P := Localization.Away (f * g)) :=
  IsLocalization.ringHom_ext (Submonoid.powers f) <| RingHom.ext fun a ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayRight_eq]
    exact awayToAwayRight_algebraMap f g a

/-- The overlap map `A[1/g] ⟶ A[1/(f g)]` is `IsLocalization.Away.awayToAwayLeft`. -/
theorem awayToAwayLeft_toRingHom (f g : A) :
    (awayToAwayLeft g f).hom.toRingHom =
      IsLocalization.Away.awayToAwayLeft g f (P := Localization.Away (f * g)) :=
  IsLocalization.ringHom_ext (Submonoid.powers g) <| RingHom.ext fun a ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.awayToAwayLeft_eq]
    exact awayToAwayLeft_algebraMap g f a

/-- For a weakly regular sequence `[f, g]` on `A`, morphisms `α : C ⟶ A[1/f]` and
`β : C ⟶ A[1/g]` that agree in `A[1/(f g)]` glue to a unique morphism `γ : C ⟶ A`. -/
theorem existsUnique_comp_principalLocalizationMap_eq_of_isWeaklyRegular {f g : A}
    (hfg : RingTheory.Sequence.IsWeaklyRegular A [f, g]) {C : CommAlgCat.{u} R}
    (α : C ⟶ of R (Localization.Away f)) (β : C ⟶ of R (Localization.Away g))
    (hαβ : α ≫ awayToAwayRight f g = β ≫ awayToAwayLeft g f) :
    ∃! γ : C ⟶ A, γ ≫ principalLocalizationMap A f = α ∧ γ ≫ principalLocalizationMap A g = β := by
  have hinj := injective_principalLocalizationMap
    ((RingTheory.Sequence.isWeaklyRegular_cons_iff A f [g]).1 hfg).1
  -- Pointwise, `α c` and `β c` come from a unique element of `A`.
  have hglue (c : C) := hfg.existsUnique_algebraMap_eq (α c) (β c) (by
    rw [← awayToAwayRight_toRingHom, ← awayToAwayLeft_toRingHom]
    exact ConcreteCategory.congr_hom hαβ c)
  obtain ⟨γ, hγ⟩ := exists_comp_eq_of_injective _ hinj α fun c ↦
    have ⟨r, ⟨hr, _⟩, _⟩ := hglue c
    ⟨r, (principalLocalizationMap_apply A f r).trans hr⟩
  refine ⟨γ, ⟨hγ, ?_⟩, fun γ' h ↦ ?_⟩
  · ext c
    obtain ⟨r, ⟨hr, hr'⟩, -⟩ := hglue c
    have hγc : γ c = r := hinj (by
      rw [← ConcreteCategory.comp_apply, hγ, principalLocalizationMap_apply, hr])
    rw [ConcreteCategory.comp_apply, hγc, principalLocalizationMap_apply, hr']
  · ext c
    apply hinj
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h.1, hγ]

end CommAlgCat

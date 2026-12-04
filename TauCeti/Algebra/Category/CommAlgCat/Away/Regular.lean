/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.Algebra.Category.CommAlgCat.Away.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Gluing principal localizations along a weakly regular pair

For a weakly regular sequence `[f, g]` on a commutative `R`-algebra `A`, morphisms of commutative
`R`-algebras into `A[1/f]` and `A[1/g]` that agree in `A[1/(f g)]` glue to a unique morphism into
`A`. This is the morphism form of the ring-level gluing theorem
`RingTheory.Sequence.IsWeaklyRegular.existsUnique_algebraMap_eq`.

## Main declarations

* `TauCeti.CommAlgCat.injective_principalLocalizationMap`: `A ⟶ A[1/f]` is injective when `f` is
  regular.
* `TauCeti.CommAlgCat.existsUnique_comp_principalLocalizationMap_eq_of_isWeaklyRegular`: the
  gluing.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.CommAlgCat

open _root_.CommAlgCat

variable {R : Type u} [CommRing R] {A : CommAlgCat.{u} R}

/-- The localization map `A ⟶ A[1/f]` is injective when `f` is a non-zero-divisor on `A`. -/
theorem injective_principalLocalizationMap {f : A} (hf : IsSMulRegular A f) :
    Function.Injective (principalLocalizationMap A f).hom := fun a b hab ↦ by
  rw [principalLocalizationMap_apply, principalLocalizationMap_apply, ← sub_eq_zero, ← map_sub,
    IsLocalization.map_eq_zero_iff (Submonoid.powers f)] at hab
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := hab
  exact sub_eq_zero.1 ((hf.pow n).right_eq_zero_of_smul (by rwa [smul_eq_mul]))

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
  -- The values of `α` lie in the image of `A`, so `α` lifts through `A ⟶ A[1/f]`.
  obtain ⟨γ₀, hγ₀⟩ : α.hom ∈ Set.range fun x : C →ₐ[R] A ↦
      (principalLocalizationMap A f).hom.comp x := by
    rw [AlgHom.range_comp_left_of_injective _ hinj]
    exact fun c ↦ have ⟨r, ⟨hr, _⟩, _⟩ := hglue c
      ⟨r, (principalLocalizationMap_apply A f r).trans hr⟩
  let γ : C ⟶ A := ofHom γ₀
  have hγ : γ ≫ principalLocalizationMap A f = α :=
    hom_ext (by rw [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom]; exact hγ₀)
  refine ⟨γ, ⟨hγ, ?_⟩, fun γ' h ↦ ?_⟩
  · ext c
    obtain ⟨r, ⟨hr, hr'⟩, -⟩ := hglue c
    have hγc : γ c = r := hinj (by
      rw [← ConcreteCategory.comp_apply, hγ, principalLocalizationMap_apply, hr])
    rw [ConcreteCategory.comp_apply, hγc, principalLocalizationMap_apply, hr']
  · ext c
    apply hinj
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h.1, hγ]

end TauCeti.CommAlgCat

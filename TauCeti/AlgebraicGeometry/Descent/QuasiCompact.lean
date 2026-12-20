/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.MorphismProperty.Descent

import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# fpqc descent of quasi-compact and quasi-separated morphisms

Quasi-compactness and quasi-separatedness descend along surjective quasi-compact morphisms of
schemes, in particular along fpqc morphisms: if `p : S' ⟶ S` is surjective and quasi-compact and
the base change `X ×_S S' ⟶ S'` of `f : X ⟶ S` is quasi-compact (respectively quasi-separated),
then so is `f`. No flatness is needed. For quasi-compactness, the base change `X ×_S S' ⟶ X` is
surjective and its composite with `f` is quasi-compact, so `f` is quasi-compact
(`AlgebraicGeometry.QuasiCompact.of_comp_surjective`). Quasi-separatedness is quasi-compactness
of the diagonal, and Mathlib's diagonal descent instance in
`Mathlib.CategoryTheory.MorphismProperty.Descent` transfers the first statement to diagonals; it
is applied through `AlgebraicGeometry.descendsAlong_diagonal`, which states it for an explicit
property of morphisms of schemes, because instance search cannot apply it to `@QuasiCompact`.

Combined with Mathlib's descent of local finite type along fpqc morphisms
(`Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent`), this shows that being of finite type,
`@LocallyOfFiniteType ⊓ @QuasiCompact`, descends along fpqc morphisms
(`descendsAlong_locallyOfFiniteType_inf_quasiCompact_surjective_inf_flat_inf_quasiCompact`).

## References

* The Stacks Project, Lemma 35.23.1 (tag [02KQ](https://stacks.math.columbia.edu/tag/02KQ)), on
  quasi-compactness.
* The Stacks Project, Lemma 35.23.2 (tag [02KR](https://stacks.math.columbia.edu/tag/02KR)), on
  quasi-separatedness.
* The Stacks Project, Lemma 35.23.14 (tag [02KZ](https://stacks.math.columbia.edu/tag/02KZ)), on
  finite type.
-/

public section

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

universe u

/-- **Quasi-compactness descends along quasi-compact surjections.** If `p : S' ⟶ S` is surjective
and quasi-compact, and the base change along `p` of `f : X ⟶ S` is quasi-compact, then `f` is
quasi-compact. -/
instance QuasiCompact.descendsAlong_surjective_inf_quasiCompact :
    DescendsAlong @QuasiCompact.{u} (@Surjective ⊓ @QuasiCompact) where
  of_isPullback {_ _ _ _ fst snd f g} h hf hfst := by
    have : QuasiCompact f := hf.2
    have : QuasiCompact fst := hfst
    have : Surjective snd := MorphismProperty.of_isPullback h hf.1
    have : QuasiCompact (snd ≫ g) := h.w ▸ inferInstance
    exact .of_comp_surjective snd g

/-- **Diagonals descend.** If `P` descends along `Q`, then so does its diagonal. This is Mathlib's
diagonal descent instance from `Mathlib.CategoryTheory.MorphismProperty.Descent`, stated for
schemes with `P` and `Q` explicit. Instance search cannot apply that instance to a concrete
property such as `@QuasiCompact` or `@IsClosedImmersion`: their type
`{X Y : Scheme} → (X ⟶ Y) → Prop` is `MorphismProperty Scheme` only after unfolding
`MorphismProperty`, which it does not do when assigning the instance's argument `P`. -/
theorem descendsAlong_diagonal (P Q : MorphismProperty Scheme.{u}) [DescendsAlong P Q]
    [P.RespectsIso] [Q.IsStableUnderBaseChange] : DescendsAlong (diagonal P) Q :=
  inferInstance

/-- **Quasi-separatedness descends along quasi-compact surjections.** If `p : S' ⟶ S` is
surjective and quasi-compact, and the base change along `p` of `f : X ⟶ S` is quasi-separated,
then `f` is quasi-separated. -/
instance QuasiSeparated.descendsAlong_surjective_inf_quasiCompact :
    DescendsAlong @QuasiSeparated.{u} (@Surjective ⊓ @QuasiCompact) := by
  rw [quasiSeparated_eq_diagonal_is_quasiCompact]
  -- As for `descendsAlong_diagonal`, instance search cannot assign `@Surjective` and
  -- `@QuasiCompact` to the `MorphismProperty` arguments of `IsStableUnderBaseChange.inf` and
  -- `IsStableUnderBaseChange.respectsIso`, so these witnesses are given explicitly.
  have : IsStableUnderBaseChange (@Surjective.{u} ⊓ @QuasiCompact) := IsStableUnderBaseChange.inf
  have : RespectsIso @QuasiCompact.{u} := IsStableUnderBaseChange.respectsIso
  exact descendsAlong_diagonal @QuasiCompact _

/-- Quasi-compactness descends along surjective, flat, quasi-compact morphisms. -/
instance QuasiCompact.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong @QuasiCompact.{u} (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  .of_le (Q := @Surjective ⊓ @QuasiCompact) fun _ _ _ hf ↦ ⟨hf.1.1, hf.2⟩

/-- Quasi-separatedness descends along surjective, flat, quasi-compact morphisms. -/
instance QuasiSeparated.descendsAlong_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong @QuasiSeparated.{u} (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  .of_le (Q := @Surjective ⊓ @QuasiCompact) fun _ _ _ hf ↦ ⟨hf.1.1, hf.2⟩

/-- **Being of finite type descends along surjective, flat, quasi-compact morphisms**: if the base
change along such a morphism of `f : X ⟶ S` is locally of finite type and quasi-compact, then so
is `f`. -/
instance descendsAlong_locallyOfFiniteType_inf_quasiCompact_surjective_inf_flat_inf_quasiCompact :
    DescendsAlong (@LocallyOfFiniteType.{u} ⊓ @QuasiCompact)
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) :=
  DescendsAlong.inf (P := @LocallyOfFiniteType) (W := @QuasiCompact)

end AlgebraicGeometry

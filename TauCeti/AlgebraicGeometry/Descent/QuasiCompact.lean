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
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# fpqc descent of quasi-compact and quasi-separated morphisms

Quasi-compactness and quasi-separatedness descend along surjective quasi-compact morphisms of
schemes, in particular along fpqc morphisms: if `p : S' ⟶ S` is surjective and quasi-compact and
the base change `X ×_S S' ⟶ S'` of `f : X ⟶ S` is quasi-compact (respectively quasi-separated),
then so is `f`. No flatness is needed. For quasi-compactness, the base change `X ×_S S' ⟶ X` is
surjective and its composite with `f` is quasi-compact, so `f` is quasi-compact
(`AlgebraicGeometry.QuasiCompact.of_comp_surjective`); this is Mathlib's generic descent instance
from `MorphismProperty.HasOfPrecompProperty` and `MorphismProperty.RespectsRight`.
Quasi-separatedness is quasi-compactness of the diagonal, and Mathlib's diagonal descent instance in
`Mathlib.CategoryTheory.MorphismProperty.Descent` transfers the first statement to diagonals; it
is applied through `AlgebraicGeometry.descendsAlong_diagonal` from
`TauCeti.AlgebraicGeometry.Descent.MorphismProperty`, which states it for an explicit property of
morphisms of schemes, because instance search cannot apply it to `@QuasiCompact`.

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
    DescendsAlong @QuasiCompact.{u} (@Surjective ⊓ @QuasiCompact) := by
  -- Mathlib's generic `DescendsAlong` instance from `HasOfPrecompProperty` and `RespectsRight`,
  -- fed with Tau Ceti's `HasOfPrecompProperty @QuasiCompact @Surjective`.
  have : HasOfPrecompProperty @QuasiCompact.{u} (@Surjective ⊓ @QuasiCompact) :=
    .of_le _ @Surjective inf_le_left
  have : RespectsRight @QuasiCompact.{u} (@Surjective ⊓ @QuasiCompact) :=
    ⟨fun i hi f hf ↦ comp_mem _ f i hf hi.2⟩
  have : IsStableUnderBaseChange (@Surjective.{u} ⊓ @QuasiCompact) := .inf
  -- As explained at `descendsAlong_diagonal`, instance search cannot assign `@QuasiCompact` to
  -- the instance's `MorphismProperty` argument; it can once it is named at that type.
  set P : MorphismProperty Scheme.{u} := @QuasiCompact
  infer_instance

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

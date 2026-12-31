/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Functor
public import TauCeti.CategoryTheory.ObjectProperty.Copower

/-!
# Finite flags by summands of arbitrary copowers

A flag in `𝓕_Add(Θ)` has finitely many steps. Each factor is a retract of a coproduct
of copies of a single member of `Θ`, and the label can change from step to step.
This allows the layers of filtrations associated to heredity chains to have infinite
multiplicity. Only the copowers of the labels are required to exist.

We use `TauCeti.ExactStructure.hasFiniteFlag` with the enlarged class of factors.
This gives closure under isomorphisms, extensions for the chosen exact structure
and finite coproducts. Exact functors preserving the indicated copowers transport the flags.

## References

* N. Gao, S. Koenig and C. Psaroudakis, *Recollements of abelian categories and ideals in
  heredity chains — a recursive approach to quasi-hereditary algebras*, arXiv:1804.08848v1,
  §2, definition of filtered modules preceding Theorem 2.1.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.ExactStructure

universe w

variable {C I : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C) (Θ : I → C)
  [∀ (i : I) (J : Type w), HasCoproduct fun _ : J ↦ Θ i]

/-- The class `𝓕_Add(Θ)` of objects with a finite flag by retracts of copowers of
members of `Θ`. Copowers are indexed by types in universe `w`. -/
abbrev hasCopowerFlag : ObjectProperty C :=
  E.hasFiniteFlag (retractsOfCopowers.{w} Θ)

/-- Every ordinary flag by members of `Θ` is a flag by summands of copowers. -/
theorem hasFiniteFlag_le_hasCopowerFlag :
    E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure ≤ E.hasCopowerFlag.{w} Θ :=
  E.hasFiniteFlag_monotone (isoClosure_ofObj_le_retractsOfCopowers Θ)

variable {Θ}

/-- A retract of any copower of a member of the family admits a copower flag.
For the one-step construction, see `FiniteFlag.single`. -/
theorem hasCopowerFlag_of_retract (i : I)
    {X : C} {J : Type w} (r : Retract X (∐ fun _ : J ↦ Θ i)) :
    E.hasCopowerFlag.{w} Θ X :=
  E.le_hasFiniteFlag _ _ (retractsOfCopowers_iff.mpr ⟨i, J, ⟨r⟩⟩)

variable {E} in
/-- An exact functor need only preserve the copowers of the members of `Θ` to transport
flags by retracts of these copowers. -/
theorem hasCopowerFlag.map {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]
    [∀ (i : I) (J : Type w), HasCoproduct fun _ : J ↦ F.obj (Θ i)]
    [∀ (i : I) (J : Type w), PreservesColimit (Discrete.functor fun _ : J ↦ Θ i) F]
    {X : C} (hX : E.hasCopowerFlag.{w} Θ X) (hF : E.IsConflationExact E' F) :
    E'.hasCopowerFlag.{w} (fun i ↦ F.obj (Θ i)) (F.obj X) :=
  hasFiniteFlag.map hF (F.retractsOfCopowers_le_inverseImage Θ) hX

end TauCeti.ExactStructure

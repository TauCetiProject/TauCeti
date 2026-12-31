/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finite products in `Over X` of objects with a property stable under base change

Let `P` be a property of morphisms that is stable under base change, contains the identities,
and is stable under composition with morphisms into a fixed object `X`. The product of two
objects `Y` and `Z` of `Over X` is the fibre product `Y ×_X Z`, whose structure morphism is the
base change of `Z ⟶ X` along `Y ⟶ X` followed by `Y ⟶ X`, so it has `P` when both factors have.
The terminal object is `X` itself. Hence the objects of `Over X` whose structure morphism has `P`
are closed under finite products (`CategoryTheory.Over.isClosedUnderFiniteProducts_of_comp`, and
`CategoryTheory.Over.isClosedUnderFiniteProducts` when `P` is stable under composition). For a given
product this is `CategoryTheory.MorphismProperty.pt_hom_mem_of_isLimit_fan`. For
morphisms of schemes this says, for instance, that a finite product over `S` of proper `S`-schemes
is proper. Composition is only needed for morphisms into `X`, which covers properties such as
projectivity, stable under composition over a quasi-compact quasi-separated base.

Unlike Mathlib's closure under arbitrary pullbacks in `Over X`
(`CategoryTheory.Over.closedUnderLimitsOfShape_pullback`), no cancellation
property of `P` is needed, since products are fibre products over the base itself.
-/

public section

namespace CategoryTheory

open Limits

variable {T : Type*} [Category* T] (P : MorphismProperty T) {X : T}

/-- The cone point of a limit binary fan in `Over X` has its structure morphism in every property,
stable under base change and under composition with morphisms into `X`, that both factors have. -/
theorem MorphismProperty.pt_hom_mem_of_isLimit_binaryFan [P.IsStableUnderBaseChange]
    (hcomp : ∀ {A B : T} (f : A ⟶ B) (g : B ⟶ X), P f → P g → P (f ≫ g)) {Y Z : Over X}
    {c : BinaryFan Y Z} (hc : IsLimit c) (hY : P Y.hom) (hZ : P Z.hom) : P c.pt.hom := by
  have h := hcomp _ _ (P.of_isPullback (Over.isPullback_of_binaryFan_isLimit c hc) hY) hZ
  rwa [CategoryTheory.Over.w] at h

/-- If `P` is stable under base change and under composition with morphisms into `X`, then the
objects of `Over X` whose structure morphism has `P` are closed under binary products. -/
theorem Over.isClosedUnderBinaryProducts_of_comp [P.IsStableUnderBaseChange]
    (hcomp : ∀ {A B : T} (f : A ⟶ B) (g : B ⟶ X), P f → P g → P (f ≫ g)) :
    (P.overObj (X := X)).IsClosedUnderBinaryProducts := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine .mk' ?_
  rintro _ ⟨F, hF⟩
  have : HasLimit (pair (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)) := hasLimit_of_iso (diagramIsoPair F)
  exact (P.overObj (X := X)).prop_of_iso (HasLimit.isoOfNatIso (diagramIsoPair F)).symm
    (P.pt_hom_mem_of_isLimit_binaryFan hcomp (limit.isLimit _) (hF _) (hF _))

/-- The objects of `Over X` whose structure morphism has `P` are closed under binary products. -/
instance Over.closedUnderLimitsOfShape_discrete_walkingPair [P.IsStableUnderComposition]
    [P.IsStableUnderBaseChange] : (P.overObj (X := X)).IsClosedUnderBinaryProducts :=
  Over.isClosedUnderBinaryProducts_of_comp P fun f g ↦ P.comp_mem f g

/-- If `P` contains the identities and is stable under base change and under composition with
morphisms into `X`, then the objects of `Over X` whose structure morphism has `P` are closed under
finite products. -/
theorem Over.isClosedUnderFiniteProducts_of_comp [HasFiniteProducts (Over X)]
    [P.ContainsIdentities] [P.IsStableUnderBaseChange]
    (hcomp : ∀ {A B : T} (f : A ⟶ B) (g : B ⟶ X), P f → P g → P (f ≫ g)) :
    (P.overObj (X := X)).IsClosedUnderFiniteProducts := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have := Over.isClosedUnderBinaryProducts_of_comp P hcomp
  exact .mk'

/-- The objects of `Over X` whose structure morphism has `P` are closed under finite products. -/
instance Over.isClosedUnderFiniteProducts [HasFiniteWidePullbacks T] [P.IsMultiplicative]
    [P.IsStableUnderBaseChange] : (P.overObj (X := X)).IsClosedUnderFiniteProducts :=
  Over.isClosedUnderFiniteProducts_of_comp P fun f g ↦ P.comp_mem f g

/-- Let `P` contain the identities and be stable under base change and under composition with
morphisms into `X`. If the structure morphisms of finitely many objects of `Over X` have `P`, so has
that of their product, given by a limit fan. -/
theorem MorphismProperty.pt_hom_mem_of_isLimit_fan [HasFiniteProducts (Over X)]
    [P.ContainsIdentities] [P.IsStableUnderBaseChange]
    (hcomp : ∀ {A B : T} (f : A ⟶ B) (g : B ⟶ X), P f → P g → P (f ≫ g)) {ι : Type*} [Finite ι]
    {Y : ι → Over X} {c : Fan Y} (hc : IsLimit c) (hY : ∀ i, P (Y i).hom) : P c.pt.hom :=
  have := Over.isClosedUnderFiniteProducts_of_comp P hcomp
  (P.overObj_iff _).mp <| (P.overObj (X := X)).prop_of_isLimit_fan hc fun i ↦
    (P.overObj_iff _).mpr (hY i)

end CategoryTheory

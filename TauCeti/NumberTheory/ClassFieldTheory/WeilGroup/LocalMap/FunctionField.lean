/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.LocalMap.Basic

/-!
# The local Weil maps of a function field

Let `F` be a function field over a finite field `k` and `P` a place of `F` with finite residue
field. The completion `F_P` is a nonarchimedean local field, and an embedding `j` of a normal
extension `E/F`, usually an algebraic closure, into an algebraic closure of `F_P` gives the local
Weil map `TauCeti.ClassFieldTheory.localWeilMap k j` from the Weil group of `F_P` to that of `F`.
This file reads its properties in terms of the place. If `E` has infinitely many constants, so that
the degree of an element of the Weil group of `F` is an integer, the local Weil map multiplies
geometric degrees by the degree of `P`. It is injective if `E` is separably closed.

For instance, if `E` has infinitely many constants, then at a place of degree `2` the degrees of the
elements of the image are the even integers.

## Main results

* `TauCeti.ClassFieldTheory.degree_localWeilMap_completion`: if `E` has infinitely many constants,
  the local Weil map at `P` multiplies geometric degrees by `deg P`.
* `TauCeti.ClassFieldTheory.range_degree_comp_localWeilMap_completion`: if `E` has infinitely many
  constants, the degrees of the elements of its image are the multiples of `deg P`.
* `TauCeti.ClassFieldTheory.injective_localWeilMap_completion`: the local Weil map at `P` is
  injective if `E` is separably closed.
-/

public section

open ValuativeRel
open scoped PlaceCompletionExtension

namespace TauCeti.ClassFieldTheory

variable {k F E : Type*} [Field k] [Fintype k] [Field F] [Algebra k F] [Field E] [Algebra F E]
  [Algebra k E] [Normal F E] (P : Place k F) [Finite P.ResidueField]

/-- The residue field of the completion at `P` has `(#k) ^ deg P` elements. -/
private theorem natCard_residueField_completion :
    Nat.card 𝓀[P.Completion] = Fintype.card k ^ P.degree := by
  have : Module.Finite k P.ResidueField := .of_finite
  rw [P.natCard_valuativeResidueField, Nat.card_eq_fintype_card]

/-- **The local Weil map at a place `P` multiplies geometric degrees by `deg P`**, if `E` has
infinitely many constants. -/
theorem degree_localWeilMap_completion [Infinite (algebraicClosure k E)]
    (j : E →ₐ[F] AlgebraicClosure P.Completion) (w : WeilGroup P.Completion) :
    weilSubgroup.degree k F E (localWeilMap k j w) =
      weilGeometricDegree P.Completion w ^ P.degree :=
  degree_localWeilMap (natCard_residueField_completion P) j w

/-- The degrees of the elements in the image of the local Weil map at a place `P` are the multiples
of the degree of `P`. -/
theorem range_degree_comp_localWeilMap_completion [Infinite (algebraicClosure k E)]
    (j : E →ₐ[F] AlgebraicClosure P.Completion) :
    ((weilSubgroup.degree k F E).comp (localWeilMap k j)).range =
      Subgroup.zpowers (Multiplicative.ofAdd (P.degree : ℤ)) :=
  range_degree_comp_localWeilMap (natCard_residueField_completion P) j

/-- **The local Weil map at a place is injective**, for a separably closed extension `E` of `F`. -/
theorem injective_localWeilMap_completion [IsSepClosed E]
    (j : E →ₐ[F] AlgebraicClosure P.Completion) : Function.Injective (localWeilMap k j) :=
  injective_localWeilMap P.denseRange_algebraMap_completion j

end TauCeti.ClassFieldTheory

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Ext.Stalk
public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Basic
public import TauCeti.CategoryTheory.Triangulated.Resolution
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.ObjectProperty.HasFiniteResolution.Projective
import TauCeti.Algebra.Category.FGModuleCat.Generator.Basic

/-!
# Generation by a classical tilting stalk

Over a left Noetherian ring, the stalk of a classical tilting module generates the
same thick subcategory of the unbounded derived category as the regular stalk.
If the projective dimension is at most `n`, each stalk can be built from shifts of
the other using finite sums, retracts and at most `n` successive extensions.
A projective resolution gives one direction and a tilting coresolution gives the other.
The stalk is also self-orthogonal in nonzero degrees by the Ext comparison.

## References

For the generation and orthogonality conditions in derived Morita theory, see
J. Rickard, *Morita theory for derived categories*, J. London Math. Soc. (2) 39
(1989), 436–456, §6, Theorem 6.4.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.ObjectProperty DerivedCategory TauCeti

universe u v

variable {A : Type u} [Ring A] [IsNoetherianRing A]

/-- The stalk of a classical tilting module has no maps to its nonzero shifts. -/
theorem IsClassicalTilting.subsingleton_singleFunctor_shift
    [HasDerivedCategory.{v} (ModuleCat.{u} A)] {T : FGModuleCat.{u} A}
    (hT : T.IsClassicalTilting) (n : ℤ) (hn : n ≠ 0) :
    Subsingleton ((singleFunctor (ModuleCat.{u} A) 0).obj T.obj ⟶
      ((singleFunctor (ModuleCat.{u} A) 0).obj T.obj)⟦n⟧) :=
  (subsingleton_singleFunctor_shift_iff T T).mpr hT.selfExt n hn

variable [HasDerivedCategory.{v} (ModuleCat.{u} A)] {T : FGModuleCat.{u} A} {n : ℕ}

local notation "stalk" => singleFunctor (ModuleCat A) 0

/-- A projective dimension bound gives a level bound relative to the regular stalk. -/
theorem prop_triangEnvelopeIter_regular_of_hasProjectiveDimensionLE {M : FGModuleCat.{u} A}
    (h : HasProjectiveDimensionLE M n) :
    (singleton ((stalk).obj (ModuleCat.of A A))).triangEnvelopeIter n ((stalk).obj M.obj) := by
  let ι := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
  let F := ι ⋙ stalk
  have hP : isProjective (FGModuleCat.{u} A) ≤ additiveClosure (of A A) :=
    fun X hX ↦ additiveClosure_of_isGenerator_of_projective _ X
  exact F.triangEnvelopeIter_of_hasFiniteResolutionOfLength
    (fun _ hS ↦ ⟨_, (hS.map_of_exact ι).singleTriangle_distinguished⟩)
    (hP.trans (F.additiveClosure_le_inverseImage_triangEnvelopeIter_zero (of A A)))
    (hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE.mpr h)

/-- The regular stalk lies in the same level of the tilting stalk's envelope,
using a coresolution of length at most the projective dimension bound. -/
theorem IsClassicalTilting.prop_triangEnvelopeIter_regular (hT : T.IsClassicalTilting)
    (h : HasProjectiveDimensionLE T n) :
    (singleton ((stalk).obj T.obj)).triangEnvelopeIter n ((stalk).obj (ModuleCat.of A A)) := by
  let ι := forget₂ (FGModuleCat.{u} A) (ModuleCat.{u} A)
  let F := ι ⋙ stalk
  exact F.triangEnvelopeIter_of_hasFiniteCoresolutionOfLength
    (fun _ hS ↦ ⟨_, (hS.map_of_exact ι).singleTriangle_distinguished⟩)
    (F.additiveClosure_le_inverseImage_triangEnvelopeIter_zero T)
    ((hT.hasFiniteCoresolutionOfLength_iff n).mpr h)

/-- A classical tilting stalk and the regular stalk have equal thick closures. -/
theorem IsClassicalTilting.triangEnvelope_eq_regular (hT : T.IsClassicalTilting) :
    (singleton ((stalk).obj T.obj)).triangEnvelope =
      (singleton ((stalk).obj (ModuleCat.of A A))).triangEnvelope := by
  obtain ⟨n, hn⟩ := hT.exists_hasProjectiveDimensionLE
  apply le_antisymm <;> rw [triangEnvelope_le_iff, singleton_le_iff]
  · exact triangEnvelopeIter_le_triangEnvelope _ n _
      (prop_triangEnvelopeIter_regular_of_hasProjectiveDimensionLE hn)
  · exact triangEnvelopeIter_le_triangEnvelope _ n _ (hT.prop_triangEnvelopeIter_regular hn)

end FGModuleCat

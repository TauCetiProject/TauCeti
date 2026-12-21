/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Dimension of the singular locus over a field

Let `X` be a scheme locally of finite presentation over a field `k`, with smooth locus `X_sm`
for the structure morphism. If `X` is geometrically reduced over `k`, the singular locus
`X ∖ X_sm` satisfies `dim (X ∖ X_sm) + 1 ≤ dim X`. Over a perfect field this applies to every
reduced `X` (`TauCeti.AlgebraicGeometry.geometricallyReduced_of_perfectField`).

The bound holds for the complement of any dense open `U` of a locally Noetherian scheme `X`.
Such a `U` contains the generic point of every irreducible component
(`AlgebraicGeometry.Scheme.Opens.genericPoints_subset_of_dense`), so every point of `X ∖ U` has
a generization outside `X ∖ U`, and a chain of irreducible closed subsets of `X ∖ U` extends by
an irreducible component of `X`. The smooth locus of a geometrically reduced `X` is such a dense
open (`AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_geometricallyReduced`). No
irreducibility of `X` and no finiteness of its dimension is needed.

## Main results

* `AlgebraicGeometry.Scheme.Opens.topologicalKrullDim_compl_add_one_le_of_dense`: the
  complement of a dense open `U` of a locally Noetherian scheme satisfies
  `dim (X ∖ U) + 1 ≤ dim X`.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_compl_smoothLocus_add_one_le`:
  `dim (X ∖ X_sm) + 1 ≤ dim X`.
* `AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_compl_smoothLocus_lt`: the strict
  inequality `dim (X ∖ X_sm) < dim X` for nonempty `X`, when `dim (X ∖ X_sm)` is finite.

## References

Adapted from
[HodgeConjecture, SingularLocusDimension.lean](https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicGeometry/Smooth/SingularLocusDimension.lean),
which proves the strict inequality for integral schemes of finite dimension over a perfect field.
-/

public section

namespace AlgebraicGeometry

universe u

/-- In a locally Noetherian scheme, the complement of a dense open `U` satisfies
`dim (X ∖ U) + 1 ≤ dim X`. The open `U` contains the generic point of every irreducible
component, so every point of `X ∖ U` specializes from a point of `U`. -/
theorem Scheme.Opens.topologicalKrullDim_compl_add_one_le_of_dense {X : Scheme.{u}}
    [IsLocallyNoetherian X] (U : X.Opens) (hU : Dense (U : Set X)) :
    topologicalKrullDim ↥(U : Set X)ᶜ + 1 ≤ topologicalKrullDim X := by
  have hgen := U.genericPoints_subset_of_dense hU
  refine IsClosed.topologicalKrullDim_add_one_le_of_forall_exists_specializes
    U.isOpen.isClosed_compl fun z _ ↦ ?_
  let C : irreducibleComponents X :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  exact ⟨_, not_not_intro (hgen (genericPoints.ofComponent C).property),
    (genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent⟩

namespace Scheme.Hom

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [LocallyOfFinitePresentation f] [GeometricallyReduced f]

/-- **The singular locus has smaller dimension.** For a scheme `X` geometrically reduced and
locally of finite presentation over a field, the closed complement of the smooth locus satisfies
`dim (X ∖ X_sm) + 1 ≤ dim X`, since `X_sm` is dense. -/
theorem topologicalKrullDim_compl_smoothLocus_add_one_le :
    topologicalKrullDim ↥(f.smoothLocus : Set X)ᶜ + 1 ≤ topologicalKrullDim X :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  f.smoothLocus.topologicalKrullDim_compl_add_one_le_of_dense
    f.dense_smoothLocus_of_geometricallyReduced

/-- **Strict dimension drop across the singular locus.** For a nonempty scheme geometrically
reduced and locally of finite presentation over a field, the complement of the smooth locus has
strictly smaller dimension than `X`, provided its own dimension is finite. -/
theorem topologicalKrullDim_compl_smoothLocus_lt [Nonempty X]
    (h : topologicalKrullDim ↥(f.smoothLocus : Set X)ᶜ ≠ ⊤) :
    topologicalKrullDim ↥(f.smoothLocus : Set X)ᶜ < topologicalKrullDim X := by
  have hle := f.topologicalKrullDim_compl_smoothLocus_add_one_le
  cases hd : topologicalKrullDim ↥(f.smoothLocus : Set X)ᶜ with
  | bot =>
    exact bot_lt_iff_ne_bot.mpr
      (TauCeti.topologicalKrullDim_eq_bot_iff.not.mpr (not_isEmpty_of_nonempty X))
  | coe n =>
    cases n with
    | top => exact absurd hd h
    | coe n => exact ENat.WithBot.add_one_le_iff.mp (by simpa [hd] using hle)

end Scheme.Hom

end AlgebraicGeometry

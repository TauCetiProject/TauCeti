/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.ClosedEmbedding

/-!
# Exact pushforward of modules along closed embeddings

Let `f` be a morphism of schemes whose underlying map of topological spaces is a closed embedding,
for instance a closed immersion or a universal homeomorphism such as the relative Frobenius.
Pushforward along `f` is exact on all sheaves of modules. So it commutes with the cohomology sheaves
of complexes of modules, and injective-resolution computations of higher direct images need no
quasicoherence or flatness assumption on the coefficient.

This is the case of schemes of
`TauCeti.SheafOfModules.preservesFiniteColimits_pushforward_of_isClosedEmbedding`, which holds for
closed embeddings of ringed spaces.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exact_pushforward_of_isClosedEmbedding`,
  `AlgebraicGeometry.Scheme.Hom.preservesHomology_pushforward_of_isClosedEmbedding`,
  `AlgebraicGeometry.Scheme.Hom.preservesFiniteColimits_pushforward_of_isClosedEmbedding`:
  pushforward along `f` is exact, preserves homology, and preserves finite colimits.
* `AlgebraicGeometry.Scheme.Hom.preservesHomology_pushforward_of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.Hom.preservesFiniteColimits_pushforward_of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.Hom.preservesHomology_pushforward_of_isUniversalHomeomorphism`,
  `AlgebraicGeometry.Scheme.Hom.preservesFiniteColimits_pushforward_of_isUniversalHomeomorphism`:
  the corresponding instances for closed immersions and universal homeomorphisms.

## References

* R. Hartshorne, *Algebraic Geometry*, III, Lemma 2.10.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Pushforward along a morphism that is a closed embedding of topological spaces preserves finite
colimits of module sheaves. -/
theorem preservesFiniteColimits_pushforward_of_isClosedEmbedding
    (hf : Topology.IsClosedEmbedding f) :
    Limits.PreservesFiniteColimits (Scheme.Modules.pushforward f) :=
  -- `Scheme.Modules.pushforward f` is by definition the direct image of `SheafOfModules` along
  -- `f.toRingCatSheafHom`
  TauCeti.SheafOfModules.preservesFiniteColimits_pushforward_of_isClosedEmbedding
    f.toRingCatSheafHom hf

/-- Pushforward along a morphism that is a closed embedding of topological spaces is exact on all
module sheaves. -/
theorem exact_pushforward_of_isClosedEmbedding (hf : Topology.IsClosedEmbedding f)
    (S : ShortComplex X.Modules) (hS : S.Exact) :
    (S.map (Scheme.Modules.pushforward f)).Exact :=
  have := f.preservesFiniteColimits_pushforward_of_isClosedEmbedding hf
  hS.map _

/-- Pushforward along a morphism that is a closed embedding of topological spaces preserves homology
of complexes of module sheaves. -/
theorem preservesHomology_pushforward_of_isClosedEmbedding (hf : Topology.IsClosedEmbedding f) :
    (Scheme.Modules.pushforward f).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (f.exact_pushforward_of_isClosedEmbedding hf)

section ClosedImmersion

variable [IsClosedImmersion f]

/-- Closed-immersion pushforward preserves homology of complexes of module sheaves. -/
instance preservesHomology_pushforward_of_isClosedImmersion :
    (Scheme.Modules.pushforward f).PreservesHomology :=
  f.preservesHomology_pushforward_of_isClosedEmbedding f.isClosedEmbedding

/-- Closed-immersion pushforward preserves finite colimits of module sheaves. -/
instance preservesFiniteColimits_pushforward_of_isClosedImmersion :
    Limits.PreservesFiniteColimits (Scheme.Modules.pushforward f) :=
  f.preservesFiniteColimits_pushforward_of_isClosedEmbedding f.isClosedEmbedding

end ClosedImmersion

section UniversalHomeomorphism

variable [IsUniversalHomeomorphism f]

/-- Pushforward along a universal homeomorphism preserves homology of complexes of module
sheaves. -/
instance preservesHomology_pushforward_of_isUniversalHomeomorphism :
    (Scheme.Modules.pushforward f).PreservesHomology :=
  f.preservesHomology_pushforward_of_isClosedEmbedding
    (IsUniversalHomeomorphism.isHomeomorph f).isClosedEmbedding

/-- Pushforward along a universal homeomorphism preserves finite colimits of module sheaves. -/
instance preservesFiniteColimits_pushforward_of_isUniversalHomeomorphism :
    Limits.PreservesFiniteColimits (Scheme.Modules.pushforward f) :=
  f.preservesFiniteColimits_pushforward_of_isClosedEmbedding
    (IsUniversalHomeomorphism.isHomeomorph f).isClosedEmbedding

end UniversalHomeomorphism

end AlgebraicGeometry.Scheme.Hom

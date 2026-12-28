/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Pushforward.ClosedEmbedding

/-!
# Exact pushforward of modules along closed immersions

Pushforward along a closed immersion is exact on all sheaves of modules. This permits
injective-resolution computations of higher direct images without any quasicoherence
or flatness assumption on the coefficient.

This is the case of schemes of
`TauCeti.SheafOfModules.preservesFiniteColimits_pushforward_of_isClosedEmbedding`, which holds for
closed embeddings of ringed spaces.

## References

* R. Hartshorne, *Algebraic Geometry*, III, Lemma 2.10.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f]

/-- Closed-immersion pushforward preserves finite colimits of module sheaves. -/
instance preservesFiniteColimits_pushforward_of_isClosedImmersion :
    Limits.PreservesFiniteColimits (Scheme.Modules.pushforward f) :=
  -- `Scheme.Modules.pushforward f` is by definition the direct image of `SheafOfModules` along
  -- `f.toRingCatSheafHom`
  TauCeti.SheafOfModules.preservesFiniteColimits_pushforward_of_isClosedEmbedding
    f.toRingCatSheafHom f.isClosedEmbedding

/-- Closed-immersion pushforward is exact on all module sheaves. -/
theorem exact_pushforward_of_isClosedImmersion (S : ShortComplex X.Modules)
    (hS : S.Exact) : (S.map (Scheme.Modules.pushforward f)).Exact :=
  hS.map _

/-- Closed-immersion pushforward preserves homology of complexes of module sheaves. -/
instance preservesHomology_pushforward_of_isClosedImmersion :
    (Scheme.Modules.pushforward f).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ f.exact_pushforward_of_isClosedImmersion

end AlgebraicGeometry.Scheme.Hom

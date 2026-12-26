/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Immersion
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Immersion

/-!
# The generic point of the affine line is a monomorphism and not an immersion

Let `K` be the field of rational functions over a field `k`. The generic point
`Spec K ⟶ Spec k[t]` of the affine line induces a morphism of stacks. It is a monomorphism, because
`K` is a localization of `k[t]`, and it is not an immersion, because `k[t]` is a Jacobson domain
which is not a field, so that its generic point is not locally closed.
-/

public section

open CategoryTheory
open scoped Polynomial

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry

universe u

/-- The generic point `Spec K ⟶ Spec k[t]` of the affine line over a field `k`, where `K` is the
field of rational functions, induces a monomorphism of stacks. -/
theorem isMonomorphism_genericPoint_affineLine (k K : Type u) [Field k] [Field K] [Algebra k[X] K]
    [IsFractionRing k[X] K] :
    Hom.IsMonomorphism (ofSheafMap (Scheme.fppfTopology.yoneda.map
      (Spec.map (CommRingCat.ofHom (algebraMap k[X] K))))) :=
  have := IsLocalization.epi (nonZeroDivisors k[X]) K
  isMonomorphism_ofSheafMap_yoneda_map_SpecMap _

/-- The generic point `Spec K ⟶ Spec k[t]` of the affine line over a field `k`, where `K` is the
field of rational functions, does not induce an immersion of stacks. -/
theorem not_isImmersion_genericPoint_affineLine (k K : Type u) [Field k] [Field K]
    [Algebra k[X] K] [IsFractionRing k[X] K] :
    ¬ Hom.IsImmersion (ofSheafMap (Scheme.fppfTopology.yoneda.map
      (Spec.map (CommRingCat.ofHom (algebraMap k[X] K))))) :=
  fun h ↦ not_isImmersion_SpecMap_algebraMap k[X] K (Polynomial.not_isField k)
    ((isImmersion_ofSheafMap_yoneda_map_iff _).1 h)

end TauCeti.AlgebraicGeometry.StackInGroupoids

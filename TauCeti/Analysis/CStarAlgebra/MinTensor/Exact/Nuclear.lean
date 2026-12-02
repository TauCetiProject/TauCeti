/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.MinTensor.Exact.NuclearlyEmbeddable

/-!
# Nuclear C*-algebras are exact

A nuclear C*-algebra is nuclearly embeddable
(`TauCeti.CStarAlgebra.IsNuclear.isNuclearlyEmbeddable`), and nuclearly embeddable C*-algebras are
exact (`TauCeti.CStarAlgebra.IsNuclearlyEmbeddable.isExact`).
-/

public section

universe w

namespace TauCeti.CStarAlgebra

/-- A possibly nonunital nuclear C*-algebra is exact. -/
theorem IsNuclear.isExact {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [IsNuclear A] : IsExact.{w} A :=
  IsNuclearlyEmbeddable.isExact

end TauCeti.CStarAlgebra

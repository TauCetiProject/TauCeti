/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.FiniteType
import TauCeti.RingTheory.Smooth.Retract

/-!
# Smoothness of symmetric algebras

The symmetric algebra of a free module is a polynomial algebra
(`SymmetricAlgebra.equivMvPolynomial`), hence formally smooth. The symmetric algebra of a projective
module is a retract of such an algebra, hence formally smooth too, and it is smooth when the module
is also finite. This is the smoothness input for the affine group schemes whose coordinate
algebras are symmetric algebras, such as the additive group `𝔾ₐ` with coordinate algebra
`SymmetricAlgebra R R`.

## Main results

* `TauCeti.SymmetricAlgebra.instFormallySmooth`: the symmetric algebra of a projective module is
  formally smooth.
* `TauCeti.SymmetricAlgebra.instSmooth`: the symmetric algebra of a finite projective module is
  smooth.

## References

* The case of a projective module is adapted from Moritz Firsching's closed Tau Ceti PR
  [#43140](https://github.com/TauCetiProject/TauCeti/pull/43140).
-/

public section

namespace TauCeti.SymmetricAlgebra

universe u v

variable (R : Type u) (M : Type v) [CommRing R] [AddCommGroup M] [Module R M]

/-- The symmetric algebra of a projective module is formally smooth: it is a retract of the
symmetric algebra of a free module, which is a polynomial algebra. -/
instance instFormallySmooth [Module.Projective R M] :
    Algebra.FormallySmooth R (SymmetricAlgebra R M) := by
  obtain ⟨s, hs⟩ := Module.projective_def'.mp ‹Module.Projective R M›
  have : Algebra.FormallySmooth R (SymmetricAlgebra R (M →₀ R)) :=
    .of_equiv (_root_.SymmetricAlgebra.equivMvPolynomial Finsupp.basisSingleOne).symm
  refine .of_retract (_root_.SymmetricAlgebra.map R s)
    (_root_.SymmetricAlgebra.map R (Finsupp.linearCombination R id)) ?_
  rw [_root_.SymmetricAlgebra.map_comp_map, hs, _root_.SymmetricAlgebra.map_id]

/-- The symmetric algebra of a finite projective module is smooth. -/
instance instSmooth [Module.Projective R M] [Module.Finite R M] :
    Algebra.Smooth R (SymmetricAlgebra R M) :=
  have := Module.finitePresentation_of_projective R M
  ⟨inferInstance, inferInstance⟩

end TauCeti.SymmetricAlgebra

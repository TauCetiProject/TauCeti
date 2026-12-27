/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality

/-!
# Projectivity of symmetric algebras

The symmetric algebra of a free module is a polynomial algebra, hence a free module. A projective
module `M` is a direct summand of a free module `F`, and by functoriality `SymmetricAlgebra R M`
is then a direct summand of `SymmetricAlgebra R F` as a module. So the symmetric algebra of a
projective module is a projective module, and in particular it is flat: the affine space of a
finite projective module is flat over the base. The homogeneous components are direct summands of
the symmetric algebra, so they are projective too.

Some hypothesis on the module is needed: over `R = ℤ` the symmetric algebra of `ℤ ⧸ 2` is
`ℤ[x] ⧸ (2 x)`, which has `2`-torsion.
-/

public section

namespace TauCeti.SymmetricAlgebra

/-- The symmetric algebra of a projective module is a projective module: it is a direct summand
of the symmetric algebra of a free module, which is free. -/
instance instModuleProjective {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module.Projective R M] : Module.Projective R (SymmetricAlgebra R M) := by
  obtain ⟨s, hs⟩ := Module.projective_def.1 ‹Module.Projective R M›
  refine Module.Projective.of_split (SymmetricAlgebra.map R s).toLinearMap
    (SymmetricAlgebra.map R (Finsupp.linearCombination R id)).toLinearMap ?_
  ext x
  exact SymmetricAlgebra.map_leftInverse R hs x

/-- Each homogeneous component of the symmetric algebra of a projective module is projective: it is
a direct summand of the symmetric algebra. -/
instance instModuleProjectiveHomogeneousSubmodule {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Module.Projective R M] (n : ℕ) :
    Module.Projective R (homogeneousSubmodule R M n) :=
  .of_split (homogeneousSubmodule R M n).subtype
    (DirectSum.component R ℕ (fun i ↦ homogeneousSubmodule R M i) n ∘ₗ
      (DirectSum.decomposeLinearEquiv (homogeneousSubmodule R M)).toLinearMap) (by ext; simp)

end TauCeti.SymmetricAlgebra

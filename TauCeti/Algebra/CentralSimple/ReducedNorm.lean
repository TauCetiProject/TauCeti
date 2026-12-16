/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Azumaya.ReducedNorm
public import TauCeti.Algebra.CentralSimple.Degree
import TauCeti.Algebra.CentralSimple.FiniteSeparable

/-!
# Reduced-norm laws of central simple algebras

A finite-dimensional central simple algebra over a field has a unique reduced-norm polynomial
law. A finite separable splitting field lets the matrix determinant descend to the original
field. This gives the component laws for reduced norms of semisimple algebras.
-/

public section

namespace TauCeti.Algebra

/-- Every finite-dimensional central simple algebra has a unique polynomial law which becomes
the determinant on matrix splittings of size equal to the degree of the algebra. -/
theorem existsUnique_reducedNormLaw_of_isCentral (K D : Type*) [Field K] [Ring D] [Algebra K D]
    [FiniteDimensional K D] [Algebra.IsCentral K D] [IsSimpleRing D] :
    ∃! N : PolynomialLaw K D K, GaloisModules.IsReducedNormLaw (deg K D) N := by
  obtain ⟨L, _, hL⟩ := exists_isSplittingField_finiteDimensional_isSeparable K D
  obtain ⟨e⟩ := hL.nonempty_algEquiv_matrix_deg
  exact GaloisModules.existsUnique_reducedNormLaw_of_splitting e

end TauCeti.Algebra

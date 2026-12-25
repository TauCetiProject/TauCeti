/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basis

/-!
# Polynomial projective embeddings

A scheme projective over a commutative ring admits a closed immersion into a polynomial
projective spectrum on finitely many coordinates, over the same ring. This connects the
symmetric-algebra definition of projectivity with coordinate constructions such as the Segre
embedding.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IsProjectiveOver

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A projective scheme over `R` admits a closed immersion over `R` into a polynomial projective
space on finitely many coordinates. -/
theorem exists_isClosedImmersion_polynomial (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ (σ : Type u) (_ : Finite σ)
      (f : X ⟶ Proj (MvPolynomial.homogeneousSubmodule σ R)),
      IsClosedImmersion f ∧ f.IsOver (Spec (.of R)) := by
  obtain ⟨n, f, hf, hfR⟩ := exists_isClosedImmersion_pi R (X := X)
  let σ := ULift.{u} (Fin (n + 2))
  let b := (Pi.basisFun R (Fin (n + 2))).reindex Equiv.ulift.symm
  exact ⟨σ, inferInstance, f ≫ b.projSymmetricAlgebraIsoPolynomial.hom, inferInstance,
    inferInstance⟩

end AlgebraicGeometry.Scheme.IsProjectiveOver

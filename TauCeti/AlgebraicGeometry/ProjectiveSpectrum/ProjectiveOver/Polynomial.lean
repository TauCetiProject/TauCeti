/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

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
  let φ : MvPolynomial.homogeneousSubmodule σ R →+*ᵍ
      TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 2) → R) :=
    { (SymmetricAlgebra.equivMvPolynomial b).symm.toRingHom with
      map_mem := fun h ↦ SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule
        b ((MvPolynomial.mem_homogeneousSubmodule _ _).mp h) }
  have hφ : Function.Surjective φ := (SymmetricAlgebra.equivMvPolynomial b).symm.surjective
  let hirr := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ
  let g := Proj.map φ hirr
  have : IsClosedImmersion g := Proj.isClosedImmersion_map φ hirr hφ
  have : g.IsOver (Spec (.of R)) := by
    constructor
    rw [Proj.over_polynomial, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def]
    exact Proj.map_toSpecCoeff _ _ _ (fun r ↦ by
      apply Subtype.ext
      exact (SymmetricAlgebra.equivMvPolynomial b).symm.commutes r)
  exact ⟨σ, inferInstance, f ≫ g, inferInstance, inferInstance⟩

end AlgebraicGeometry.Scheme.IsProjectiveOver

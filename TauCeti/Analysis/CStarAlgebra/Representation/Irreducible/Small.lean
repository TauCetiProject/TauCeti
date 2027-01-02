/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Irreducible.Basic
import TauCeti.Analysis.InnerProductSpace.Small
import TauCeti.Topology.Separation.Cardinality

/-!
# Realizing irreducible representations in the universe of the algebra

The orbit of any nonzero vector is dense. Thus an irreducible representation is unitarily
equivalent to one on a Hilbert space in the same universe as its algebra.
-/

public section

universe u

namespace NonUnitalStarAlgHom

/-- An irreducible representation is unitarily equivalent to one on a Hilbert space in the
universe of the algebra. -/
theorem IsIrreducible.exists_linearIsometryEquiv {A : Type u}
    [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : π.IsIrreducible) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (U : H ≃ₗᵢ[ℂ] K), (U.conjStarAlgEquiv.toNonUnitalStarAlgHom.comp π).IsIrreducible := by
  have := hπ.nontrivial
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
  have : Small.{u} H := DenseRange.small (f := fun a ↦ π a ξ) (hπ.dense_range_apply hξ)
  obtain ⟨K, _, _, _, ⟨e⟩⟩ := TauCeti.exists_linearIsometryEquiv_of_small.{u} ℂ H
  exact ⟨K, _, _, _, e.symm, (isIrreducible_conjStarAlgEquiv_comp_iff π e.symm).mpr hπ⟩

end NonUnitalStarAlgHom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.DeRham
public import TauCeti.RepresentationTheory.BaseChange.OfGL

/-!
# Comparing de Rham representations in different frames

Two matrix representations can have different coefficient rings. To compare
the de Rham conditions on their restrictions to ℚₚ, it suffices to intertwine the
matrices over a nonzero common algebra free over each ring. For instance, two
finite extensions inside a fixed algebraic closure of ℚₚ can be compared there
without either containing the other.
-/

public section

open Matrix
open scoped MatrixGroups

namespace Representation

variable (p : ℕ) [Fact p.Prime] {Γ n : Type*} [Monoid Γ] [Fintype n] [DecidableEq n]
  (j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)) {R S : Type*}
  [CommRing R] [CommRing S] [Algebra ℚ_[p] R] [Algebra ℚ_[p] S]
  {K : Type*} [CommRing K] [Nontrivial K] [Algebra ℚ_[p] K] [Algebra R K] [Algebra S K]
  [Module.Free R K] [Module.Free S K]
  [IsScalarTower ℚ_[p] R K] [IsScalarTower ℚ_[p] S K]
  {u : Γ →* GL n R} {v : Γ →* GL n S}

/-- A change of basis over a common nonzero coefficient algebra, free over each of the
original rings, preserves and reflects the de Rham condition after restriction to ℚₚ. -/
theorem isDeRham_ofGL_iff_of_intertwiner (a : GL n K)
    (h : ∀ g, a * GeneralLinearGroup.map (algebraMap R K) (u g) =
      GeneralLinearGroup.map (algebraMap S K) (v g) * a) :
    ((ofGL u).restrictScalars ℚ_[p]).IsDeRham p j ↔
      ((ofGL v).restrictScalars ℚ_[p]).IsDeRham p j := by
  let e := a.ofGLIntertwiner
    (ρ := (GeneralLinearGroup.map (algebraMap R K)).comp u)
    (σ := (GeneralLinearGroup.map (algebraMap S K)).comp v) h
  let f := ((baseChangeOfGLEquiv u).trans e).trans (baseChangeOfGLEquiv v).symm
  rw [← isDeRham_baseChange_iff p j K (ofGL u), ← isDeRham_baseChange_iff p j K (ofGL v)]
  exact (f.restrictScalars ℚ_[p]).isDeRham_iff j

end Representation

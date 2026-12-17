/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Basic
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic

/-!
# Oriented cells of finite polyhedral complexes

Each cell of a finite rational polyhedral complex admits a conormal orientation in its
codimension and can therefore index a generator of a polyhedral cochain.
-/

public section

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V}

/-- A cell of codimension `k` in a finite polyhedral complex is the carrier of an oriented cell
of codimension `k`. -/
theorem FinitePolyhedralComplex.exists_orientedCell_of_mem_cellsOfCodimension
    {h : TauCeti.Toric.IsIntegralLattice i} (C : FinitePolyhedralComplex h)
    {Q : Set V} {k : ℕ} (hQ : Q ∈ C.cellsOfCodimension k) :
    ∃ σ : OrientedCell h k, σ.carrier = Q := by
  obtain ⟨hQC, hdim⟩ := FinitePolyhedralComplex.mem_cellsOfCodimension.mp hQ
  exact (C.rational Q hQC).exists_orientedCell (C.nonempty Q hQC) hdim

end TauCeti

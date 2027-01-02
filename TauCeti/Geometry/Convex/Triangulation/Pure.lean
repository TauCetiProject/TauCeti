/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import TauCeti.Analysis.Convex.SimplicialComplex.Pure

/-!
# The index of the full-dimensional simplices of a lattice triangulation

Let `K` be a lattice triangulation of a convex set `P`, such as a lattice polytope. Every simplex of
`K` is a face of a simplex of the dimension of `P`, and its index divides the index of that simplex.
Hence an upper bound for the indices of the simplices of the dimension of `P`, when these indices
are finite (that is, nonzero), holds for all simplices of `K`. In particular `K` is unimodular as
soon as its simplices of the dimension of `P` have index `1`.

## Main statements

* `Submodule.IsLatticeTriangulation.exists_card_eq_latticeIndex_dvd`: every simplex lies in one of
  the dimension of `P`, whose index is a multiple of its index.
* `Submodule.IsLatticeTriangulation.forall_latticeIndex_eq_one_iff`: a lattice triangulation is
  unimodular exactly when its simplices of the dimension of `P` have index `1`.
* `Submodule.IsLatticeTriangulation.forall_latticeIndex_lt_iff`: a strict upper bound for the
  indices need only be checked for the simplices of the dimension of `P`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §4.3.
-/

public section

open Geometry Module

namespace Submodule.IsLatticeTriangulation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {P : Set E}
  {K : SimplicialComplex ℝ E}

/-- Every simplex `s` of a lattice triangulation of a convex set `P` lies in a simplex `t` of the
dimension of `P`, and the index of `s` divides the index of `t`. -/
theorem exists_card_eq_latticeIndex_dvd (hK : L.IsLatticeTriangulation K P) (hP : Convex ℝ P)
    {s : Finset E} (hs : s ∈ K.faces) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = finrank ℝ (vectorSpan ℝ P) + 1 ∧
      L.latticeIndex s ∣ L.latticeIndex t := by
  obtain rfl := hK.space_eq
  obtain ⟨t, ht, hst, hcard⟩ :=
    (SimplicialComplex.isPure_of_convex_space hK.finite_faces hP).exists_coface hs
  exact ⟨t, ht, hst, hcard, L.latticeIndex_dvd_of_subset t
    (hK.coe_subset ht) (K.indep ht) hst⟩

/-- A lattice triangulation of a convex set `P` is unimodular exactly when its simplices of the
dimension of `P` have index `1`. -/
theorem forall_latticeIndex_eq_one_iff (hK : L.IsLatticeTriangulation K P) (hP : Convex ℝ P) :
    (∀ s ∈ K.faces, L.latticeIndex s = 1) ↔
      ∀ s ∈ K.faces, s.card = finrank ℝ (vectorSpan ℝ P) + 1 → L.latticeIndex s = 1 := by
  refine ⟨fun h s hs _ ↦ h s hs, fun h s hs ↦ ?_⟩
  obtain ⟨t, ht, -, hcard, hdvd⟩ := hK.exists_card_eq_latticeIndex_dvd hP hs
  exact Nat.dvd_one.1 (h t ht hcard ▸ hdvd)

/-- The indices of the simplices of a lattice triangulation of a convex set `P` are smaller than `V`
exactly when those of the simplices of the dimension of `P` are. -/
theorem forall_latticeIndex_lt_iff [L.IsLattice ℝ] (hK : L.IsLatticeTriangulation K P)
    (hP : Convex ℝ P) {V : ℕ} :
    (∀ s ∈ K.faces, L.latticeIndex s < V) ↔
      ∀ s ∈ K.faces, s.card = finrank ℝ (vectorSpan ℝ P) + 1 → L.latticeIndex s < V := by
  refine ⟨fun h s hs _ ↦ h s hs, fun h s hs ↦ ?_⟩
  obtain ⟨t, ht, -, hcard, hdvd⟩ := hK.exists_card_eq_latticeIndex_dvd hP hs
  exact (Nat.le_of_dvd (L.latticeIndex_ne_zero t (hK.coe_subset ht)).pos hdvd).trans_lt
    (h t ht hcard)

end Submodule.IsLatticeTriangulation

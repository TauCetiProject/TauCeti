/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IntegralHermitianLattice.Overlattice

/-!
# Sums and types of Hermitian vertex lattices

The order on the labels of unitary Bruhat–Tits strata reverses lattice inclusion. Thus a common
substratum requires a common vertex overlattice. For a vertex lattice `L` and an integral lattice
`M`, such an overlattice exists exactly when `M ⊆ L^∨`. In that case the sum `supOfLeDual` is
itself a vertex lattice and is the least common overlattice. Its type drops by twice the index
length from `L`. In particular distinct vertex lattices of type one have no common overlattice.

The incidence statements use a nondegenerate form over the fraction field of a discrete
valuation ring. The integral sum and its universal property work over arbitrary commutative
rings with involution whenever the sum of the carriers is a lattice.

## References

* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*, §§2.5–2.7.
-/

public section

namespace TauCeti.IntegralHermitianLattice

section DiscreteValuationRing

variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  {R : Subring K} [IsDiscreteValuationRing R] [IsFractionRing R K]
  {H : V →ₛₗ[starRingEnd K] V →ₗ[K] K} {L M : IntegralHermitianLattice R H}

/-- Every integral overlattice of a vertex lattice is a vertex lattice. -/
theorem IsVertex.of_mem_overlattices (hL : L.IsVertex) (hH : H.SeparatingLeft)
    (h : M ∈ L.overlattices) : M.IsVertex := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [isVertex_iff_smul_mem hH hπ] at hL ⊢
  rw [mem_overlattices_iff] at h
  exact fun x hx ↦ h (hL x (dual_le_dual h hx))

/-- If one summand is a vertex lattice then so is the integral sum. -/
theorem IsVertex.supOfLeDual (hL : L.IsVertex) (hH : H.SeparatingLeft)
    (h : M.carrier ≤ L.dual) : (L.supOfLeDual M h).IsVertex :=
  hL.of_mem_overlattices hH (by simp)

/-- The criterion for a common vertex overlattice needs only one vertex input. -/
theorem IsVertex.exists_common_overlattice_iff (hL : L.IsVertex) (hH : H.SeparatingLeft) :
    (∃ N ∈ L.overlattices ∩ M.overlattices, N.IsVertex) ↔ M.carrier ≤ L.dual := by
  refine ⟨fun ⟨N, h, _⟩ ↦ inter_overlattices_nonempty_iff.mp ⟨N, h⟩, fun h ↦ ?_⟩
  rw [inter_overlattices_eq h]
  exact ⟨_, self_mem_overlattices _, hL.supOfLeDual hH h⟩

/-- A vertex lattice has odd type exactly when any given integral lattice in the same space
has odd valuation. No containment between the two lattices is needed. -/
theorem IsVertex.odd_type_iff (hL : L.IsVertex) (hH : H.SeparatingLeft)
    (M : IntegralHermitianLattice R H) : Odd L.type ↔ Odd M.valuation := by
  have := valuation_sub_valuation_eq_two_mul_lengthIndex hH L M
  rw [hL.type_eq_valuation, Nat.odd_iff, Nat.odd_iff]
  omega

/-- A proper integral enlargement of a vertex lattice decreases the type by at least two. -/
theorem IsVertex.type_add_two_le (hL : L.IsVertex) (hH : H.SeparatingLeft)
    (h : L.carrier < M.carrier) : M.type + 2 ≤ L.type := by
  have hpos := Submodule.lengthIndex_pos_of_lt K (Submodule.IsLattice.fg K M.carrier) h
  have := valuation_sub_valuation_eq_two_mul_lengthIndex hH L M
  have hM := hL.of_mem_overlattices hH (mem_overlattices_iff.mpr h.le)
  rw [hL.type_eq_valuation, hM.type_eq_valuation]
  omega

/-- Vertex lattices of type at most one have no proper integral overlattices. -/
theorem IsVertex.overlattices_eq_of_type_le_one (hL : L.IsVertex) (hH : H.SeparatingLeft)
    (ht : L.type ≤ 1) : L.overlattices = {L} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨L.self_mem_overlattices, fun M hM ↦ ?_⟩
  rcases (mem_overlattices_iff.mp hM).eq_or_lt with he | hl
  · exact IntegralHermitianLattice.ext he.symm
  · have := hL.type_add_two_le hH hl
    omega

end DiscreteValuationRing

end TauCeti.IntegralHermitianLattice

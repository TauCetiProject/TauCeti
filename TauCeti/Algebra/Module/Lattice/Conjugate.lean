/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice

/-!
# Conjugate lattices in a subspace

Let `R` be a principal ideal domain with field of fractions `K`, and let `L` and `M` be full
`R`-lattices in a `K`-vector space `V`. Both meet every subspace `U` of `V` in a full lattice of `U`
(`Submodule.isFullLattice_comap`). These two intersections are free of the same rank, so a linear
automorphism of `U` carries one to the other.

## Main result

* `Submodule.exists_linearEquiv_forall_coe_mem_iff`: two full lattices meet a subspace in lattices
  that are conjugate under its linear automorphisms.
-/

public section

namespace Submodule

variable {R K V : Type*} [CommRing R] [IsPrincipalIdealRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- **Two full lattices have conjugate intersections with every subspace.** Over a principal ideal
domain, let `L` and `M` be full lattices in `V` and `U` a `K`-subspace of `V`. Then there is a
linear automorphism of `U` that carries `L ∩ U` to `M ∩ U`, because both are full lattices in
`U`. -/
theorem exists_linearEquiv_forall_coe_mem_iff (L M : Submodule R V) [L.IsFullLattice K]
    [M.IsFullLattice K] (U : Submodule K V) :
    ∃ φ : U ≃ₗ[K] U, ∀ v : U, (φ v : V) ∈ M ↔ (v : V) ∈ L := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain _
  have := isFullLattice_comap L U.subtype U.injective_subtype
  have := isFullLattice_comap M U.subtype U.injective_subtype
  have := IsLattice.free K (L.comap (U.subtype.restrictScalars R))
  have := IsLattice.free K (M.comap (U.subtype.restrictScalars R))
  obtain ⟨e⟩ := nonempty_linearEquiv_of_isFullLattice K (L.comap (U.subtype.restrictScalars R))
    (M.comap (U.subtype.restrictScalars R))
  refine ⟨e.extendOfIsFullLattice, fun v ↦ ⟨fun h ↦ ?_, e.extendOfIsFullLattice_apply_mem⟩⟩
  simpa using e.extendOfIsFullLattice_symm_apply_mem (K := K) h

end Submodule

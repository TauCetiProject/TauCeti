/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
import TauCeti.Algebra.BigOperators.Group.Finset.Defs
import TauCeti.LinearAlgebra.Pi

/-!
# Elementary divisors of direct sums of lattices

The multiset of signed elementary divisors of a direct sum of lattice pairs
is the sum of their multisets, both for two pairs
(`Submodule.latticeElementaryDivisors_prod`) and for a finite family
(`Submodule.latticeElementaryDivisors_pi`). The ranks may vary between summands,
and neither lattice in a pair has to contain the other.
-/

public section

namespace Submodule
open Module

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

variable {V W : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
    [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]
    (L M : Submodule R V) (N P : Submodule R W)
    [L.IsFullLattice K] [M.IsFullLattice K] [N.IsFullLattice K] [P.IsFullLattice K]

/-- The elementary divisors of a binary direct sum are the multiset sum of the two types. -/
@[simp] theorem latticeElementaryDivisors_prod :
    (L.prod N).latticeElementaryDivisors K (M.prod P) =
      L.latticeElementaryDivisors K M + N.latticeElementaryDivisors K P := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, _, h, hc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  obtain ⟨a', b', c', _, h', hc'⟩ := N.exists_basis_latticeElementaryDivisors P ht (K := K)
  rw [latticeElementaryDivisors_eq_of_basis _ _ ht
    ((b.prod b').map (L.prodEquiv N).symm) ((c.prod c').map (M.prodEquiv P).symm)
    (Sum.elim a a'), h, h']
  · simp only [← Finset.sum_multiset_map_singleton, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
  · rintro (i | j) <;>
      simp [Basis.prod_apply, hc, hc']

/-- For a finite family of lattice pairs the elementary divisors of the direct sum
are obtained by taking all the elementary divisors of the summands with multiplicity. -/
@[simp] theorem latticeElementaryDivisors_pi {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, Module K (V i)]
    [∀ i, IsScalarTower R K (V i)] (L M : ∀ i, Submodule R (V i))
    [∀ i, (L i).IsFullLattice K] [∀ i, (M i).IsFullLattice K] :
    (pi Set.univ L).latticeElementaryDivisors K (pi Set.univ M) =
      ∑ i, (L i).latticeElementaryDivisors K (M i) := by
  classical
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  choose a b c _ h hc using fun i ↦
    (L i).exists_basis_latticeElementaryDivisors (M i) ht (K := K)
  rw [latticeElementaryDivisors_eq_of_basis _ _ ht
    ((Pi.basis b).map (piEquiv L).symm) ((Pi.basis c).map (piEquiv M).symm)
    (fun p ↦ a p.1 p.2)]
  · simp only [h, ← Finset.sum_multiset_map_singleton, Fintype.sum_sigma]
  · rintro ⟨i, j⟩
    funext k
    by_cases hk : k = i
    · subst k
      simp [Pi.basis_apply, hc]
    · simp [Pi.basis_apply, Pi.single_eq_of_ne hk]

end Submodule

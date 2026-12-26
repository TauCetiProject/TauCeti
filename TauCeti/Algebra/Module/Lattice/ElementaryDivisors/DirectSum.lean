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

Taking direct sums concatenates the multisets of signed elementary divisors.
This applies to lattices of different ranks and does not require either lattice in
a pair to contain the other. The proof combines adapted bases as in
`Submodule.latticeElementaryDivisors_map₂_tensorProductMk`.

Conversely, `Submodule.exists_basis_of_latticeElementaryDivisors_eq` gives a simultaneous
equivalence of any two lattice pairs with the same type. This gives cancellation of a
common summand even when the given equivalence mixes the summands.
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
theorem latticeElementaryDivisors_prod :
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
theorem latticeElementaryDivisors_pi {ι : Type*} [Fintype ι] {V : ι → Type*}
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

/-- The multiset of signed elementary divisors classifies ordered pairs of full lattices
up to a simultaneous linear equivalence of their ambient spaces. -/
theorem latticeElementaryDivisors_eq_iff_exists_linearEquiv :
    L.latticeElementaryDivisors K M = N.latticeElementaryDivisors K P ↔
      ∃ e : V ≃ₗ[K] W, L.map (e.toLinearMap.restrictScalars R) = N ∧
        M.map (e.toLinearMap.restrictScalars R) = P := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨a, b, c, _, ha, hc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
    obtain ⟨b', c', hc'⟩ := exists_basis_of_latticeElementaryDivisors_eq ht (h.symm.trans ha)
    have := IsLattice.free K L
    have := IsLattice.free K M
    let e := LinearEquiv.extendOfIsFullLattice (K := K) (b.equiv b' (Equiv.refl _))
    let f := LinearEquiv.extendOfIsFullLattice (K := K) (c.equiv c' (Equiv.refl _))
    have hef : e = f := by
      apply LinearEquiv.toLinearMap_injective
      apply (c.extendOfIsFullLattice K).ext
      intro i
      simp only [LinearEquiv.coe_toLinearMap, Basis.extendOfIsFullLattice_apply, f,
        LinearEquiv.extendOfIsFullLattice_apply, Basis.equiv_apply, Equiv.refl_apply]
      rw [hc, map_smul, hc']
      simp [e]
    refine ⟨e, LinearEquiv.extendOfIsFullLattice_map _, ?_⟩
    rw [hef]
    exact LinearEquiv.extendOfIsFullLattice_map _
  · rintro ⟨e, hL, hM⟩
    rw [← latticeElementaryDivisors_map L M e]
    simp only [hL, hM]

/-- A common summand cancels from a simultaneous equivalence of lattice pairs.
The given equivalence need not respect the direct sum decompositions. -/
theorem exists_linearEquiv_of_map_prod_eq
    {U : Type*} [AddCommGroup U] [Module R U] [Module K U] [IsScalarTower R K U]
    (A B : Submodule R U) [A.IsFullLattice K] [B.IsFullLattice K]
    (f : (V × U) ≃ₗ[K] (W × U))
    (h₁ : (L.prod A).map (f.toLinearMap.restrictScalars R) = N.prod A)
    (h₂ : (M.prod B).map (f.toLinearMap.restrictScalars R) = P.prod B) :
    ∃ e : V ≃ₗ[K] W, L.map (e.toLinearMap.restrictScalars R) = N ∧
      M.map (e.toLinearMap.restrictScalars R) = P := by
  have h := (latticeElementaryDivisors_eq_iff_exists_linearEquiv K _ _ _ _).mpr ⟨f, h₁, h₂⟩
  rw [latticeElementaryDivisors_prod, latticeElementaryDivisors_prod, add_left_inj] at h
  exact (latticeElementaryDivisors_eq_iff_exists_linearEquiv K L M N P).mp h

end Submodule

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.DiscreteValuationRing.ElementaryDivisors
public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.Module.Submodule.Quotient.Diagonal
import TauCeti.Algebra.Order.Group.Multiset

/-!
# Recovering relative elementary divisors from the two lattice quotients

For full lattices `L` and `M` over a discrete valuation ring, the cyclic summands of
`L / (L ∩ M)` record the positive elementary divisors of the pair. Swapping the
lattices recovers the negatives. Both quotients are needed when neither lattice
contains the other.
-/

public section

open Module IsLocalRing TauCeti.IsDiscreteValuationRing

namespace Module.Basis

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} {ι : Type*}

variable [Finite ι] {t : R} (ht : Irreducible t)
    (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V))

/-- In adapted bases for two lattices, the quotient of the first by the intersection
is the product of the cyclic modules with the positive parts of the signed exponents.
A nonpositive exponent gives a zero module. -/
noncomputable def quotientComapSubtypeEquiv (ht' : Irreducible t)
    (h' : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V)) :
    (L ⧸ M.comap L.subtype) ≃ₗ[R] ∀ i, R ⧸ maximalIdeal R ^ (a i).toNat :=
  (Submodule.quotEquivOfEq _ _
      (b.comap_subtype_eq_span_pow_toNat_smul (t := t) c a h')).trans
    ((b.quotientSpanSMulEquiv fun i ↦ t ^ (a i).toNat).trans
      (LinearEquiv.piCongrRight fun i ↦
        Submodule.quotEquivOfEq _ _ (ht'.span_pow_eq_maximalIdeal_pow (a i).toNat)))

@[simp]
theorem quotientComapSubtypeEquiv_mk_apply (x : L) (i : ι) :
    b.quotientComapSubtypeEquiv c a ht h (Submodule.Quotient.mk x) i =
      Ideal.Quotient.mk _ (b.repr x i) := by
  simp only [quotientComapSubtypeEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    quotientSpanSMulEquiv_mk_apply, LinearEquiv.piCongrRight_apply]
  simp only [← Ideal.Quotient.mk_eq_mk, Submodule.quotEquivOfEq_mk]

end Module.Basis

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} {ι : Type*}

variable (K) (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K]

/-- Passing to the quotient of the first lattice by the intersection discards
exactly the nonpositive elementary divisors. -/
theorem elementaryDivisors_quotient_comap_subtype :
    elementaryDivisors R (L ⧸ M.comap L.subtype) =
      ((L.latticeElementaryDivisors K M).map Int.toNat).filter (0 < ·) := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, he, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  rw [elementaryDivisors_eq_of_linearEquiv (b.quotientComapSubtypeEquiv c a ht h),
    he, Multiset.map_map]
  rfl

/-- The length of the quotient by the intersection is the sum of the positive
parts of the signed exponents, counted with multiplicity. -/
theorem length_quotient_comap_subtype :
    Module.length R (L ⧸ M.comap L.subtype) =
      ((L.latticeElementaryDivisors K M).map Int.toNat).sum := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, -, he, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  rw [(b.quotientComapSubtypeEquiv c a ht h).length_eq, length_pi_quotient_pow_maximalIdeal, he,
    Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- The relative length index equals the sum of the signed elementary divisors. -/
theorem lengthIndex_eq_sum_latticeElementaryDivisors :
    L.lengthIndex M = (L.latticeElementaryDivisors K M).sum := by
  rw [lengthIndex_def, length_quotient_comap_subtype K L M, length_quotient_comap_subtype K M L,
    latticeElementaryDivisors_swap (K := K) L M, ENat.toNat_natCast, ENat.toNat_natCast,
    Multiset.sum_map_toNat_sub_sum_map_toNat_neg]

/-- Recover all signed elementary divisors from the two finite-length quotients.
The common rank determines how many zero exponents must be added. -/
theorem latticeElementaryDivisors_eq_map_add_map_add_replicate :
    L.latticeElementaryDivisors K M =
      (elementaryDivisors R (L ⧸ M.comap L.subtype)).map Nat.cast +
      (elementaryDivisors R (M ⧸ L.comap M.subtype)).map (fun n : ℕ ↦ -(n : ℤ)) +
      Multiset.replicate (finrank K V - (elementaryDivisors R (L ⧸ M.comap L.subtype)).card -
        (elementaryDivisors R (M ⧸ L.comap M.subtype)).card) 0 := by
  set p := elementaryDivisors R (L ⧸ M.comap L.subtype)
  set q := elementaryDivisors R (M ⧸ L.comap M.subtype)
  have he : L.latticeElementaryDivisors K M =
      p.map Nat.cast + q.map (fun n : ℕ ↦ -(n : ℤ)) +
        Multiset.replicate ((L.latticeElementaryDivisors K M).count 0) 0 := by
    unfold p q
    rw [elementaryDivisors_quotient_comap_subtype K L M,
      elementaryDivisors_quotient_comap_subtype K M L,
      latticeElementaryDivisors_swap (K := K) L M]
    exact Multiset.eq_map_toNat_add_map_neg_toNat_add_replicate _
  have hc := congrArg Multiset.card he
  rw [card_latticeElementaryDivisors, Multiset.card_add, Multiset.card_add,
    Multiset.card_map, Multiset.card_map, Multiset.card_replicate] at hc
  rwa [show finrank K V - p.card - q.card = (L.latticeElementaryDivisors K M).count 0 by omega]

/-- Suppose `L / (L ∩ M)` and `M / (L ∩ M)` are finite products of copies of the residue
field indexed by `ι` and `κ`, respectively. The elementary divisors of the pair are `1`
with multiplicity `Fintype.card ι`, `-1` with multiplicity `Fintype.card κ`, and `0` for the
remaining rank. -/
theorem latticeElementaryDivisors_eq_replicate_add_of_linearEquiv
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : (L ⧸ M.comap L.subtype) ≃ₗ[R] (ι → R ⧸ maximalIdeal R))
    (g : (M ⧸ L.comap M.subtype) ≃ₗ[R] (κ → R ⧸ maximalIdeal R)) :
    L.latticeElementaryDivisors K M =
      Multiset.replicate (Fintype.card ι) 1 + Multiset.replicate (Fintype.card κ) (-1) +
        Multiset.replicate (finrank K V - Fintype.card ι - Fintype.card κ) 0 := by
  simpa only [f.elementaryDivisors_eq_replicate_one,
    g.elementaryDivisors_eq_replicate_one,
    Multiset.map_replicate, Multiset.card_replicate, Nat.cast_one] using
    latticeElementaryDivisors_eq_map_add_map_add_replicate K L M

end Submodule

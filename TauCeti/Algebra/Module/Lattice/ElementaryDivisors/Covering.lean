/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors.Chain
public import TauCeti.Algebra.Module.Lattice.LengthIndex
import TauCeti.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Fintype.Fiber.Basic

/-!
# Steps of length one between lattices

Let `R` be a discrete valuation ring with maximal ideal `𝔪` and fraction field `K`, and let `L` and
`M` be full lattices in a `K`-vector space `V`. This file reads the relation `M ⋖ L`, that is,
`M ≤ L` with `L / M` of length one, off the elementary divisors of `(L, M)`, and determines the
chains `M ⋖ N ⋖ L` of two such steps.

By `TauCeti.Algebra.Module.Lattice.ElementaryDivisors`, the elementary divisors are nonnegative
exactly when `M ≤ L`, they are at most `1` exactly when `𝔪 L ≤ M`, and their sum is the index
`Submodule.lengthIndex L M`. Hence `M ⋖ L` holds exactly when `(L, M)` is bounded by the vector
`(1, 0, …, 0)`, and the pairs bounded by `(2, 0, …, 0)` are those with `M ≤ L` of index `2`. For
the two bounds `(1, 0, …, 0)`, whose sum is `(2, 0, …, 0)`, the chains of
`Submodule.IsTypeLE.exists_between` are the lattices `N` with `M ⋖ N ⋖ L`. The number of these `N`
is not determined by the bound `(2, 0, …, 0)`, that is, by the index `2` alone:

* if `𝔪 L` is not contained in `M`, so that `L / M` is cyclic, then `N = M + 𝔪 L` is the only
  possibility (`Submodule.eq_sup_maximalIdeal_smul_of_covBy_of_covBy`);
* if `V` is a plane and `M = 𝔪 L`, then the possible `N` are the lines of the residue plane
  `L / 𝔪 L`, so they form a projective line over the residue field `κ`. This is
  `Submodule.covByCovByEquivProjectivization` in `TauCeti.RingTheory.LocalRing.CovBy`. It applies
  because the residue plane, in the form `κ ⊗[R] L`, has dimension `2` by
  `Submodule.IsFullLattice.finrank_residueField_tensorProduct`.

For a plane these are the only two cases: the elementary divisors are `0, 2` in the first and `1, 1`
in the second. So, for a plane, the map sending a chain of two steps of length one to its end points
is onto the pairs `M ≤ L` of index `2`, but it is not injective. The first case is
`Submodule.existsUnique_covBy_covBy`, for submodules of an arbitrary module over a local ring; this
file states it in terms of elementary divisors.

## Main results

* `Submodule.isTypeLE_single_iff`, `Submodule.isTypeLE_single_one_iff_covBy`: the bounds
  `(n, 0, …, 0)` and `(1, 0, …, 0)`.
* `Submodule.existsUnique_covBy_covBy_of_latticeElementaryDivisors_eq`: existence and uniqueness of
  the intermediate lattice in the cyclic case.

## References

* P. Scholze, J. Weinstein, *Berkeley Lectures on p-adic Geometry*, Annals of Mathematics Studies
  207 (2020), Lecture 20, Definition 20.4.2 and Proposition 20.4.5, for convolution of Schubert
  varieties at a common leg, whose fibres for `GL₂` are described by these chains.
-/

public section

open IsLocalRing Module TauCeti
open scoped Pointwise

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} [L.IsFullLattice K] [M.IsFullLattice K]

/-- For `n : ℕ`, the pair `(L, M)` is bounded by the vector with the single nonzero entry `n`
exactly when `M` is a sublattice of `L` of index `n`. -/
theorem isTypeLE_single_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank K V) (i : ι) (n : ℕ) :
    L.IsTypeLE K M (Pi.single i (n : ℤ)) ↔ M ≤ L ∧ lengthIndex L M = n := by
  obtain ⟨a, ha⟩ := Multiset.exists_map_univ_eq (X := ι) (L.latticeElementaryDivisors K M)
    (by simp [hι])
  rw [isTypeLE_iff_majorizes ha.symm, majorizes_single_iff n.cast_nonneg,
    ← forall_latticeElementaryDivisors_nonneg_iff K, lengthIndex_eq_sum_latticeElementaryDivisors K,
    ← ha, Finset.sum_map_val]
  simp [Pi.le_def]

/-- The pair `(L, M)` is bounded by the vector `(1, 0, …, 0)` exactly when `M` is a maximal
proper submodule of `L`, that is, when `M ≤ L` and `L / M` has length one. -/
theorem isTypeLE_single_one_iff_covBy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank K V) (i : ι) :
    L.IsTypeLE K M (Pi.single i 1) ↔ M ⋖ L := by
  rw [covBy_iff_le_and_lengthIndex_eq_one]
  exact_mod_cast isTypeLE_single_iff hι i 1

/-- A step of length one has exactly one elementary divisor equal to one, with all others
zero. Thus the bound in `isTypeLE_single_one_iff_covBy` determines the entire multiset. -/
theorem latticeElementaryDivisors_eq_single_one_iff_covBy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι = finrank K V) (i : ι) :
    L.latticeElementaryDivisors K M = Finset.univ.val.map (Pi.single i (1 : ℤ)) ↔ M ⋖ L := by
  rw [← isTypeLE_single_one_iff_covBy hι i]
  refine ⟨isTypeLE_of_latticeElementaryDivisors_eq, ?_⟩
  rw [isTypeLE_iff]
  rintro ⟨a, ha, h⟩
  obtain ⟨hn, hs⟩ := (majorizes_single_iff (zero_le_one' ℤ)).mp h
  have hnat : ∑ k, (a k).toNat = 1 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sum, Nat.cast_one, ← hs]
    exact Finset.sum_congr rfl fun k _ ↦ Int.toNat_of_nonneg (hn k)
  obtain ⟨j, hj⟩ := Fintype.exists_eq_ite_of_sum_eq_one hnat
  have he : a = Pi.single i (1 : ℤ) ∘ Equiv.swap j i := by
    funext k
    have hk : Equiv.swap j i k = i ↔ k = j := by rw [← Equiv.eq_symm_apply]; simp
    rw [← Int.toNat_of_nonneg (show 0 ≤ a k from hn k), hj]
    simp [Pi.single_apply, hk, apply_ite]
  rw [ha, he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Reversing a step of length one gives a single elementary divisor of minus one. -/
theorem latticeElementaryDivisors_eq_single_neg_one_iff_covBy {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hι : Fintype.card ι = finrank K V) (i : ι) :
    L.latticeElementaryDivisors K M = Finset.univ.val.map (Pi.single i (-1 : ℤ)) ↔ L ⋖ M := by
  rw [← latticeElementaryDivisors_eq_single_one_iff_covBy hι i,
    ← (Multiset.map_injective (neg_injective (G := ℤ))).eq_iff,
    ← latticeElementaryDivisors_swap, Multiset.map_map]
  simp [Pi.single_apply, apply_ite]

/-- If one elementary divisor of `(L, M)` is `2` and all others are `0`, then there is exactly one
submodule `N` with `M ⋖ N ⋖ L`. It is `M + 𝔪 L`, by
`Submodule.eq_sup_maximalIdeal_smul_of_covBy_of_covBy`. -/
theorem existsUnique_covBy_covBy_of_latticeElementaryDivisors_eq {m : ℕ}
    (h : L.latticeElementaryDivisors K M = 2 ::ₘ Multiset.replicate m 0) :
    ∃! N : Submodule R V, M ⋖ N ∧ N ⋖ L := by
  refine existsUnique_covBy_covBy ((forall_latticeElementaryDivisors_nonneg_iff K).1 ?_) ?_ ?_
  · simp +contextual [h, Multiset.mem_replicate]
  · simp [lengthIndex_eq_sum_latticeElementaryDivisors K, h]
  · simp [← forall_latticeElementaryDivisors_le_one_iff K, h]

end Submodule

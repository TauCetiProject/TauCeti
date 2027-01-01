/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.ElementaryDivisors
public import TauCeti.GroupTheory.BruhatTits.LatticeClass
import TauCeti.GroupTheory.BruhatTits.LatticeClass.Tree

/-!
# Elementary divisors of representatives of lattice classes

Let `O` be a discrete valuation ring with fraction field `K`. For two full `O`-lattices
in a `K`-vector space, their relative elementary divisors determine whether their
homothety classes coincide or are adjacent in the lattice graph.

## Main results

* `TauCeti.LatticeClass.mk_eq_mk_iff_latticeElementaryDivisors`: the classes coincide
  exactly when all the elementary divisors are equal to one integer.
* `TauCeti.LatticeClass.graph_adj_mk_iff_latticeElementaryDivisors`: the classes are
  adjacent exactly when the elementary divisors take two consecutive values, both attained.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter II, §1.1.
* P. Garrett, *Buildings and Classical Groups*, Chapman & Hall (1997), §19.1.
-/

public section

open scoped Pointwise
open IsLocalRing (maximalIdeal)
open Submodule

namespace TauCeti.LatticeClass

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup V] [Module O V] [Module K V]
  [IsScalarTower O K V] {L M : fullLattices O K V}

/-- Two full lattices have the same class exactly when their relative elementary divisors
are constant. This includes the empty multiset in dimension zero. -/
theorem mk_eq_mk_iff_latticeElementaryDivisors :
    mk L = mk M ↔ ∃ n : ℤ, ∀ d ∈ (L : Submodule O V).latticeElementaryDivisors K M, d = n := by
  obtain ⟨t, π, ht, hπ, -⟩ := exists_units_maximalIdeal_smul_eq O K V
  rw [eq_comm, mk_eq_mk_iff_exists_zpow ht hπ]
  refine exists_congr fun n ↦ ?_
  rw [← latticeElementaryDivisors_eq_replicate_iff ht hπ, Multiset.eq_replicate]
  simp only [card_latticeElementaryDivisors, true_and]

/-- Two full lattices represent adjacent classes exactly when all their relative elementary
divisors lie between `n` and `n + 1` for some integer `n`, and both bounds occur. -/
theorem graph_adj_mk_iff_latticeElementaryDivisors :
    (graph O K V).Adj (mk L) (mk M) ↔
      ∃ n : ℤ, (∀ d ∈ (L : Submodule O V).latticeElementaryDivisors K M,
        n ≤ d ∧ d ≤ n + 1) ∧ n ∈ (L : Submodule O V).latticeElementaryDivisors K M ∧
        n + 1 ∈ (L : Submodule O V).latticeElementaryDivisors K M := by
  obtain ⟨t, π, ht, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq O K V
  let D := (L : Submodule O V).latticeElementaryDivisors K M
  have lower (n : ℤ) : (M : Submodule O V) ≤ π ^ n • (L : Submodule O V) ↔
      ∀ d ∈ D, n ≤ d := (forall_le_latticeElementaryDivisors_iff ht hπ).symm
  have upper (n : ℤ) : π ^ n • (L : Submodule O V) ≤ (M : Submodule O V) ↔
      ∀ d ∈ D, d ≤ n := (forall_latticeElementaryDivisors_le_iff ht hπ).symm
  have bounds (n : ℤ) :
      maximalIdeal O • (π ^ n • (L : Submodule O V)) < M ∧
        (M : Submodule O V) < π ^ n • (L : Submodule O V) ↔
      (∀ d ∈ D, n ≤ d ∧ d ≤ n + 1) ∧ n ∈ D ∧ n + 1 ∈ D := by
    have shift : maximalIdeal O • (π ^ n • (L : Submodule O V)) =
        π ^ (n + 1) • (L : Submodule O V) := by
      rw [h𝔪, ← mul_smul, mul_comm π (π ^ n), zpow_add_one]
    rw [shift]
    simp only [lt_iff_le_not_ge, upper (n + 1), lower (n + 1), lower n, upper n]
    constructor
    · rintro ⟨⟨hu, h₁⟩, ⟨hl, h₂⟩⟩
      push Not at h₁ h₂
      obtain ⟨i, hi, hi'⟩ := h₁
      obtain ⟨j, hj, hj'⟩ := h₂
      have ei : i = n := by specialize hl i hi; omega
      have ej : j = n + 1 := by specialize hu j hj; omega
      exact ⟨fun d hd ↦ ⟨hl d hd, hu d hd⟩, ei ▸ hi, ej ▸ hj⟩
    · rintro ⟨h, hi, hj⟩
      exact ⟨⟨fun d hd ↦ (h d hd).2, fun he ↦ by specialize he n hi; omega⟩,
        ⟨fun d hd ↦ (h d hd).1, fun he ↦ by specialize he (n + 1) hj; omega⟩⟩
  rw [graph_adj_mk_right_iff]
  constructor
  · rintro ⟨N, hN, h⟩
    obtain ⟨n, hn⟩ := (mk_eq_mk_iff_exists_zpow ht hπ).mp hN
    rw [hn] at h
    exact ⟨n, (bounds n).mp h⟩
  · rintro ⟨n, h⟩
    refine ⟨π ^ n • L, mk_smul _ _, ?_⟩
    rw [SubMulAction.val_smul]
    exact (bounds n).mpr h

end TauCeti.LatticeClass

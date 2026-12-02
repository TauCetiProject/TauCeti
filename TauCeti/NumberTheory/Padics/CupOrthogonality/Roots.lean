/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.RootsOfUnity
public import TauCeti.NumberTheory.Padics.CupOrthogonality.TameType

/-!
# Tame types from roots of unity in `PadicAlgCl p`

When `PadicAlgCl p` is a compatible `O`-algebra (`IsScalarTower ℤ_[p] O (PadicAlgCl p)`), any
predicate `K` on `O[X]` that holds whenever a polynomial vanishes on a finite set `S` of at most
`N` roots of unity of orders `p ^ a - 1` (`1 ≤ a ≤ r`) is a tame type for `(p, r, N * r)`
(`TauCeti.Padics.CupOrthogonality.isTameType_of_roots`).

For the definitions `lcmPowSubOne` and `IsTameType` and their basic API without importing
`PadicAlgCl`, see `TauCeti/NumberTheory/Padics/CupOrthogonality/TameType.lean`.

## Main results

* `TauCeti.Padics.CupOrthogonality.isTameType_of_roots`: any polynomial predicate holding on all
  polynomials vanishing on a finite set `S` (`S.card ≤ N`) of `(p ^ a - 1)`-th roots of unity
  (`1 ≤ a ≤ r`) in `PadicAlgCl p` is a tame type for `(p, r, N * r)`.

## Provenance

`isTameType_of_roots` is adapted from `New.Selmer.isTameType_of_roots` in
`grh/src/New/Congruences/LocalLoss/LocalLattices.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
proved directly via `minpoly ℤ_[p] ζ` and `IsIntegrallyClosed` without auxiliary Witt vectors.
-/

public section

noncomputable section

open scoped Polynomial

namespace TauCeti.Padics.CupOrthogonality

/-- **Tame types from roots of unity.** Let `O` be a commutative `ℤ_[p]`-algebra such that
`PadicAlgCl p` is an `O`-algebra compatible with `ℤ_[p]` (`IsScalarTower ℤ_[p] O (PadicAlgCl p)`),
and let `S` be a finite set of at most `N` elements of `PadicAlgCl p`, each satisfying
`y ^ (p ^ a - 1) = 1` for some `1 ≤ a ≤ r`. Any predicate `K` on `O[X]` that holds for every
polynomial vanishing on `S` is a tame type for `(p, r, N * r)`. -/
theorem isTameType_of_roots {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Algebra ℤ_[p] O]
    [Algebra O (PadicAlgCl p)] [IsScalarTower ℤ_[p] O (PadicAlgCl p)]
    {r N : ℕ} (S : Finset (PadicAlgCl p)) (hcard : S.card ≤ N)
    (hS : ∀ y ∈ S, ∃ a ∈ Finset.Icc 1 r, y ^ (p ^ a - 1) = 1)
    {K : O[X] → Prop} (hK : ∀ Q : O[X], (∀ y ∈ S, Polynomial.aeval y Q = 0) → K Q) :
    IsTameType p r (N * r) K := by
  refine (isTameType_iff p r (N * r) K).mpr ⟨hK _ fun y hy ↦ ?_, ?_⟩
  · obtain ⟨a, ha, hy_pow⟩ := hS y hy
    simp [pow_lcmPowSubOne_eq_one ha hy_pow]
  · obtain ⟨q, hq_monic, hq_deg, hq_zero⟩ :=
      PadicAlgCl.exists_monic_natDegree_le_forall_aeval_eq_zero_of_pow_prime_pow_sub_one_eq_one S hS
    refine ⟨q, hq_monic, hq_deg.trans (Nat.mul_le_mul_right r hcard), hK _ fun y hy ↦ ?_⟩
    rw [Polynomial.aeval_map_algebraMap]
    exact hq_zero y hy

end TauCeti.Padics.CupOrthogonality

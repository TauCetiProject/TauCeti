/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.Valuation.Composite.Basic
public import TauCeti.RingTheory.Valuation.Independent.Approximation
public import TauCeti.RingTheory.Valuation.Independent.Topology
import TauCeti.RingTheory.Valuation.Discrete.Basic

/-!
# Examples of independent and dependent valuations

* For distinct primes `p` and `q`, the `p`-adic and `q`-adic valuations of `ℚ` are independent, and
  they induce different topologies.
* Consequently rational numbers can be approximated `p`-adically at finitely many primes `p` at
  once.
* On the Laurent series field `k⸨X⸩`, the composite of the `X`-adic valuation with a valuation of
  its residue field induces the same topology as the `X`-adic valuation. For `k = ℚ_[p]` and the
  `p`-adic valuation of the residue field `ℚ_[p]` this is the composed valuation of `ℚ_[p]⸨X⸩`.
-/

public section

open Valuation WithZero
open scoped LaurentSeries

namespace TauCeti.Examples.IndependentValuations

/-- The `p`-adic valuation of `ℚ` is nontrivial. -/
theorem isNontrivial_padicValuation (p : ℕ) [Fact p.Prime] :
    (Rat.padicValuation p).IsNontrivial := by
  have := IsRankOneDiscrete.of_surjective (Rat.surjective_padicValuation p)
  infer_instance

/-- The `p`-adic and `q`-adic valuations of `ℚ` are independent for `p ≠ q`. -/
theorem codisjoint_padicValuation {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    Codisjoint (Rat.padicValuation p).valuationSubring (Rat.padicValuation q).valuationSubring := by
  have := IsRankOneDiscrete.of_surjective (Rat.surjective_padicValuation p)
  refine ValuationSubring.codisjoint_of_not_le fun hle ↦ ?_
  -- `p⁻¹` is integral at `q` and not at `p`.
  have hq : (p : ℚ)⁻¹ ∈ (Rat.padicValuation q).valuationSubring := by
    rw [mem_valuationSubring_iff, Rat.padicValuation_le_one_iff,
      Rat.inv_natCast_den_of_pos (Fact.out : p.Prime).pos,
      Nat.prime_dvd_prime_iff_eq Fact.out Fact.out]
    exact hpq.symm
  have hp := hle hq
  rw [mem_valuationSubring_iff, Rat.padicValuation_le_one_iff,
    Rat.inv_natCast_den_of_pos (Fact.out : p.Prime).pos] at hp
  exact hp dvd_rfl

/-- The `p`-adic and `q`-adic topologies of `ℚ` are different for `p ≠ q`. -/
example {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    (Rat.padicValuation p).subgroups_basis.topology ≠
      (Rat.padicValuation q).subgroups_basis.topology :=
  fun h ↦ (subgroups_basis_topology_eq_iff (isNontrivial_padicValuation p)).mp h
    (codisjoint_padicValuation hpq)

/-- For finitely many distinct primes `p i`, rational numbers `a i` can be approximated by a single
rational number to any `p i`-adic precision. -/
example {ι : Type*} [Finite ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hp : p.Injective) (a : ι → ℚ)
    (n : ι → ℕ) :
    ∃ x : ℚ, ∀ i, Rat.padicValuation (p i) (x - a i) < Rat.padicValuation (p i) (p i ^ n i) :=
  exists_forall_sub_lt_of_pairwise_codisjoint (fun i ↦ Rat.padicValuation (p i))
    (fun i ↦ isNontrivial_padicValuation (p i))
    (fun _ _ hij ↦ codisjoint_padicValuation (hp.ne hij)) a (fun i ↦ (p i : ℚ) ^ n i)
    fun _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime _).ne_zero)

/-- The composite of the `X`-adic valuation of `k⸨X⸩` with a valuation of its residue field induces
the `X`-adic topology. -/
example (k : Type*) [Field k]
    (U : ValuationSubring (IsLocalRing.ResidueField
      ((PowerSeries.idealX k).valuation k⸨X⸩).valuationSubring)) :
    (((PowerSeries.idealX k).valuation k⸨X⸩).valuationSubring.comapResidue
        U).valuation.subgroups_basis.topology =
      ((PowerSeries.idealX k).valuation k⸨X⸩).subgroups_basis.topology := by
  refine subgroups_basis_topology_eq_of_le ?_ inferInstance
  rw [ValuationSubring.valuationSubring_valuation]
  exact ValuationSubring.comapResidue_le

end TauCeti.Examples.IndependentValuations

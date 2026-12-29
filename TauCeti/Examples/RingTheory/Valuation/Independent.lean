/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.RingTheory.LaurentSeries.Valuation.Ring
public import TauCeti.RingTheory.Valuation.Composite.Basic
public import TauCeti.RingTheory.Valuation.Independent.Approximation
public import TauCeti.RingTheory.Valuation.Independent.Topology
import TauCeti.NumberTheory.Padics.PadicNumbers

/-!
# Examples of independent and dependent valuations

* For distinct primes `p` and `q`, the `p`-adic and `q`-adic valuations of `ℚ` are independent, by
  `Rat.codisjoint_valuationSubring_padicValuation`, and they induce different topologies.
* Consequently rational numbers can be approximated `p`-adically at finitely many primes `p` at
  once.
* On the Laurent series field `k⸨X⸩`, the composite of the `X`-adic valuation with a valuation of
  its residue field induces the same topology as the `X`-adic valuation. In particular this holds
  on `ℚ_[p]⸨X⸩` for the composite of the `X`-adic valuation with the `p`-adic valuation of its
  residue field `ℚ_[p]`.
-/

public section

open IsLocalRing Valuation
open scoped LaurentSeries PowerSeries

namespace TauCeti.Examples.IndependentValuations

/-- The `p`-adic and `q`-adic topologies of `ℚ` are different for `p ≠ q`. -/
example {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    (Rat.padicValuation p).subgroups_basis.topology ≠
      (Rat.padicValuation q).subgroups_basis.topology :=
  fun h ↦ (subgroups_basis_topology_eq_iff inferInstance).mp h
    (Rat.codisjoint_valuationSubring_padicValuation hpq)

/-- For finitely many distinct primes `p i`, rational numbers `a i` can be approximated by a single
rational number to any `p i`-adic precision. -/
example {ι : Type*} [Finite ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hp : p.Injective) (a : ι → ℚ)
    (n : ι → ℕ) :
    ∃ x : ℚ, ∀ i, Rat.padicValuation (p i) (x - a i) < Rat.padicValuation (p i) (p i ^ n i) :=
  exists_forall_sub_lt_of_pairwise_codisjoint (fun i ↦ Rat.padicValuation (p i))
    (fun _ ↦ inferInstance)
    (fun _ _ hij ↦ Rat.codisjoint_valuationSubring_padicValuation (hp.ne hij)) a
    (fun i ↦ (p i : ℚ) ^ n i)
    fun _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime _).ne_zero)

/-- The composite of the `X`-adic valuation of `k⸨X⸩` with a valuation of its residue field induces
the `X`-adic topology. -/
theorem subgroups_basis_topology_comapResidue_idealX (k : Type*) [Field k]
    (U : ValuationSubring (ResidueField ((PowerSeries.idealX k).valuation k⸨X⸩).valuationSubring)) :
    (((PowerSeries.idealX k).valuation k⸨X⸩).valuationSubring.comapResidue
        U).valuation.subgroups_basis.topology =
      ((PowerSeries.idealX k).valuation k⸨X⸩).subgroups_basis.topology := by
  refine subgroups_basis_topology_eq_of_le ?_ inferInstance
  rw [ValuationSubring.valuationSubring_valuation]
  exact ValuationSubring.comapResidue_le

/-- On `ℚ_[p]⸨X⸩`, the composite of the `X`-adic valuation with the `p`-adic valuation of its
residue field `ℚ_[p]` induces the `X`-adic topology. The residue field is identified with `ℚ_[p]` by
the constant coefficient of a power series. -/
example (p : ℕ) [Fact p.Prime] :
    (((PowerSeries.idealX ℚ_[p]).valuation ℚ_[p]⸨X⸩).valuationSubring.comapResidue
        ((Padic.mulValuation (p := p)).valuationSubring.comap
          (LaurentSeries.residueFieldValuationSubringEquiv ℚ_[p] :
            _ →+* ℚ_[p]))).valuation.subgroups_basis.topology =
      ((PowerSeries.idealX ℚ_[p]).valuation ℚ_[p]⸨X⸩).subgroups_basis.topology :=
  subgroups_basis_topology_comapResidue_idealX _ _

end TauCeti.Examples.IndependentValuations

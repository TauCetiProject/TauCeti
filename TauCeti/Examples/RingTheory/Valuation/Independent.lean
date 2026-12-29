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
import TauCeti.NumberTheory.Padics.PadicNumbers
import TauCeti.RingTheory.Valuation.Discrete.Basic
import TauCeti.RingTheory.Valuation.Independent.Basic

/-!
# Examples of independent and dependent valuations

* For distinct primes `p` and `q`, the `p`-adic and `q`-adic valuations of `ℚ` are independent, and
  they induce different topologies.
* Consequently rational numbers can be approximated `p`-adically at finitely many primes `p` at
  once.
* On the Laurent series field `k⸨X⸩`, the composite of the `X`-adic valuation with a valuation of
  its residue field induces the same topology as the `X`-adic valuation. In particular this holds
  on `ℚ_[p]⸨X⸩` for the composite of the `X`-adic valuation with the `p`-adic valuation of its
  residue field `ℚ_[p]`.
-/

public section

open IsLocalRing Valuation WithZero
open scoped LaurentSeries PowerSeries

namespace TauCeti.Examples.IndependentValuations

/-- The `p`-adic and `q`-adic valuations of `ℚ` are independent for `p ≠ q`. -/
theorem codisjoint_padicValuation {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    Codisjoint (Rat.padicValuation p).valuationSubring (Rat.padicValuation q).valuationSubring := by
  have := IsRankOneDiscrete.of_surjective (Rat.surjective_padicValuation p)
  refine ValuationSubring.codisjoint_of_not_le fun hle ↦ ?_
  -- `p⁻¹` is integral at `q` and not at `p`.
  have hmem (r : ℕ) [Fact r.Prime] :
      (p : ℚ)⁻¹ ∈ (Rat.padicValuation r).valuationSubring ↔ ¬r ∣ p := by
    rw [mem_valuationSubring_iff, Rat.padicValuation_le_one_iff,
      Rat.inv_natCast_den_of_pos (Fact.out : p.Prime).pos]
  have hq : ¬q ∣ p := (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).not.mpr hpq.symm
  exact (hmem p).mp (hle ((hmem q).mpr hq)) dvd_rfl

/-- The `p`-adic and `q`-adic topologies of `ℚ` are different for `p ≠ q`. -/
example {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    (Rat.padicValuation p).subgroups_basis.topology ≠
      (Rat.padicValuation q).subgroups_basis.topology :=
  fun h ↦ (subgroups_basis_topology_eq_iff inferInstance).mp h
    (codisjoint_padicValuation hpq)

/-- For finitely many distinct primes `p i`, rational numbers `a i` can be approximated by a single
rational number to any `p i`-adic precision. -/
example {ι : Type*} [Finite ι] (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hp : p.Injective) (a : ι → ℚ)
    (n : ι → ℕ) :
    ∃ x : ℚ, ∀ i, Rat.padicValuation (p i) (x - a i) < Rat.padicValuation (p i) (p i ^ n i) :=
  exists_forall_sub_lt_of_pairwise_codisjoint (fun i ↦ Rat.padicValuation (p i))
    (fun _ ↦ inferInstance)
    (fun _ _ hij ↦ codisjoint_padicValuation (hp.ne hij)) a (fun i ↦ (p i : ℚ) ^ n i)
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

/-- The residue field of the `X`-adic valuation of `k⸨X⸩` is `k`, by the constant coefficient of a
power series. -/
private theorem exists_residueField_idealX_equiv (k : Type*) [Field k] :
    ∃ e : ResidueField ((PowerSeries.idealX k).valuation k⸨X⸩).valuationSubring ≃+* k,
      ∀ (f : k⟦X⟧) (hf : (f : k⸨X⸩) ∈ ((PowerSeries.idealX k).valuation k⸨X⸩).valuationSubring),
        e (residue _ ⟨f, hf⟩) = PowerSeries.constantCoeff f := by
  set A := ((PowerSeries.idealX k).valuation k⸨X⸩).valuationSubring
  have hA (x : k⸨X⸩) : x ∈ A ↔ ∃ f : k⟦X⟧, (f : k⸨X⸩) = x := by
    rw [mem_valuationSubring_iff, ← LaurentSeries.valuation_def,
      LaurentSeries.val_le_one_iff_eq_coe]
  let φ : k⟦X⟧ →+* A :=
    (HahnSeries.ofPowerSeries ℤ k).codRestrict A.toSubring fun f ↦ (hA f).mpr ⟨f, rfl⟩
  have hφ : Function.Bijective φ :=
    ⟨fun f g h ↦ HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦
      ((hA x).mp hx).imp fun _ hf ↦ Subtype.ext hf⟩
  let ψ : k⟦X⟧ ≃+* A := RingEquiv.ofBijective φ hφ
  refine ⟨(ResidueField.mapEquiv ψ.symm).trans PowerSeries.residueFieldOfPowerSeries, fun f hf ↦ ?_⟩
  have hψf : (⟨f, hf⟩ : A) = ψ f := Subtype.ext rfl
  have hψs : (ψ.symm : A →+* k⟦X⟧) (ψ f) = f := by simp
  rw [RingEquiv.trans_apply, hψf, ResidueField.mapEquiv_apply, ResidueField.map_residue, hψs]
  -- `residueFieldOfPowerSeries` is defined by factoring `constantCoeff` through the quotient.
  rfl

/-- On `ℚ_[p]⸨X⸩`, the composite of the `X`-adic valuation with the `p`-adic valuation of its
residue field `ℚ_[p]` induces the `X`-adic topology. The residue field is identified with `ℚ_[p]` by
the constant coefficient of a power series. -/
example (p : ℕ) [Fact p.Prime] :
    ∃ e : ResidueField ((PowerSeries.idealX ℚ_[p]).valuation ℚ_[p]⸨X⸩).valuationSubring ≃+* ℚ_[p],
      (∀ (f : ℚ_[p]⟦X⟧) (hf : (f : ℚ_[p]⸨X⸩) ∈
          ((PowerSeries.idealX ℚ_[p]).valuation ℚ_[p]⸨X⸩).valuationSubring),
        e (residue _ ⟨f, hf⟩) = PowerSeries.constantCoeff f) ∧
      (((PowerSeries.idealX ℚ_[p]).valuation ℚ_[p]⸨X⸩).valuationSubring.comapResidue
          ((Padic.mulValuation (p := p)).valuationSubring.comap
            (e : _ →+* ℚ_[p]))).valuation.subgroups_basis.topology =
        ((PowerSeries.idealX ℚ_[p]).valuation ℚ_[p]⸨X⸩).subgroups_basis.topology :=
  let ⟨e, he⟩ := exists_residueField_idealX_equiv ℚ_[p]
  ⟨e, he, subgroups_basis_topology_comapResidue_idealX _ _⟩

end TauCeti.Examples.IndependentValuations

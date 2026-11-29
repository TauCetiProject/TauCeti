/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.GroupTheory.Divisible.Classification
public import TauCeti.GroupTheory.Divisible.MaxDivisible
public import TauCeti.NumberTheory.Padics.PruferQuotient

/-!
# Classification of divisible abelian groups using p-adic quotients

A divisible abelian group is a direct sum of copies of `ℚ` and of `ℚ_p/ℤ_p`.
The multiplicities are indexed by bases of its torsion-free quotient and its `p`-torsion.
This also classifies the maximal divisible subgroup of an arbitrary abelian group. Conversely,
an arbitrary decomposition into rational and p-adic quotient copies determines both
multiplicities as the corresponding module ranks.

## Main results

* `TauCeti.nonempty_addEquiv_rat_padicQuotientSum`: classification of divisible groups.
* `TauCeti.nonempty_addEquiv_maxDivisible_rat_padicQuotientSum`: classification of the maximal
  divisible subgroup, retaining the caller's scalar structures and bases.
* `TauCeti.lift_rank_quotient_torsion_eq_of_addEquiv_rat_padicQuotientSum` and
  `TauCeti.lift_rank_torsionBy_eq_of_addEquiv_rat_padicQuotientSum`: recover the rational and
  p-primary multiplicities from any p-adic quotient decomposition.
-/

public section

namespace TauCeti

open scoped AddSubgroup DirectSum

private noncomputable def pruferSumEquivPadicQuotientSum {ι : Nat.Primes → Type*} :
    (⨁ p : Nat.Primes, (ι p →₀ prufer p)) ≃+
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))) :=
  DirectSum.congrAddEquiv fun p ↦
    Finsupp.mapRange.addEquiv (ratCirclePrimaryEquivPadicQuotient p)

/-- **Classification of divisible abelian groups in the p-adic quotient model.** Rational
copies are indexed by a basis of the torsion-free quotient, and copies of `ℚ_p/ℤ_p` by a basis
of the `p`-torsion. -/
theorem nonempty_addEquiv_rat_padicQuotientSum {A ι₀ : Type*} [AddCommGroup A]
    [DivisibleBy A ℕ] [Module ℚ (A ⧸ AddCommGroup.torsion A)]
    [∀ p : Nat.Primes, Module (ZMod p) A[(p : ℤ)]] {ι : Nat.Primes → Type*}
    (b₀ : Module.Basis ι₀ ℚ (A ⧸ AddCommGroup.torsion A))
    (b : ∀ p : Nat.Primes, Module.Basis (ι p) (ZMod p) A[(p : ℤ)]) :
    Nonempty (A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])))) := by
  obtain ⟨e⟩ := nonempty_addEquiv_rat_pruferSum b₀ b
  exact ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _) pruferSumEquivPadicQuotientSum)⟩

/-- The maximal divisible subgroup of an arbitrary abelian group has a p-adic quotient
decomposition indexed by the caller's bases of its torsion-free quotient and `p`-torsion.
No divisibility assumption on the ambient group is needed. -/
theorem nonempty_addEquiv_maxDivisible_rat_padicQuotientSum {A ι₀ : Type*} [AddCommGroup A]
    [Module ℚ (AddCommGroup.maxDivisible A ⧸
      AddCommGroup.torsion (AddCommGroup.maxDivisible A))]
    [∀ p : Nat.Primes, Module (ZMod p) (AddCommGroup.maxDivisible A)[(p : ℤ)]]
    {ι : Nat.Primes → Type*}
    (b₀ : Module.Basis ι₀ ℚ (AddCommGroup.maxDivisible A ⧸
      AddCommGroup.torsion (AddCommGroup.maxDivisible A)))
    (b : ∀ p : Nat.Primes,
      Module.Basis (ι p) (ZMod p) (AddCommGroup.maxDivisible A)[(p : ℤ)]) :
    Nonempty (AddCommGroup.maxDivisible A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])))) := by
  obtain ⟨_⟩ := AddSubgroup.isDivisible_iff_nonempty_divisibleBy.mp
    (AddCommGroup.isDivisible_maxDivisible A)
  exact nonempty_addEquiv_rat_padicQuotientSum b₀ b

universe u v w

/-- In any p-adic quotient decomposition, the number of rational copies is the dimension of
the torsion-free quotient. -/
theorem lift_rank_quotient_torsion_eq_of_addEquiv_rat_padicQuotientSum
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    [Module ℚ (A ⧸ AddCommGroup.torsion A)]
    (e : A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])))) :
    Cardinal.lift.{v} (Module.rank ℚ (A ⧸ AddCommGroup.torsion A)) =
      Cardinal.lift.{u} (Cardinal.mk ι₀) :=
  lift_rank_quotient_torsion_eq_of_addEquiv_rat_pruferSum
    (e.trans (AddEquiv.prodCongr (AddEquiv.refl _) pruferSumEquivPadicQuotientSum.symm))

/-- In any p-adic quotient decomposition, the number of copies at `p` is the dimension of the
`p`-torsion of the original group. -/
theorem lift_rank_torsionBy_eq_of_addEquiv_rat_padicQuotientSum
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    (p : Nat.Primes) [Module (ZMod p) A[(p : ℤ)]]
    (e : A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ q : Nat.Primes, (ι q →₀ ℚ_[q] ⧸ (1 : Submodule ℤ_[q] ℚ_[q])))) :
    Cardinal.lift.{w} (Module.rank (ZMod p) A[(p : ℤ)]) =
      Cardinal.lift.{u} (Cardinal.mk (ι p)) :=
  lift_rank_torsionBy_eq_of_addEquiv_rat_pruferSum p
    (e.trans (AddEquiv.prodCongr (AddEquiv.refl _) pruferSumEquivPadicQuotientSum.symm))

end TauCeti

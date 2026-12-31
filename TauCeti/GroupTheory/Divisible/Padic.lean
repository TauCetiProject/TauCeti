/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

For a p-primary group with surjective multiplication by p, use
`IsAddPGroup.exists_addEquiv_padicQuotientPrimarySum` to prescribe a basis of the p-torsion
and identify each basis line with the unique cyclic subgroup of order p in the corresponding
summand. Without a chosen basis, `IsAddPGroup.exists_nonempty_addEquiv_padicQuotientPrimarySum`
gives a decomposition with an index type in the same universe as the group.

## Main results

* `Module.Basis.exists_addEquiv_rat_padicQuotientSum`: classification of divisible groups.
* `Module.Basis.exists_addEquiv_maxDivisible_rat_padicQuotientSum`: classification of the maximal
  divisible subgroup, with summands labelled by the caller's basis index types.
* `IsAddPGroup.exists_addEquiv_padicQuotientPrimarySum`: classification with a prescribed basis.
* `IsAddPGroup.exists_nonempty_addEquiv_padicQuotientPrimarySum`: basis-free classification.
* `AddEquiv.lift_rank_torsionBy_eq_lift_mk_of_padicQuotientPrimarySum`: recover the primary
  multiplicity.
* `AddEquiv.lift_rank_quotient_torsion_eq_lift_mk_of_padicQuotient` and
  `AddEquiv.lift_rank_torsionBy_eq_lift_mk_of_padicQuotient`: recover the rational and
  p-primary multiplicities from any p-adic quotient decomposition.
-/

public section

namespace TauCeti

open scoped _root_.AddSubgroup DirectSum

private noncomputable def pruferSumEquivPadicQuotientSum {ι : Nat.Primes → Type*} :
    (⨁ p : Nat.Primes, (ι p →₀ ratCirclePrimaryComponent p)) ≃+
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))) :=
  DFinsupp.mapRange.addEquiv fun p ↦
    Finsupp.mapRange.addEquiv (ratCirclePrimaryEquivPadicQuotient p)

/-- **Classification of divisible abelian groups in the p-adic quotient model.** Rational
copies are indexed by a basis of the torsion-free quotient, and copies of `ℚ_p/ℤ_p` by a basis
of the `p`-torsion. The rational projection and the inverse on canonical cyclic generators
agree with these bases. -/
theorem _root_.Module.Basis.exists_addEquiv_rat_padicQuotientSum {A ι₀ : Type*} [AddCommGroup A]
    [IsDivisibleBy A ℕ] [Module ℚ (A ⧸ AddCommGroup.torsion A)]
    [∀ p : Nat.Primes, Module (ZMod p) A[(p : ℤ)]] {ι : Nat.Primes → Type*}
    (b₀ : Module.Basis ι₀ ℚ (A ⧸ AddCommGroup.torsion A))
    (b : ∀ p : Nat.Primes, Module.Basis (ι p) (ZMod p) A[(p : ℤ)]) :
    ∃ e : A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))),
      (∀ x : A, (e x).1 = b₀.repr (QuotientAddGroup.mk x)) ∧
      ∀ (p : Nat.Primes) (i : ι p) (a : ZMod p),
        e.symm (0, DirectSum.of _ p (Finsupp.single i
          (Submodule.Quotient.mk ((a.val : ℚ_[p]) / p)))) =
          ((a • b p i : A[(p : ℤ)]) : A) := by
  classical
  obtain ⟨e, heQ, heT⟩ := b₀.exists_addEquiv_rat_pruferSum b
  let E := pruferSumEquivPadicQuotientSum (ι := ι)
  have hprod (x : (ι₀ →₀ ℚ) × (⨁ p : Nat.Primes, (ι p →₀ ratCirclePrimaryComponent p))) :
      AddEquiv.prodCongr (AddEquiv.refl _) E x = (x.1, E x.2) := rfl
  have hprod_symm
      (x : (ι₀ →₀ ℚ) × (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])))) :
      (AddEquiv.prodCongr (AddEquiv.refl _) E).symm x = (x.1, E.symm x.2) := rfl
  have hE (p : Nat.Primes) (i : ι p) (a : ZMod p) :
      E (DirectSum.of _ p
        (Finsupp.single i
          (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self (p : ℕ) one_ne_zero) a))) =
        DirectSum.of _ p (Finsupp.single i
          (Submodule.Quotient.mk ((a.val : ℚ_[p]) / p))) := by
    simp only [E, pruferSumEquivPadicQuotientSum]
    have hmap := DFinsupp.mapRange_single
      (f := fun (q : Nat.Primes) (x : ι q →₀ ratCirclePrimaryComponent q) ↦
        Finsupp.mapRange.addEquiv (ratCirclePrimaryEquivPadicQuotient q) x)
      (hf := fun q ↦ map_zero (Finsupp.mapRange.addEquiv
        (ratCirclePrimaryEquivPadicQuotient q)))
      (i := p) (b := Finsupp.single i
        (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self (p : ℕ) one_ne_zero) a))
    refine hmap.trans ?_
    exact congrArg (DirectSum.of _ p) (by
      rw [Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_single,
        ratCirclePrimaryEquivPadicQuotient_toRatCirclePrimaryComponent])
  refine ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _) E), ?_, fun p i a ↦ ?_⟩
  · intro x
    simpa only [AddEquiv.trans_apply, hprod] using heQ x
  · simp only [AddEquiv.symm_trans_apply, hprod_symm]
    rw [← hE, AddEquiv.symm_apply_apply]
    exact heT p i a

/-- The maximal divisible subgroup of an arbitrary abelian group has a p-adic quotient
decomposition indexed by the caller's bases of its torsion-free quotient and `p`-torsion.
No divisibility assumption on the ambient group is needed. -/
theorem _root_.Module.Basis.exists_addEquiv_maxDivisible_rat_padicQuotientSum
    {A ι₀ : Type*} [AddCommGroup A]
    [Module ℚ (AddCommGroup.maxDivisible A ⧸
      AddCommGroup.torsion (AddCommGroup.maxDivisible A))]
    [∀ p : Nat.Primes, Module (ZMod p) (AddCommGroup.maxDivisible A)[(p : ℤ)]]
    {ι : Nat.Primes → Type*}
    (b₀ : Module.Basis ι₀ ℚ (AddCommGroup.maxDivisible A ⧸
      AddCommGroup.torsion (AddCommGroup.maxDivisible A)))
    (b : ∀ p : Nat.Primes,
      Module.Basis (ι p) (ZMod p) (AddCommGroup.maxDivisible A)[(p : ℤ)]) :
    ∃ e : AddCommGroup.maxDivisible A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))),
      (∀ x : AddCommGroup.maxDivisible A,
        (e x).1 = b₀.repr (QuotientAddGroup.mk x)) ∧
      ∀ (p : Nat.Primes) (i : ι p) (a : ZMod p),
        e.symm (0, DirectSum.of _ p (Finsupp.single i
          (Submodule.Quotient.mk ((a.val : ℚ_[p]) / p)))) =
          ((a • b p i : (AddCommGroup.maxDivisible A)[(p : ℤ)]) :
            AddCommGroup.maxDivisible A) := by
  have := AddSubgroup.isDivisible_iff_isDivisibleBy.mp
    (AddCommGroup.isDivisible_maxDivisible A)
  exact b₀.exists_addEquiv_rat_padicQuotientSum b

universe u v w

/-- In any p-adic quotient decomposition, the number of rational copies is the dimension of
the torsion-free quotient. -/
theorem _root_.AddEquiv.lift_rank_quotient_torsion_eq_lift_mk_of_padicQuotient
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    [Module ℚ (A ⧸ AddCommGroup.torsion A)]
    (e : A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])))) :
    Cardinal.lift.{v} (Module.rank ℚ (A ⧸ AddCommGroup.torsion A)) =
      Cardinal.lift.{u} (Cardinal.mk ι₀) :=
  AddEquiv.lift_rank_quotient_torsion_eq_lift_mk
    (e.trans (AddEquiv.prodCongr (AddEquiv.refl _) pruferSumEquivPadicQuotientSum.symm))

/-- In any p-adic quotient decomposition, the number of copies at `p` is the dimension of the
`p`-torsion of the original group. -/
theorem _root_.AddEquiv.lift_rank_torsionBy_eq_lift_mk_of_padicQuotient
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    (e : A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ q : Nat.Primes, (ι q →₀ ℚ_[q] ⧸ (1 : Submodule ℤ_[q] ℚ_[q]))))
    (p : Nat.Primes) [Module (ZMod p) A[(p : ℤ)]] :
    Cardinal.lift.{w} (Module.rank (ZMod p) A[(p : ℤ)]) =
      Cardinal.lift.{u} (Cardinal.mk (ι p)) :=
  AddEquiv.lift_rank_torsionBy_eq_lift_mk
    (e.trans (AddEquiv.prodCongr (AddEquiv.refl _) pruferSumEquivPadicQuotientSum.symm)) p

/-- A p-primary group with surjective multiplication by p is a direct sum of p-adic quotients,
indexed by a basis of its p-torsion. The inverse identifies the unique subgroup of order p
in each summand with the corresponding basis line, sending the class of `1 / p` to the
associated basis vector. -/
theorem _root_.IsAddPGroup.exists_addEquiv_padicQuotientPrimarySum {p : ℕ} [Fact p.Prime]
    {A ι : Type*} [AddCommGroup A] [Module (ZMod p) A[(p : ℤ)]]
    (hA : IsAddPGroup p A) (hpdiv : Function.Surjective (fun x : A ↦ p • x))
    (b : Module.Basis ι (ZMod p) A[(p : ℤ)]) :
    ∃ e : A ≃+ (ι →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])),
      ∀ (i : ι) (a : ZMod p),
        e.symm (Finsupp.single i (Submodule.Quotient.mk ((a.val : ℚ_[p]) / p))) =
          ((a • b i : A[(p : ℤ)]) : A) := by
  have := (hA.isDivisibleBy_iff_surjective_nsmul (Fact.out : p.Prime).ne_zero).mpr hpdiv
  obtain ⟨e, he⟩ := hA.exists_addEquiv_ratCirclePrimarySum b
  let E := Finsupp.mapRange.addEquiv (ι := ι) (ratCirclePrimaryEquivPadicQuotient p)
  refine ⟨e.trans E, fun i a ↦ ?_⟩
  rw [← ratCirclePrimaryEquivPadicQuotient_toRatCirclePrimaryComponent p
    (dvd_pow_self (p : ℕ) one_ne_zero),
    AddEquiv.symm_trans_apply]
  have h : E (Finsupp.single i
    (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self (p : ℕ) one_ne_zero) a)) =
      Finsupp.single i (ratCirclePrimaryEquivPadicQuotient p
        (ZMod.toRatCirclePrimaryComponent p (dvd_pow_self (p : ℕ) one_ne_zero) a)) := by
    simp [E, Finsupp.mapRange.addEquiv_apply, Finsupp.mapRange_single]
  rw [← h, AddEquiv.symm_apply_apply]
  exact he i a

/-- Every p-primary group with surjective multiplication by p admits a p-adic quotient
decomposition whose index type lies in the universe of the original group. -/
theorem _root_.IsAddPGroup.exists_nonempty_addEquiv_padicQuotientPrimarySum
    {p : ℕ} [Fact p.Prime] {A : Type u} [AddCommGroup A]
    (hA : IsAddPGroup p A) (hpdiv : Function.Surjective (fun x : A ↦ p • x)) :
    ∃ ι : Type u, Nonempty (A ≃+ (ι →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))) := by
  let := _root_.AddSubgroup.torsionBy.zmodModule (A := A) (n := p)
  obtain ⟨s, ⟨b⟩⟩ := Module.Basis.exists_basis (K := ZMod p) (V := A[(p : ℤ)])
  obtain ⟨e, _⟩ := hA.exists_addEquiv_padicQuotientPrimarySum hpdiv b
  exact ⟨s, ⟨e⟩⟩

/-- Any decomposition of an abelian group into copies of the p-adic quotient determines
the index cardinality as the dimension of the p-torsion. -/
theorem _root_.AddEquiv.lift_rank_torsionBy_eq_lift_mk_of_padicQuotientPrimarySum
    {p : ℕ} [Fact p.Prime] {A : Type u} {ι : Type v} [AddCommGroup A]
    [Module (ZMod p) A[(p : ℤ)]]
    (e : A ≃+ (ι →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))) :
    Cardinal.lift.{v} (Module.rank (ZMod p) A[(p : ℤ)]) =
      Cardinal.lift.{u} (Cardinal.mk ι) :=
  AddEquiv.lift_rank_torsionBy_eq_lift_mk_of_ratCirclePrimarySum
    (e.trans (Finsupp.mapRange.addEquiv (ratCirclePrimaryEquivPadicQuotient p).symm))
    (Fact.out : p.Prime).one_lt

end TauCeti

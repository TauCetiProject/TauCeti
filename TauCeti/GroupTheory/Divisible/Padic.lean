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

## Main results

* `Module.Basis.exists_addEquiv_rat_padicQuotientSum`: classification of divisible groups.
* `Module.Basis.exists_addEquiv_maxDivisible_rat_padicQuotientSum`: classification of the maximal
  divisible subgroup, with summands labelled by the caller's basis index types.
* `AddEquiv.lift_rank_quotient_torsion_eq_rat_padicQuotientSum` and
  `AddEquiv.lift_rank_torsionBy_eq_rat_padicQuotientSum`: recover the rational and
  p-primary multiplicities from any p-adic quotient decomposition.
-/

public section

namespace TauCeti

open scoped AddSubgroup DirectSum

private noncomputable def pruferSumEquivPadicQuotientSum {ι : Nat.Primes → Type*} :
    (⨁ p : Nat.Primes, (ι p →₀ prufer p)) ≃+
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))) :=
  DFinsupp.mapRange.addEquiv fun p ↦
    Finsupp.mapRange.addEquiv (ratCirclePrimaryEquivPadicQuotient p)

private theorem padicQuotient_toPrufer (p : Nat.Primes) (a : ZMod p) :
    ratCirclePrimaryEquivPadicQuotient p (ZMod.toPrufer p a) =
      Submodule.Quotient.mk ((a.val : ℚ_[p]) / p) := by
  have hq : (((a.val : ℚ) / p : ℚ) : AddCircle (1 : ℚ)) ∈ prufer p := by
    rw [← ZMod.toRatAddCircle_apply]
    simpa only [ZMod.toPrufer_coe] using (ZMod.toPrufer p a).property
  have h : ZMod.toPrufer p a = ⟨_, hq⟩ :=
    Subtype.ext (by rw [ZMod.toPrufer_coe, ZMod.toRatAddCircle_apply])
  rw [h, ratCirclePrimaryEquivPadicQuotient_apply]
  simp only [Rat.cast_div, Rat.cast_natCast]

/-- **Classification of divisible abelian groups in the p-adic quotient model.** Rational
copies are indexed by a basis of the torsion-free quotient, and copies of `ℚ_p/ℤ_p` by a basis
of the `p`-torsion. The rational projection and the inverse on canonical cyclic generators
agree with these bases. -/
theorem _root_.Module.Basis.exists_addEquiv_rat_padicQuotientSum {A ι₀ : Type*} [AddCommGroup A]
    [DivisibleBy A ℕ] [Module ℚ (A ⧸ AddCommGroup.torsion A)]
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
  have hE (p : Nat.Primes) (i : ι p) (a : ZMod p) :
      E (DirectSum.of _ p (Finsupp.single i (ZMod.toPrufer p a))) =
        DirectSum.of _ p (Finsupp.single i
          (Submodule.Quotient.mk ((a.val : ℚ_[p]) / p))) := by
    have hmap := DFinsupp.mapRange_single
      (f := fun (q : Nat.Primes) (x : ι q →₀ prufer q) ↦
        Finsupp.mapRange.addEquiv (ratCirclePrimaryEquivPadicQuotient q) x)
      (hf := fun q ↦ map_zero (Finsupp.mapRange.addEquiv
        (ratCirclePrimaryEquivPadicQuotient q)))
      (i := p) (b := Finsupp.single i (ZMod.toPrufer p a))
    refine hmap.trans ?_
    change DirectSum.of
      (fun q : Nat.Primes ↦ ι q →₀ ℚ_[q] ⧸ (1 : Submodule ℤ_[q] ℚ_[q])) p
      (Finsupp.mapRange (ratCirclePrimaryEquivPadicQuotient p) (map_zero _)
        (Finsupp.single i (ZMod.toPrufer p a))) = _
    rw [Finsupp.mapRange_single, padicQuotient_toPrufer]
  refine ⟨e.trans (AddEquiv.prodCongr (AddEquiv.refl _) E), fun x ↦ heQ x,
    fun p i a ↦ ?_⟩
  change e.symm (0, E.symm _) = _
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
  obtain ⟨_⟩ := AddSubgroup.isDivisible_iff_nonempty_divisibleBy.mp
    (AddCommGroup.isDivisible_maxDivisible A)
  exact b₀.exists_addEquiv_rat_padicQuotientSum b

universe u v w

/-- In any p-adic quotient decomposition, the number of rational copies is the dimension of
the torsion-free quotient. -/
theorem _root_.AddEquiv.lift_rank_quotient_torsion_eq_rat_padicQuotientSum
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    [Module ℚ (A ⧸ AddCommGroup.torsion A)]
    (e : A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ p : Nat.Primes, (ι p →₀ ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])))) :
    Cardinal.lift.{v} (Module.rank ℚ (A ⧸ AddCommGroup.torsion A)) =
      Cardinal.lift.{u} (Cardinal.mk ι₀) :=
  AddEquiv.lift_rank_quotient_torsion_eq_rat_pruferSum
    (e.trans (AddEquiv.prodCongr (AddEquiv.refl _) pruferSumEquivPadicQuotientSum.symm))

/-- In any p-adic quotient decomposition, the number of copies at `p` is the dimension of the
`p`-torsion of the original group. -/
theorem _root_.AddEquiv.lift_rank_torsionBy_eq_rat_padicQuotientSum
    {A : Type u} {ι₀ : Type v} {ι : Nat.Primes → Type w} [AddCommGroup A]
    (e : A ≃+ (ι₀ →₀ ℚ) ×
      (⨁ q : Nat.Primes, (ι q →₀ ℚ_[q] ⧸ (1 : Submodule ℤ_[q] ℚ_[q]))))
    (p : Nat.Primes) [Module (ZMod p) A[(p : ℤ)]] :
    Cardinal.lift.{w} (Module.rank (ZMod p) A[(p : ℤ)]) =
      Cardinal.lift.{u} (Cardinal.mk (ι p)) :=
  AddEquiv.lift_rank_torsionBy_eq_rat_pruferSum
    (e.trans (AddEquiv.prodCongr (AddEquiv.refl _) pruferSumEquivPadicQuotientSum.symm)) p

end TauCeti

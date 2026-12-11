/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.FiniteField
public import TauCeti.AlgebraicGeometry.Frobenius.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

/-!
# Rank of iterated Frobenius

The iterated relative Frobenius of a smooth morphism in characteristic `p` is finite flat.
In relative dimension `d`, its `n`-fold iterate has rank `(p ^ d) ^ n`. Over a finite field
this gives rank `q ^ d` for the `q`-power Frobenius.

## References

* The Stacks Project, [Tag 0CC6](https://stacks.math.columbia.edu/tag/0CC6), Frobenii.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) {p : ℕ} [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

private theorem isIso_iterateRelativeFrobenius_zero :
    IsIso (f.iterateRelativeFrobenius p hS 0) := by
  rw [← isIso_comp_right_iff _ (f.iterateFrobeniusTwistZeroIso p hS).hom,
    iterateRelativeFrobenius_zero]
  infer_instance

private theorem isFinite_flat_iterateRelativeFrobenius [Smooth f] (n : ℕ) :
    IsFinite (f.iterateRelativeFrobenius p hS n) ∧ Flat (f.iterateRelativeFrobenius p hS n) := by
  induction n with
  | zero =>
    let := isIso_iterateRelativeFrobenius_zero f hS
    exact ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    let := ih.1
    let := ih.2
    rw [iterateRelativeFrobenius_succ]
    exact ⟨inferInstance, inferInstance⟩

/-- The iterated relative Frobenius of a smooth morphism is finite. -/
instance isFinite_iterateRelativeFrobenius_of_smooth [Smooth f] (n : ℕ) :
    IsFinite (f.iterateRelativeFrobenius p hS n) :=
  (isFinite_flat_iterateRelativeFrobenius f hS n).1

/-- The iterated relative Frobenius of a smooth morphism is flat. -/
instance flat_iterateRelativeFrobenius_of_smooth [Smooth f] (n : ℕ) :
    Flat (f.iterateRelativeFrobenius p hS n) :=
  (isFinite_flat_iterateRelativeFrobenius f hS n).2

/-- The `n`-fold relative Frobenius of a smooth morphism of relative dimension `d`
has constant rank `(p ^ d) ^ n`. -/
theorem finrank_iterateRelativeFrobenius_of_smoothOfRelativeDimension (d n : ℕ)
    [SmoothOfRelativeDimension d f] :
    (f.iterateRelativeFrobenius p hS n).finrank = fun _ ↦ (p ^ d) ^ n := by
  let := SmoothOfRelativeDimension.smooth d f
  induction n with
  | zero =>
    let := isIso_iterateRelativeFrobenius_zero f hS
    funext s
    simpa only [pow_zero, Pi.one_apply] using
      congrFun (f.iterateRelativeFrobenius p hS 0).finrank_eq_one_of_isIso s
  | succ n ih =>
    let e := f.iterateFrobeniusTwistSuccIso p hS n
    let g := pullback.snd f (S.iterateFrobenius p hS n)
    let : SmoothOfRelativeDimension d g := inferInstanceAs
      (SmoothOfRelativeDimension d (pullback.snd f (S.iterateFrobenius p hS n)))
    funext s
    obtain ⟨y, rfl⟩ := e.hom.surjective s
    rw [iterateRelativeFrobenius_succ, ← Category.assoc,
      finrank_comp_right_of_isIso _ e.hom,
      finrank_comp _ _ (fun z ↦ congrFun ih z),
      congrFun (finrank_relativeFrobenius_of_smoothOfRelativeDimension g hS d) y, pow_succ]

/-- Over a finite field of order `q`, the `q`-power Frobenius of a smooth scheme of
relative dimension `d` has constant rank `q ^ d`. -/
theorem finrank_qPowerFrobenius_of_smoothOfRelativeDimension
    {K : Type u} [Field K] [CharP K p] (π : X ⟶ Spec (CommRingCat.of K))
    (a : ℕ) (ha : Nat.card K = p ^ a) (d : ℕ) [SmoothOfRelativeDimension d π] :
    (qPowerFrobenius K π a ha).finrank = fun _ ↦ Nat.card K ^ d := by
  let := SmoothOfRelativeDimension.smooth d π
  let e := π.qPowerFrobeniusTwistIso p a ha
  funext x
  obtain ⟨y, rfl⟩ := e.hom.surjective x
  rw [← π.iterateRelativeFrobenius_qPowerFrobeniusTwistIso_hom p a ha,
    finrank_comp_right_of_isIso _ e.hom,
    congrFun (π.finrank_iterateRelativeFrobenius_of_smoothOfRelativeDimension _ d a) y,
    ha, ← pow_mul, ← pow_mul, Nat.mul_comm d a]

end AlgebraicGeometry.Scheme.Hom

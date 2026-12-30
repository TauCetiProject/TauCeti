/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.Sign
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.Unramified.Basic
public import TauCeti.NumberTheory.KTheory.Rat.SymbolGroup

import Mathlib.Data.DFinsupp.FiniteInfinite
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Integers
import TauCeti.RingTheory.Valuation.Surjective

/-!
# `K₂` of the rational numbers

By Matsumoto's theorem `K₂(ℚ)` is the symbol group of `ℚ`, which Tate's theorem computes. This file
states the result for the classical group `K₂(ℚ)`, the kernel of `St(ℚ) → GL_∞(ℚ)`. The tame symbols
at all primes fit into an exact sequence

`1 → K₂(ℤ) → K₂(ℚ) → ⨁ p, (ℤ/p)ˣ → 1`,

which is the localization sequence of `ℤ` in this degree. It is split by the sign homomorphism
`K₂(ℚ) → {±1} ≃ K₂(ℤ)`, so `K₂(ℚ)` is isomorphic to `{±1} × ⨁ p, (ℤ/p)ˣ`. In particular `K₂(ℚ)` is
infinite, while `K₂(ℤ)` has order two.

## Main definitions

* `TauCeti.AlgebraicK2.ratTotalTameHom`: the tame symbols `K₂(ℚ) → ⨁ p, (ZMod p)ˣ`.
* `TauCeti.AlgebraicK2.ratEquiv`: the isomorphism `K₂(ℚ) ≃ {±1} × ⨁ p, (ZMod p)ˣ` given by the sign
  and the tame symbols.
* `TauCeti.AlgebraicK2.ratEquivOdd`: the same with the sum over the odd primes.

## Main results

* `TauCeti.AlgebraicK2.ratTotalTameHom_apply`: the coordinates of the total tame symbol are the
  tame symbols `Valuation.algebraicK2TameSymbolHom` of the `p`-adic valuations.
* `TauCeti.AlgebraicK2.exact_map_intCast_ratTotalTameHom`: exactness of the sequence at `K₂(ℚ)`;
  `TauCeti.AlgebraicK2.ratTotalTameHom_eq_zero_iff` states it for a single element.
  Injectivity of `K₂(ℤ) → K₂(ℚ)` is `TauCeti.AlgebraicK2.map_intCast_injective`.
* `TauCeti.AlgebraicK2.ratTotalTameHom_apply_eq_zero_iff`: the coordinate at `p` of the total tame
  symbol is trivial exactly at the classes that are unramified at the `p`-adic valuation.
* `TauCeti.AlgebraicK2.unramifiedSubgroup_padicValuation`,
  `TauCeti.AlgebraicK2.unramifiedSubgroup_valuation_rat`: the classes of `K₂(ℚ)` that are
  unramified at every prime are those that come from `K₂(ℤ)`.
* `TauCeti.AlgebraicK2.ratTotalTameHom_surjective`: exactness at `⨁ p, (ZMod p)ˣ`.
* `K₂(ℚ)` is infinite.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §11,
  Theorem 11.6.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Application 6.5.1, p. 236.
-/

public section

noncomputable section

open scoped DirectSum

namespace TauCeti.AlgebraicK2

/-- The **total tame symbol** `K₂(ℚ) → ⨁ p, (ZMod p)ˣ`, whose coordinate at `p` is the tame symbol
of the `p`-adic valuation. It corresponds to `TauCeti.SymbolGroup.ratTotalTameHom` under
Matsumoto's theorem. -/
def ratTotalTameHom : Additive (AlgebraicK2 ℚ) →+ ⨁ p : Nat.Primes, Additive (ZMod p)ˣ :=
  SymbolGroup.ratTotalTameHom.comp (SymbolGroup.equivAlgebraicK2 ℚ).symm.toAddMonoidHom

/-- Matsumoto's isomorphism carries the total tame symbol of the symbol group to that of `K₂`. -/
@[simp]
theorem ratTotalTameHom_equivAlgebraicK2 (x : SymbolGroup ℚ) :
    ratTotalTameHom (SymbolGroup.equivAlgebraicK2 ℚ x) = SymbolGroup.ratTotalTameHom x := by
  simp [ratTotalTameHom]

/-- The coordinate at `p` of the total tame symbol of the Steinberg symbol `{a, b}` is the tame
symbol of `{a, b}` at `p`. -/
@[simp]
theorem ratTotalTameHom_steinbergSymbol (a b : ℚˣ) (h : Commute a b) (p : Nat.Primes) :
    ratTotalTameHom (.ofMul (steinbergSymbol a b h)) p =
      SymbolGroup.ratTameHom p (SymbolGroup.symbol a b) := by
  rw [← SymbolGroup.equivAlgebraicK2_symbol, ratTotalTameHom_equivAlgebraicK2,
    SymbolGroup.ratTotalTameHom_apply]

/-- The coordinate at `p` of the total tame symbol is the tame symbol
`Valuation.algebraicK2TameSymbolHom` of the `p`-adic valuation, with its residue field identified
with `ZMod p` by `Rat.residueFieldPadicValuationEquiv`. -/
theorem ratTotalTameHom_apply (x : Additive (AlgebraicK2 ℚ)) (p : Nat.Primes) :
    ratTotalTameHom x p = .ofMul (Units.map (Rat.residueFieldPadicValuationEquiv p : _ →* ZMod p)
      ((Rat.padicValuation p).algebraicK2TameSymbolHom x.toMul)) := by
  obtain ⟨y, rfl⟩ := (SymbolGroup.equivAlgebraicK2 ℚ).surjective x
  rw [ratTotalTameHom_equivAlgebraicK2, SymbolGroup.ratTotalTameHom_apply,
    SymbolGroup.ratTameHom_apply, Valuation.algebraicK2TameSymbolHom_equivAlgebraicK2]

/-- The coordinate at `p` of the total tame symbol of a class is trivial exactly when the class is
unramified at the `p`-adic valuation. -/
theorem ratTotalTameHom_apply_eq_zero_iff {x : Additive (AlgebraicK2 ℚ)} {p : Nat.Primes} :
    ratTotalTameHom x p = 0 ↔ (Rat.padicValuation p).algebraicK2TameSymbolHom x.toMul = 1 := by
  rw [ratTotalTameHom_apply, ofMul_eq_zero, map_eq_one_iff _
    (Units.map_injective (Rat.residueFieldPadicValuationEquiv p).injective)]

/-- The tame symbols of an element of `K₂(ℤ)` are trivial. -/
@[simp]
theorem ratTotalTameHom_map_intCast (x : AlgebraicK2 ℤ) :
    ratTotalTameHom (.ofMul (map (Int.castRingHom ℚ) x)) = 0 := by
  rcases eq_one_or_eq_steinbergSymbol_neg_one_neg_one_int x with rfl | rfl
  · simp
  · have h : .ofMul (map (Int.castRingHom ℚ) (steinbergSymbol (-1) (-1) (.refl _))) =
        SymbolGroup.equivAlgebraicK2 ℚ (SymbolGroup.symbol (-1) (-1)) := by
      simp
    rw [h, ratTotalTameHom_equivAlgebraicK2, ← AddMonoidHom.mem_ker,
      SymbolGroup.ker_ratTotalTameHom]
    exact AddSubgroup.mem_zmultiples _

/-- Every family of residues that is trivial at almost all primes is the family of tame symbols of
an element of `K₂(ℚ)`. -/
theorem ratTotalTameHom_surjective : Function.Surjective ratTotalTameHom := fun y ↦ by
  obtain ⟨x, hx⟩ := SymbolGroup.ratTotalTameHom_surjective y
  exact ⟨SymbolGroup.equivAlgebraicK2 ℚ x, by rw [ratTotalTameHom_equivAlgebraicK2, hx]⟩

/-- **`K₂` of the rational numbers** (Tate): the sign homomorphism and the tame symbols at all
primes form an isomorphism `K₂(ℚ) ≃ {±1} × ⨁ p, (ZMod p)ˣ`. -/
def ratEquiv :
    Additive (AlgebraicK2 ℚ) ≃+ Additive ℤˣ × ⨁ p : Nat.Primes, Additive (ZMod p)ˣ :=
  (SymbolGroup.equivAlgebraicK2 ℚ).symm.trans SymbolGroup.ratEquiv

@[simp]
theorem ratEquiv_apply (x : Additive (AlgebraicK2 ℚ)) :
    ratEquiv x = (.ofMul (signHom ℚ x.toMul), ratTotalTameHom x) := by
  obtain ⟨y, rfl⟩ := (SymbolGroup.equivAlgebraicK2 ℚ).surjective x
  simp [ratEquiv]

/-- The isomorphism `K₂(ℚ) ≃ {±1} × ⨁ p, (ZMod p)ˣ` sends `{-1, -1}` to the generator of the factor
`{±1}`. -/
@[simp]
theorem ratEquiv_symm_neg_one_zero :
    ratEquiv.symm (.ofMul (-1), 0) = .ofMul (steinbergSymbol (-1) (-1) (.refl _)) := by
  simp [ratEquiv]

/-- Under the isomorphism `K₂(ℚ) ≃ {±1} × ⨁ p, (ZMod p)ˣ`, the homomorphism `K₂(ℤ) → K₂(ℚ)` is the
inclusion of the first factor, identified with `K₂(ℤ)` by `TauCeti.AlgebraicK2.intEquiv`. -/
theorem ratEquiv_map_intCast (x : AlgebraicK2 ℤ) :
    ratEquiv (.ofMul (map (Int.castRingHom ℚ) x)) = (.ofMul (intEquiv x), 0) := by
  rw [ratEquiv_apply, toMul_ofMul, signHom_map_intCast, ratTotalTameHom_map_intCast]

/-- **Exactness of `K₂(ℤ) → K₂(ℚ) → ⨁ p, (ZMod p)ˣ`**: an element of `K₂(ℚ)` comes from `K₂(ℤ)`
exactly when its tame symbol at every prime is trivial. -/
theorem exact_map_intCast_ratTotalTameHom :
    Function.Exact (map (Int.castRingHom ℚ)).toAdditive ratTotalTameHom := by
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · refine ⟨.ofMul (intEquiv.symm (signHom ℚ y.toMul)), ratEquiv.injective ?_⟩
    rw [MonoidHom.toAdditive_apply_apply, toMul_ofMul, ratEquiv_map_intCast, ratEquiv_apply, hy,
      MulEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    rw [MonoidHom.toAdditive_apply_apply, ratTotalTameHom_map_intCast]

/-- An element of `K₂(ℚ)` has trivial tame symbol at every prime exactly when it comes from
`K₂(ℤ)`. -/
theorem ratTotalTameHom_eq_zero_iff {x : Additive (AlgebraicK2 ℚ)} :
    ratTotalTameHom x = 0 ↔ x.toMul ∈ (map (Int.castRingHom ℚ)).range := by
  obtain ⟨y, rfl⟩ := Additive.ofMul.surjective x
  rw [exact_map_intCast_ratTotalTameHom _, Set.mem_range, MonoidHom.mem_range, Additive.exists]
  simp only [MonoidHom.toAdditive_apply_apply, toMul_ofMul, EmbeddingLike.apply_eq_iff_eq]

/-- The unramified subgroup of `K₂(ℚ)` for the `p`-adic valuations at all primes `p` is the image of
`K₂(ℤ)`. -/
theorem unramifiedSubgroup_padicValuation :
    unramifiedSubgroup (fun p : Nat.Primes ↦ Rat.padicValuation p) =
      (map (Int.castRingHom ℚ)).range := by
  ext x
  rw [← toMul_ofMul x, ← ratTotalTameHom_eq_zero_iff, mem_unramifiedSubgroup_iff,
    DirectSum.ext_iff]
  simp only [DirectSum.zero_apply, ratTotalTameHom_apply_eq_zero_iff]

/-- The classes of `K₂(ℚ)` that are unramified at every prime of `ℤ` are those that come from
`K₂(ℤ)`. The ring `R` may be `ℤ` itself or the ring of integers of `ℚ`. -/
theorem unramifiedSubgroup_valuation_rat (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsIntegralClosure R ℤ ℚ] [IsFractionRing R ℚ] :
    unramifiedSubgroup (fun 𝔭 : IsDedekindDomain.HeightOneSpectrum R ↦ 𝔭.valuation ℚ) =
      (map (Int.castRingHom ℚ)).range := by
  rw [← unramifiedSubgroup_padicValuation,
    ← unramifiedSubgroup_comp_of_surjective _
      (Rat.HeightOneSpectrum.primesEquiv (R := R)).surjective]
  congr 1
  funext 𝔭
  exact Valuation.eq_of_isEquiv_of_surjective (𝔭.valuation_surjective ℚ)
    (Rat.surjective_padicValuation _) (Rat.HeightOneSpectrum.valuation_equiv_padicValuation 𝔭)

/-- **`K₂` of the rational numbers, over the odd primes**: the sign homomorphism and the tame
symbols at the odd primes form an isomorphism `K₂(ℚ) ≃ {±1} × ⨁ p ≠ 2, (ZMod p)ˣ`. -/
def ratEquivOdd : Additive (AlgebraicK2 ℚ) ≃+
    Additive ℤˣ × ⨁ p : {p : Nat.Primes // (p : ℕ) ≠ 2}, Additive (ZMod p.val)ˣ :=
  (SymbolGroup.equivAlgebraicK2 ℚ).symm.trans SymbolGroup.ratEquivOdd

@[simp]
theorem ratEquivOdd_apply_fst (x : Additive (AlgebraicK2 ℚ)) :
    (ratEquivOdd x).1 = .ofMul (signHom ℚ x.toMul) := by
  obtain ⟨y, rfl⟩ := (SymbolGroup.equivAlgebraicK2 ℚ).surjective x
  simp [ratEquivOdd]

@[simp]
theorem ratEquivOdd_apply_snd (x : Additive (AlgebraicK2 ℚ))
    (p : {p : Nat.Primes // (p : ℕ) ≠ 2}) : (ratEquivOdd x).2 p = ratTotalTameHom x p := by
  obtain ⟨y, rfl⟩ := (SymbolGroup.equivAlgebraicK2 ℚ).surjective x
  simp [ratEquivOdd]

/-- `K₂(ℚ)` is infinite: it maps onto the direct sum of the nontrivial groups `(ZMod p)ˣ` for the
infinitely many odd primes `p`. -/
instance : Infinite (AlgebraicK2 ℚ) := by
  have (p : {p : Nat.Primes // (p : ℕ) ≠ 2}) : Nontrivial (Additive (ZMod p.val)ˣ) := by
    have := Fact.mk (p.val.property.two_le.lt_of_ne' p.property)
    refine ⟨.ofMul (-1), 0, fun h ↦ ZMod.neg_one_ne_one (n := p.val) ?_⟩
    rw [← Units.val_one, ← Units.val_neg, ofMul_eq_zero.1 h]
  have : Infinite {p : Nat.Primes // (p : ℕ) ≠ 2} := by
    have h : {p : Nat.Primes | (p : ℕ) = 2}.Finite := Set.Subsingleton.finite fun p hp q hq ↦ by
      rw [Set.mem_ofPred_eq] at hp hq
      exact Subtype.ext (hp.trans hq.symm)
    simpa only [Set.compl_ofPred, Set.coe_ofPred] using h.infinite_compl.to_subtype
  have : Infinite (⨁ p : {p : Nat.Primes // (p : ℕ) ≠ 2}, Additive (ZMod p.val)ˣ) :=
    DFinsupp.infinite_of_left
  exact .of_surjective (fun x ↦ (ratEquivOdd (.ofMul x)).2)
    ((Prod.snd_surjective.comp ratEquivOdd.surjective).comp Additive.ofMul.surjective)

end TauCeti.AlgebraicK2

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Matsumoto.Isomorphism
public import TauCeti.RingTheory.MilnorK.Sign

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Integers

/-!
# The sign homomorphism on `K₂` of an ordered field, and `K₂(ℤ)`

For a linearly ordered field `F`, such as `ℚ` or `ℝ`, the pairing sending `(a, b)` to `-1` when `a`
and `b` are both negative, and to `1` otherwise, is bimultiplicative and trivial for `a + b = 1`. By
Matsumoto's theorem it defines the **sign homomorphism** `K₂(F) → {±1}`
(`TauCeti.AlgebraicK2.signHom`). For `F = ℝ` this is the real symbol, and composing it with the map
induced by an embedding `σ : F → ℝ` gives the symbol of a real place of a number field `F`.

The sign homomorphism takes the value `-1` on `{-1, -1}`. As `K₂(ℤ)` has no elements besides `1` and
`{-1, -1}`, this computes `K₂(ℤ)`: for every ordered field `F` the composite
`K₂(ℤ) → K₂(F) → {±1}` is an isomorphism, which does not depend on `F`. In particular `K₂(ℤ)` has
order two and is a direct factor of `K₂(F)`.

## Main definitions

* `TauCeti.AlgebraicK2.signHom F`: the sign homomorphism `K₂(F) → ℤˣ` of an ordered field.
* `TauCeti.AlgebraicK2.intEquiv`: the isomorphism `K₂(ℤ) ≃ ℤˣ`.

## Main results

* `TauCeti.AlgebraicK2.signHom_map`: the sign homomorphism is compatible with order embeddings of
  fields.
* `TauCeti.AlgebraicK2.signHom_map_intCast`: `TauCeti.AlgebraicK2.intEquiv` is the composite
  `K₂(ℤ) → K₂(F) → ℤˣ`, for every ordered field `F`.
* `TauCeti.AlgebraicK2.map_intCast_injective`: `K₂(ℤ) → K₂(R)` is injective for every ring `R` with
  a homomorphism to an ordered field.
* `TauCeti.AlgebraicK2.natCard_int`: `K₂(ℤ)` has two elements.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §10,
  Corollary 10.2, p. 81.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Examples 5.2.2 and 6.2.1.
-/

public section

noncomputable section

namespace TauCeti.AlgebraicK2

section Field

variable (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- The **sign homomorphism** `K₂(F) → {±1}` of a linearly ordered field, for instance `ℚ` or `ℝ`:
it sends the Steinberg symbol `{a, b}` to `-1` when `a` and `b` are both negative, and to `1`
otherwise. It corresponds to `TauCeti.SymbolGroup.signHom F` under Matsumoto's theorem. -/
def signHom : AlgebraicK2 F →* ℤˣ :=
  MonoidHom.toAdditive.symm
    ((SymbolGroup.signHom F).comp (SymbolGroup.equivAlgebraicK2 F).symm.toAddMonoidHom)

variable {F}

/-- Matsumoto's isomorphism carries the sign homomorphism of the symbol group to that of `K₂`. -/
@[simp]
theorem signHom_equivAlgebraicK2 (x : SymbolGroup F) :
    signHom F (SymbolGroup.equivAlgebraicK2 F x).toMul = (SymbolGroup.signHom F x).toMul := by
  simp [signHom]

/-- The sign homomorphism sends the Steinberg symbol `{a, b}` to `-1` when `a` and `b` are both
negative, and to `1` otherwise. -/
@[simp]
theorem signHom_steinbergSymbol (a b : Fˣ) (h : Commute a b) :
    signHom F (steinbergSymbol a b h) = if (a : F) < 0 ∧ (b : F) < 0 then -1 else 1 := by
  simpa using signHom_equivAlgebraicK2 (SymbolGroup.symbol a b)

/-- The sign homomorphism is onto `{±1}`. -/
theorem signHom_surjective : Function.Surjective (signHom F) := fun u ↦ by
  obtain ⟨x, hx⟩ := SymbolGroup.signHom_surjective (R := F) (.ofMul u)
  exact ⟨(SymbolGroup.equivAlgebraicK2 F x).toMul, by
    rw [signHom_equivAlgebraicK2, hx, toMul_ofMul]⟩

/-- The sign homomorphism is natural for monotone homomorphisms of ordered fields. -/
theorem signHom_map {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {f : F →+* E}
    (hf : Monotone f) (x : AlgebraicK2 F) : signHom E (map f x) = signHom F x := by
  obtain ⟨y, hy⟩ := (SymbolGroup.equivAlgebraicK2 F).surjective (.ofMul x)
  obtain rfl : (SymbolGroup.equivAlgebraicK2 F y).toMul = x := by rw [hy, toMul_ofMul]
  rw [signHom_equivAlgebraicK2, ← SymbolGroup.signHom_map hf, ← signHom_equivAlgebraicK2,
    ← SymbolGroup.map_equivAlgebraicK2, toMul_ofMul]

variable (F) in
/-- For every ordered field `F`, the composite `K₂(ℤ) → K₂(F) → {±1}` sends `{-1, -1}` to `-1`. -/
private theorem signHom_map_intCast_steinbergSymbol :
    signHom F (map (Int.castRingHom F) (steinbergSymbol (-1) (-1) (Commute.refl _))) = -1 := by
  simp

end Field

/-- The composite `K₂(ℤ) → K₂(ℚ) → {±1}` is bijective, as `K₂(ℤ)` has no elements besides `1` and
`{-1, -1}`. -/
private theorem bijective_signHom_comp_map_intCast :
    Function.Bijective ((signHom ℚ).comp (map (Int.castRingHom ℚ))) := by
  have h := signHom_map_intCast_steinbergSymbol ℚ
  rw [← MonoidHom.comp_apply] at h
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz ↦ ?_, fun u ↦ ?_⟩
  · refine (eq_one_or_eq_steinbergSymbol_neg_one_neg_one_int z).resolve_right ?_
    rintro rfl
    exact absurd (h.symm.trans hz) (by decide)
  · rcases Int.units_eq_one_or u with rfl | rfl
    exacts [⟨1, map_one _⟩, ⟨_, h⟩]

/-- **`K₂(ℤ)` is cyclic of order two**: the sign homomorphism of `ℚ` restricts to an isomorphism
`K₂(ℤ) ≃ {±1}`. It is also the restriction of the sign homomorphism of every other ordered field
(`TauCeti.AlgebraicK2.signHom_map_intCast`). -/
def intEquiv : AlgebraicK2 ℤ ≃* ℤˣ :=
  .ofBijective _ bijective_signHom_comp_map_intCast

/-- The isomorphism `K₂(ℤ) ≃ {±1}` sends the generator `{-1, -1}` to `-1`. -/
@[simp]
theorem intEquiv_steinbergSymbol_neg_one_neg_one :
    intEquiv (steinbergSymbol (-1) (-1) (Commute.refl _)) = -1 := by
  rw [intEquiv, MulEquiv.ofBijective_apply, MonoidHom.comp_apply,
    signHom_map_intCast_steinbergSymbol]

/-- The inverse of the isomorphism `K₂(ℤ) ≃ {±1}` sends `-1` to the generator `{-1, -1}`. -/
@[simp]
theorem intEquiv_symm_neg_one :
    intEquiv.symm (-1) = steinbergSymbol (-1) (-1) (Commute.refl _) := by
  rw [MulEquiv.symm_apply_eq, intEquiv_steinbergSymbol_neg_one_neg_one]

/-- The Steinberg symbol `{-1, -1}` is nontrivial in `K₂(ℤ)`. -/
theorem steinbergSymbol_neg_one_neg_one_int_ne_one :
    steinbergSymbol (-1 : ℤˣ) (-1) (Commute.refl _) ≠ 1 := fun h ↦ by
  have := intEquiv_steinbergSymbol_neg_one_neg_one
  rw [h, map_one] at this
  exact absurd this (by decide)

/-- `K₂(ℤ)` has two elements. -/
@[simp]
theorem natCard_int : Nat.card (AlgebraicK2 ℤ) = 2 := by
  rw [Nat.card_congr intEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_units_int]

section Field

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- For every ordered field `F`, the composite `K₂(ℤ) → K₂(F) → {±1}` is the isomorphism
`TauCeti.AlgebraicK2.intEquiv`. So `K₂(ℤ)` is a direct factor of `K₂(F)`. -/
@[simp]
theorem signHom_map_intCast (x : AlgebraicK2 ℤ) :
    signHom F (map (Int.castRingHom F) x) = intEquiv x := by
  rcases eq_one_or_eq_steinbergSymbol_neg_one_neg_one_int x with rfl | rfl
  · simp
  · rw [signHom_map_intCast_steinbergSymbol, intEquiv_steinbergSymbol_neg_one_neg_one]

/-- The homomorphism `K₂(ℤ) → K₂(R)` is injective for every ring `R` with a homomorphism to an
ordered field, such as an ordered field itself or a subring of a number field with a real place. -/
theorem map_intCast_injective {R : Type*} [Ring R] (f : R →+* F) :
    Function.Injective (map (Int.castRingHom R)) := by
  have h (x : AlgebraicK2 ℤ) : signHom F (map f (map (Int.castRingHom R) x)) = intEquiv x := by
    rw [← signHom_map_intCast (F := F), map_map, RingHom.ext_int (f.comp _) (Int.castRingHom F)]
  exact fun x y hxy ↦ intEquiv.injective (by rw [← h, hxy, h])

end Field

end TauCeti.AlgebraicK2

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Infinite-place counts above a cyclotomic subfield

A primitive root of unity of order greater than two rules out real places,
so the field is totally complex (`IsPrimitiveRoot.isTotallyComplex`). The number
of infinite places is then half the absolute degree, so adjoining the primitive root over
`ℚ` determines a factor of the place count even in a field that it does not generate. In
particular the `n`-th cyclotomic field with `n > 2` has `φ(n) / 2` infinite places.
-/

public section

open NumberField NumberField.InfinitePlace

/-- A field containing a primitive `n`-th root of unity with `n > 2` is totally complex: the only
roots of unity in `ℝ` are `1` and `-1`. -/
theorem IsPrimitiveRoot.isTotallyComplex {E : Type*} [Field E] {n : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ n) (hn : 2 < n) : IsTotallyComplex E := by
  refine ⟨fun v ↦ not_isReal_iff_isComplex.1 fun hv ↦ hn.not_ge <| Nat.le_of_dvd two_pos ?_⟩
  have h := hζ.map_of_injective (embedding_of_isReal hv).injective
  exact h.dvd_of_pow_eq_one 2 <| sq_eq_one_iff.2 <|
    ((pow_eq_one_iff_of_ne_zero (by omega : n ≠ 0)).1 h.pow_eq_one).imp_right And.left

/-- A field containing a primitive `n`-th root of unity is totally complex if some field in
which `2 ≠ 0`, for instance a subfield, has no primitive `n`-th root of unity: then `n > 2`,
because `0`, `1` and `-1` are primitive `n`-th roots of unity for `n = 0`, `1` and `2`. -/
theorem IsPrimitiveRoot.isTotallyComplex_of_not_exists_isPrimitiveRoot {F E : Type*} [Field F]
    [NeZero (2 : F)] [Field E] {n : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ n)
    (hF : ¬ ∃ x : F, IsPrimitiveRoot x n) : IsTotallyComplex E := by
  refine hζ.isTotallyComplex ?_
  have h0 : n ≠ 0 := fun h ↦ hF ⟨0, h ▸ IsPrimitiveRoot.zero⟩
  have h1 : n ≠ 1 := fun h ↦ hF ⟨1, h ▸ IsPrimitiveRoot.one⟩
  have h2 := TauCeti.ne_two_of_not_exists_isPrimitiveRoot two_ne_zero hF
  omega

/-- If `ζ` is a primitive `n`-th root of unity with `n > 2` in a number field `E`, its
number of infinite places is `(φ(n) / 2) * [E : ℚ(ζ)]`. -/
theorem IsPrimitiveRoot.card_infinitePlace_eq_totient_div_two_mul_finrank
    {E : Type*} [Field E] [NumberField E] {n : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ n) (hn : 2 < n) :
    Fintype.card (InfinitePlace E) =
      n.totient / 2 * Module.finrank (IntermediateField.adjoin ℚ {ζ}) E := by
  let : NeZero n := ⟨by omega⟩
  have hreal := hζ.nrRealPlaces_eq_zero_of_two_lt hn
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, hreal, zero_add]
  have hdegree := card_add_two_mul_card_eq_rank E
  rw [hreal, zero_add, ← Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ {ζ}) E,
    hζ.finrank_adjoin_eq_totient] at hdegree
  obtain ⟨k, hk⟩ := Nat.totient_even hn
  rw [hk, ← two_mul, mul_assoc] at hdegree
  rw [hk, ← two_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hdegree

/-- The `n`-th cyclotomic field with `n > 2` has `φ(n) / 2` infinite places, all of them
complex. -/
theorem IsCyclotomicExtension.Rat.card_infinitePlace_eq_totient_div_two
    {K : Type*} [Field K] [NumberField K] {n : ℕ} [IsCyclotomicExtension {n} ℚ K]
    (hn : 2 < n) : Fintype.card (InfinitePlace K) = n.totient / 2 := by
  let : NeZero n := ⟨by omega⟩
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K hn,
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two n K, zero_add]

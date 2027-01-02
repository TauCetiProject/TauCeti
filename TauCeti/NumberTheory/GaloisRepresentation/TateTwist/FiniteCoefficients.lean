/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RepresentationTheory.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Cyclotomic

/-!
# Powers of the cyclotomic character with finite coefficients

Let `H / F` be an extension of fields such that `H` contains a primitive `q`-th root of unity, and
let `Gal(H/F)` act on a `ℤ/q`-module `V` through the `i`-th power of the cyclotomic character modulo
`q`, as on the Tate twist `μ_q^{⊗ i}`. This file records how two kinds of elements act: those fixing
a primitive `q`-th root of unity act trivially, and a complex conjugation acts as `(-1) ^ i`.

## Main results

* `IsPrimitiveRoot.representation_restrictScalarsHom_eq_one`: `Gal(H/E)` acts trivially if `E`
  contains a primitive `q`-th root of unity.
* `IsPrimitiveRoot.representation_apply_of_isConj`: complex conjugation acts as `(-1) ^ i`.
-/

public section

open NumberField.ComplexEmbedding

namespace IsPrimitiveRoot

variable {q : ℕ} [NeZero q] {F H V : Type*} [Field F] [Field H] [Algebra F H] [AddCommMonoid V]
  [Module (ZMod q) V] {ρ : Representation (ZMod q) Gal(H/F) V} {i : ℕ}

/-- If `E` contains a primitive `q`-th root of unity and `Gal(H/F)` acts on `V` through the `i`-th
power of the cyclotomic character modulo `q`, then `Gal(H/E)` acts trivially on `V`. -/
theorem representation_restrictScalarsHom_eq_one {E : Type*} [Field E] [Algebra F E] [Algebra E H]
    [IsScalarTower F E H] {ζ : E} (hζ : IsPrimitiveRoot ζ q)
    (hρ : ∀ (g : Gal(H/F)) (m : V), ρ g m = (modularCyclotomicCharacter H
      (hζ.map_of_injective (algebraMap E H).injective).card_rootsOfUnity g : ZMod q) ^ i • m)
    (γ : Gal(H/E)) : ρ (AlgEquiv.restrictScalarsHom F γ) = 1 := by
  have hζ' := hζ.map_of_injective (algebraMap E H).injective
  have h := (hζ'.autToPow_eq_one_iff (AlgEquiv.restrictScalarsHom F γ)).2 <| by
    rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply, γ.commutes]
  rw [hζ'.autToPow_eq_modularCyclotomicCharacter q F] at h
  ext m
  rw [hρ, h]
  simp

/-- If `Gal(H/F)` acts on `V` through the `i`-th power of the cyclotomic character modulo `q`, then
complex conjugation acts as `(-1) ^ i`. -/
theorem representation_apply_of_isConj {ζ : H} (hζ : IsPrimitiveRoot ζ q)
    (hρ : ∀ (g : Gal(H/F)) (m : V),
      ρ g m = (modularCyclotomicCharacter H hζ.card_rootsOfUnity g : ZMod q) ^ i • m)
    {ι : H →+* ℂ} {c : Gal(H/F)} (hc : IsConj ι c) (m : V) : ρ c m = (-1 : ZMod q) ^ i • m := by
  have h := (hζ.autToPow_eq_neg_one_iff c).2
    (hc.apply_eq_inv_of_pow_eq_one (NeZero.ne q) hζ.pow_eq_one)
  rw [hζ.autToPow_eq_modularCyclotomicCharacter q F] at h
  rw [hρ, h, Units.val_neg, Units.val_one]

end IsPrimitiveRoot

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Places
public import TauCeti.RingTheory.MilnorK.Sign
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.ProductFormula

/-!
# Reciprocity on `K₂` of a number field

Let `K` be a number field containing the `n`-th roots of unity. At every place `v` the degree-`n`
norm-residue symbol `(a, b)_v ∈ μ_n(K)` is bimultiplicative and satisfies the Steinberg relation,
so it descends along the Matsumoto presentation `SymbolGroup K` of `K₂(K)` to the **local factor**

`normResidueHomAt v n : K₂(K) → μ_n(K)`,   `{a, b} ↦ (a, b)_v`,

written additively on `K₂(K)` and multiplicatively on roots of unity. At a finite place it is the
map `K₂(K) → K₂(K_v)`, followed by the norm-residue map of the local field `K_v` and by the
identification of `μ_n(K_v)` with `μ_n(K)`. All local factors have values in the same group
`μ_n(K)`, and no primitive root of unity is chosen. At a complex place it is trivial. At a real
place `w`, where `n` is `1` or `2`, the factor for `n = 2` is the sign homomorphism of `K₂(ℝ)`
applied through the real embedding of `w`, read in `μ₂(K) = {±1}`: it sends `{a, b}` to `-1`
exactly when `a` and `b` are both negative at `w`.

A class `x ∈ K₂(K)` is a finite sum of symbols, so only finitely many of its local factors are
nontrivial, and Hilbert's product formula for symbols extends to the **reciprocity law**
`∏_v normResidueHomAt v n x = 1` for every `x ∈ K₂(K)`.

## Main definitions

* `TauCeti.GlobalNumberFields.normResidueHomAt v n`: the local factor `K₂(K) → μ_n(K)` at `v`.

## Main results

* `TauCeti.GlobalNumberFields.isSteinbergPairing_normResidueSymbolAt`: the norm-residue symbol at
  a place is a Steinberg pairing.
* `TauCeti.GlobalNumberFields.normResidueHomAt_symbol`: the value `{a, b} ↦ (a, b)_v` on symbols.
* `TauCeti.GlobalNumberFields.eq_normResidueHomAt`: uniqueness from the values on symbols.
* `TauCeti.GlobalNumberFields.restrictRootsOfUnity_normResidueHomAt_inl`: the local factor at a
  finite place through `K₂` of the completion.
* `TauCeti.GlobalNumberFields.normResidueHomAt_inr_of_isComplex`: the local factor at a complex
  place is trivial.
* `TauCeti.GlobalNumberFields.intUnitsMulEquivRootsOfUnityTwo_signHom_map`: the quadratic local
  factor at a real place through the sign homomorphism of `K₂(ℝ)`.
* `TauCeti.GlobalNumberFields.hasFiniteMulSupport_normResidueHomAt`: finite support.
* `TauCeti.GlobalNumberFields.finprod_normResidueHomAt_eq_one`: the reciprocity law on `K₂(K)`.

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Proposition 5.2, Theorem 5.3 and Example 5.4.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Example 6.2.3.
-/

public section

noncomputable section

namespace TauCeti.GlobalNumberFields

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum SymbolGroup _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- The degree-`n` norm-residue symbol at a place `v`, written additively in `μ_n(K)`, is a
Steinberg pairing. -/
theorem isSteinbergPairing_normResidueSymbolAt (v : Place K) :
    IsSteinbergPairing fun a b : Kˣ ↦ Additive.ofMul (normResidueSymbolAt v n a b) where
  map_mul_left a a' b := by rw [normResidueSymbolAt_mul_left, ofMul_mul]
  map_mul_right a b b' := by rw [normResidueSymbolAt_mul_right, ofMul_mul]
  map_one_left b := by rw [normResidueSymbolAt_one_left, ofMul_one]
  map_one_right a := by rw [normResidueSymbolAt_one_right, ofMul_one]
  map_add_eq_one _ _ h := by rw [normResidueSymbolAt_eq_one_of_add_eq_one v h, ofMul_one]

/-- The **local factor** `K₂(K) → μ_n(K)` at a place `v` of a number field `K` containing the
`n`-th roots of unity: the descent `{a, b} ↦ (a, b)_v` of the norm-residue symbol at `v` along the
Matsumoto presentation `SymbolGroup K` of `K₂(K)`. -/
def normResidueHomAt (v : Place K) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n] :
    SymbolGroup K →+ Additive (rootsOfUnity n K) :=
  (lift _ (isSteinbergPairing_normResidueSymbolAt v)).toAddMonoidHom

/-- The local factor at `v` sends the symbol `{a, b}` to the norm-residue symbol `(a, b)_v`. -/
@[simp]
theorem normResidueHomAt_symbol (v : Place K) (a b : Kˣ) :
    normResidueHomAt v n (symbol a b) = .ofMul (normResidueSymbolAt v n a b) := by
  rw [normResidueHomAt, LinearMap.toAddMonoidHom_coe, lift_symbol]

/-- **Uniqueness of the local factor.** An additive map `K₂(K) → μ_n(K)` sending every symbol
`{a, b}` to the norm-residue symbol `(a, b)_v` is the local factor at `v`. -/
theorem eq_normResidueHomAt {v : Place K} {f : SymbolGroup K →+ Additive (rootsOfUnity n K)}
    (hf : ∀ a b : Kˣ, f (symbol a b) = .ofMul (normResidueSymbolAt v n a b)) :
    f = normResidueHomAt v n :=
  addMonoidHom_ext fun a b ↦ by rw [hf, normResidueHomAt_symbol]

/-- **The local factor at a finite place.** Read in the completion `K_v`, the local factor of
`x ∈ K₂(K)` at `v` is the norm-residue map of the local field `K_v` applied to the image of `x` in
`K₂(K_v)`. -/
@[simp]
theorem restrictRootsOfUnity_normResidueHomAt_inl (v : HeightOneSpectrum (𝓞 K))
    (x : SymbolGroup K) :
    restrictRootsOfUnity (algebraMap K (v.adicCompletion K)) n
        (normResidueHomAt (.inl v) n x).toMul =
      (normResidueHom (v.adicCompletion K) n
        (SymbolGroup.map (algebraMap K (v.adicCompletion K)) x)).toMul := by
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    rw [normResidueHomAt_symbol, map_symbol, normResidueHom_symbol, toMul_ofMul, toMul_ofMul,
      normResidueSymbolAt_inl, restrictRootsOfUnity_normResidueSymbolAtFinitePlace]
  | add x y hx hy => simp only [map_add, toMul_add, map_mul, hx, hy]

/-- The local factor at a complex place is trivial. -/
theorem normResidueHomAt_inr_of_isComplex {w : InfinitePlace K} (hw : w.IsComplex) :
    normResidueHomAt (.inr w) n = 0 :=
  addMonoidHom_ext fun a b ↦ by
    rw [normResidueHomAt_symbol, normResidueSymbolAt_inr,
      w.normResidueSymbol_eq_one_of_isComplex hw, ofMul_one, zero_apply]

/-- **The quadratic local factor at a real place.** For `n = 2` and a real place `w`, the local
factor of `x ∈ K₂(K)` at `w` is the sign homomorphism of `K₂(ℝ)` applied to the image of `x` under
the real embedding of `w`, read in `μ₂(K)` through `ℤˣ ≃* μ₂(K)`. -/
theorem intUnitsMulEquivRootsOfUnityTwo_signHom_map {w : InfinitePlace K} (hw : w.IsReal)
    (x : SymbolGroup K) :
    intUnitsMulEquivRootsOfUnityTwo K
        (signHom ℝ (map (InfinitePlace.embedding_of_isReal hw) x)).toMul =
      (normResidueHomAt (.inr w) 2 x).toMul := by
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    rw [map_symbol, signHom_symbol, normResidueHomAt_symbol, toMul_ofMul, toMul_ofMul,
      normResidueSymbolAt_inr]
    split_ifs with hab <;>
      simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] at hab
    · ext
      rw [coe_intUnitsMulEquivRootsOfUnityTwo_apply,
        InfinitePlace.coe_normResidueSymbol_two_eq_neg_one hw hab.1 hab.2]
      simp
    · -- One of `a` and `b` is positive at `w`, and then the symbol is trivial.
      rw [map_one, eq_comm]
      rcases not_and_or.mp hab with ha | hb
      · exact w.normResidueSymbol_eq_one_of_pos_left hw
          ((not_lt.mp ha).lt_of_ne ((map_ne_zero _).mpr a.ne_zero).symm) b
      · exact w.normResidueSymbol_eq_one_of_pos_right hw a
          ((not_lt.mp hb).lt_of_ne ((map_ne_zero _).mpr b.ne_zero).symm)
  | add x y hx hy => simp only [map_add, toMul_add, map_mul, hx, hy]

/-- **Finite support.** For every `x ∈ K₂(K)`, the local factors of `x` are trivial at all but
finitely many places. -/
theorem hasFiniteMulSupport_normResidueHomAt (x : SymbolGroup K) :
    Function.HasFiniteMulSupport fun v : Place K ↦ (normResidueHomAt v n x).toMul := by
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    simpa only [normResidueHomAt_symbol, toMul_ofMul] using
      hasFiniteMulSupport_normResidueSymbolAt a b
  | add x y hx hy => simpa only [map_add, toMul_add] using hx.fun_mul hy

/-- **Reciprocity on `K₂`.** Over a number field `K` containing the `n`-th roots of unity, the
product over all places of the local factors of any `x ∈ K₂(K)` is one. -/
@[simp]
theorem finprod_normResidueHomAt_eq_one (x : SymbolGroup K) :
    ∏ᶠ v : Place K, (normResidueHomAt v n x).toMul = 1 := by
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    simpa only [normResidueHomAt_symbol, toMul_ofMul] using finprod_normResidueSymbolAt_eq_one a b
  | add x y hx hy =>
    simp only [map_add, toMul_add]
    rw [finprod_mul_distrib (hasFiniteMulSupport_normResidueHomAt x)
      (hasFiniteMulSupport_normResidueHomAt y), hx, hy, one_mul]

end TauCeti.GlobalNumberFields

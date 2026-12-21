/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.NormResidueSymbol
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Basic
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg

/-!
# Norm-residue symbols at all places of a number field

`TauCeti.GlobalNumberFields.normResidueSymbolAt` combines the finite and archimedean symbols
with values in the same group `rootsOfUnity n K`. It is bimultiplicative and satisfies the
Steinberg relation at each place. For fixed arguments, only finitely many places contribute
nontrivial values.
-/

public section

noncomputable section

namespace TauCeti.GlobalNumberFields

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

/-- The degree-`n` norm-residue symbol `(a,b)ᵥ` at a place of `K`. The Artin symbol of `a`
acts on an `n`-th root of `b` by this root of unity. -/
def normResidueSymbolAt (v : Place K) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (a b : Kˣ) : rootsOfUnity n K :=
  Sum.elim (fun p ↦ p.normResidueSymbolAtFinitePlace n a b)
    (fun w ↦ w.normResidueSymbol n a b) v

/-- At a finite place use the symbol of the adic completion. -/
@[simp]
theorem normResidueSymbolAt_inl (v : HeightOneSpectrum (𝓞 K)) (a b : Kˣ) :
    normResidueSymbolAt (.inl v) n a b = v.normResidueSymbolAtFinitePlace n a b := (rfl)

/-- At an infinite place use the archimedean symbol. -/
@[simp]
theorem normResidueSymbolAt_inr (w : InfinitePlace K) (a b : Kˣ) :
    normResidueSymbolAt (.inr w) n a b = w.normResidueSymbol n a b := (rfl)

/-- The symbol is trivial when the Artin argument is one. -/
@[simp]
theorem normResidueSymbolAt_one_left (v : Place K) (b : Kˣ) :
    normResidueSymbolAt v n 1 b = 1 := by
  cases v <;> simp

/-- The symbol is trivial when the radical argument is one. -/
@[simp]
theorem normResidueSymbolAt_one_right (v : Place K) (a : Kˣ) :
    normResidueSymbolAt v n a 1 = 1 := by
  cases v <;> simp

/-- Multiplicativity in the Artin argument at every place. -/
theorem normResidueSymbolAt_mul_left (v : Place K) (a a' b : Kˣ) :
    normResidueSymbolAt v n (a * a') b =
      normResidueSymbolAt v n a b * normResidueSymbolAt v n a' b := by
  cases v <;> simp only [normResidueSymbolAt_inl, normResidueSymbolAt_inr,
    normResidueSymbolAtFinitePlace_mul_left, InfinitePlace.normResidueSymbol_mul_left]

/-- Multiplicativity in the radical argument at every place. -/
theorem normResidueSymbolAt_mul_right (v : Place K) (a b b' : Kˣ) :
    normResidueSymbolAt v n a (b * b') =
      normResidueSymbolAt v n a b * normResidueSymbolAt v n a b' := by
  cases v <;> simp only [normResidueSymbolAt_inl, normResidueSymbolAt_inr,
    normResidueSymbolAtFinitePlace_mul_right, InfinitePlace.normResidueSymbol_mul_right]

/-- The Steinberg relation at every place. In particular every factor of the cubic product
for `ζ₃` and `1 - ζ₃` is trivial, even above `3`. -/
theorem normResidueSymbolAt_eq_one_of_add_eq_one (v : Place K) {a b : Kˣ}
    (hab : (a : K) + b = 1) : normResidueSymbolAt v n a b = 1 := by
  cases v with
  | inl v =>
    apply restrictRootsOfUnity_injective (algebraMap K (v.adicCompletion K)) n
      (algebraMap K (v.adicCompletion K)).injective
    rw [normResidueSymbolAt_inl, restrictRootsOfUnity_normResidueSymbolAtFinitePlace, map_one]
    apply normResidueSymbol_eq_one_of_add_eq_one
    simpa using congrArg (algebraMap K (v.adicCompletion K)) hab
  | inr w =>
    rw [normResidueSymbolAt_inr]
    by_cases hw : w.IsReal
    · have h := congrArg (InfinitePlace.embedding_of_isReal hw) hab
      rw [map_add, map_one] at h
      by_cases ha : 0 < InfinitePlace.embedding_of_isReal hw (a : K)
      · exact InfinitePlace.normResidueSymbol_eq_one_of_pos_left hw ha b
      · exact InfinitePlace.normResidueSymbol_eq_one_of_pos_right hw a (by linarith)
    · exact w.normResidueSymbol_eq_one_of_isComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw) a b

/-- The local factors of Hilbert's product formula are trivial outside a finite set. -/
theorem hasFiniteMulSupport_normResidueSymbolAt (a b : Kˣ) :
    Function.HasFiniteMulSupport fun v : Place K ↦ normResidueSymbolAt v n a b :=
  hasFiniteMulSupport_sum_type (hasFiniteMulSupport_normResidueSymbolAtFinitePlace a b)
    (Set.toFinite _)

end TauCeti.GlobalNumberFields

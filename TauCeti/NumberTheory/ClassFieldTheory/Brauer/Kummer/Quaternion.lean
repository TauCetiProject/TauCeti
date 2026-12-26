/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.BrauerClass
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.CentralSimple.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.HilbertSymbol.Basic
import TauCeti.Algebra.SymbolAlgebra.Quaternion
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.SymbolAlgebra
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Quaternion symbols in the cohomological Brauer group

Let `K` be a field in which `2` is invertible, and let `a, b ∈ Kˣ`. The comparison
`TauCeti.ClassFieldTheory.brauerGroupEquivBr` sends the quaternion symbol `[(a, b)]` to the Kummer
cup product `(a) ∪ (b)` of the primitive square root of unity `-1`
(`brauerGroupEquivBr_quaternionClass`), because `ℍ[K,a,b]` is the cyclic algebra `(a, b)_(-1)`.

Kummer cup products commute with base change along every field extension `L/K`, so the comparison
carries the base change of `[(a, b)]` in `Br L` to the symbol with the same parameters over `L`
(`brBaseChange_brauerGroupEquivBr_quaternionClass`). The extension can be infinite. This is the
case needed for the completions of a number field, which
`TauCeti.ClassFieldTheory.brauerGroupEquivBr_baseChange` for finite extensions does not cover.

## Main results

* `TauCeti.ClassFieldTheory.brauerGroupEquivBr_quaternionClass`: the quaternion symbol is the
  Kummer cup product of its parameters.
* `TauCeti.ClassFieldTheory.brBaseChange_brauerGroupEquivBr_quaternionClass`: base change of
  quaternion symbols along an arbitrary field extension.
* `TauCeti.ClassFieldTheory.brBaseChange_quaternionClass_eq_zero_iff`: the class of `ℍ[K,a,b]`
  vanishes over `L` exactly when the Hilbert symbol of `a` and `b` over `L` is `1`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §4.7.
-/

public section

namespace TauCeti.ClassFieldTheory

universe u v

variable {K : Type u} [Field K] [Invertible (2 : K)]

/-- **The quaternion symbol is a Kummer cup product**: the comparison `brauerGroupEquivBr` sends the
Brauer class of `ℍ[K,a,b]` to the Kummer-cup Brauer class of `a` and `b` at the primitive square
root of unity `-1`. -/
theorem brauerGroupEquivBr_quaternionClass (hζ : IsPrimitiveRoot (-1 : K) 2) (a b : Kˣ) :
    brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.quaternionClass a b)) =
      kummerBrauerClass (-1) hζ a b := by
  rw [← SymbolAlgebra.brauerClass_eq_quaternionClass hζ, brauerGroupEquivBr_brauerClass]

/-- **Base change of a quaternion symbol along an arbitrary field extension** `L/K`: the class of
`ℍ[K,a,b]` in `Br K` goes to the class of the quaternion algebra over `L` with the same
parameters. -/
theorem brBaseChange_brauerGroupEquivBr_quaternionClass (L : Type v) [Field L] [Algebra K L]
    [Invertible (2 : L)] (a b : Kˣ) :
    brBaseChange K L (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.quaternionClass a b))) =
      brauerGroupEquivBr L (Additive.ofMul
        (BrauerGroup.quaternionClass (Units.map (algebraMap K L).toMonoidHom a)
          (Units.map (algebraMap K L).toMonoidHom b))) := by
  rw [brauerGroupEquivBr_quaternionClass (IsPrimitiveRoot.neg_one_iff.2 (Invertible.ne_zero 2)),
    brBaseChange_kummerBrauerClass,
    brauerGroupEquivBr_quaternionClass (IsPrimitiveRoot.neg_one_iff.2 (Invertible.ne_zero 2))]
  simp only [map_neg, map_one, RingHom.toMonoidHom_eq_coe]

/-- The class of `ℍ[K,a,b]` vanishes in `Br L`, for an arbitrary field extension `L/K`, exactly when
the Hilbert symbol of `a` and `b` over `L` is `1`. -/
theorem brBaseChange_quaternionClass_eq_zero_iff (L : Type v) [Field L] [Algebra K L]
    [Invertible (2 : L)] (a b : Kˣ) :
    brBaseChange K L (brauerGroupEquivBr K (Additive.ofMul (BrauerGroup.quaternionClass a b))) =
        0 ↔
      hilbertSymbol (Units.map (algebraMap K L).toMonoidHom a)
        (Units.map (algebraMap K L).toMonoidHom b) = 1 := by
  rw [brBaseChange_brauerGroupEquivBr_quaternionClass,
    map_eq_zero_iff _ (brauerGroupEquivBr L).injective, ofMul_eq_zero,
    BrauerGroup.quaternionClass_eq_one_iff, hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix]

end TauCeti.ClassFieldTheory

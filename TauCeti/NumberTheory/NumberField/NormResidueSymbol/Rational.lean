/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Basic
public import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.NumberField.NormResidueSymbol.Quadratic
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

/-!
# The quadratic norm-residue symbol of `ℚ` at `2`

For odd natural numbers `a` and `b`, the norm-residue symbol of degree `2` at the place of `ℚ`
above `2` is `(a, b)_2 = (-1) ^ (a / 2 * (b / 2))`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.coe_normResidueSymbolAtFinitePlace_two_rat`: this value.
-/

public section

open NumberField Rat.HeightOneSpectrum TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

/-- The norm-residue symbol of odd natural numbers at the place of `ℚ` above `2`. -/
theorem coe_normResidueSymbolAtFinitePlace_two_rat {a b : ℕ} (ha : Odd a) (hb : Odd b)
    {x y : ℚˣ} (hx : (x : ℚ) = a) (hy : (y : ℚ) = b) :
    ((normResidueSymbolAtFinitePlace (K := ℚ)
      (primesEquiv.symm (⟨2, Nat.prime_two⟩ : Nat.Primes)) 2 x y : ℚˣ) : ℚ) =
        (-1) ^ (a / 2 * (b / 2)) := by
  have h : hilbertSymbol (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom x)
      (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom y) = (-1) ^ (a / 2 * (b / 2)) := by
    rw [← hilbertSymbol_natCast_natCast_padicTwo ha hb]
    congr 1 <;> ext <;> simp [hx, hy]
  rw [normResidueSymbolAtFinitePlace_two_eq, coe_intUnitsMulEquivRootsOfUnityTwo_apply,
    hilbertSymbol_unitAtFinitePlace_rat ⟨2, Nat.prime_two⟩ x y]
  exact (congrArg (fun s : ℤˣ ↦ ((s : ℤ) : ℚ)) h).trans (by push_cast; rfl)

end IsDedekindDomain.HeightOneSpectrum

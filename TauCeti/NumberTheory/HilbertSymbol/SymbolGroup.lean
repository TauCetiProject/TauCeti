/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HilbertSymbol.Archimedean
public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.RingTheory.MilnorK.Sign

/-!
# The real Hilbert homomorphism on `K₂(ℝ)`

Over `ℝ` the norm-equation Hilbert symbol `(a, b)_ℝ` is `-1` exactly when `a` and `b` are both
negative (`TauCeti.hilbertSymbol_real`). So the sign homomorphism
`TauCeti.SymbolGroup.signHom ℝ : K₂(ℝ) → ℤˣ`, on the Matsumoto presentation `SymbolGroup ℝ` of
`K₂(ℝ)`, is the **real Hilbert homomorphism**: it sends the symbol `{a, b}` to `(a, b)_ℝ`, which is
also the conic sign `conicSymbol ℝ a b`, equal to `1` exactly when `a x² + b y² = 1` has a real
solution. It is the only homomorphism with these values on symbols.

This is the archimedean counterpart of the Hilbert homomorphism `TauCeti.SymbolGroup.hilbertHom`
of a nonarchimedean local field.

## Main results

* `TauCeti.SymbolGroup.signHom_real_symbol_eq_hilbertSymbol`: the sign homomorphism of `ℝ` sends
  `{a, b}` to the Hilbert symbol `(a, b)_ℝ`.
* `TauCeti.SymbolGroup.signHom_real_symbol_eq_conicSymbol`: the conic formula.
* `TauCeti.SymbolGroup.eq_signHom_real`: uniqueness from the Hilbert values on symbols.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Example 6.2.1, p. 232.
-/

public section

namespace TauCeti.SymbolGroup

/-- The sign homomorphism of `ℝ` sends the symbol `{a, b}` to the Hilbert symbol `(a, b)_ℝ`. -/
theorem signHom_real_symbol_eq_hilbertSymbol (a b : ℝˣ) :
    signHom ℝ (symbol a b) = .ofMul (hilbertSymbol a b) := by
  rw [signHom_symbol, hilbertSymbol_real]

/-- **The real conic formula.** The sign homomorphism of `ℝ` sends `{a, b}` to the conic sign,
which is `1` exactly when `a x² + b y² = 1` has a real solution. -/
theorem signHom_real_symbol_eq_conicSymbol (a b : ℝˣ) :
    signHom ℝ (symbol a b) = .ofMul (conicSymbol ℝ (a : ℝ) b) := by
  rw [signHom_real_symbol_eq_hilbertSymbol, conicSymbol_eq_hilbertSymbol two_ne_zero]

/-- **Uniqueness of the real Hilbert homomorphism.** An additive map `K₂(ℝ) → ℤˣ` sending every
symbol `{a, b}` to the Hilbert symbol `(a, b)_ℝ` is the sign homomorphism of `ℝ`. -/
theorem eq_signHom_real {f : SymbolGroup ℝ →+ Additive ℤˣ}
    (hf : ∀ a b : ℝˣ, f (symbol a b) = .ofMul (hilbertSymbol a b)) : f = signHom ℝ :=
  addMonoidHom_ext fun a b ↦ by rw [hf, signHom_real_symbol_eq_hilbertSymbol]

end TauCeti.SymbolGroup

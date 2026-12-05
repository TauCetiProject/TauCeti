/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Elliptic functions

`PeriodPair.IsEllipticFunction` expresses meromorphy on `ℂ` and periodicity under every vector
of a period lattice. `PeriodPair.IsEllipticFunction.deriv` shows that differentiation preserves
ellipticity, using `Meromorphic.deriv` and the derivative rule for translations.
-/

public section

namespace Function.Periodic

/-- The derivative of a periodic function is periodic with the same period. -/
theorem deriv {f : ℂ → ℂ} {a : ℂ} (hf : Function.Periodic f a) :
    Function.Periodic (deriv f) a := by
  intro z
  have htranslate : (fun w ↦ f (w + a)) = f := funext hf
  rw [← deriv_comp_add_const, htranslate]

end Function.Periodic

namespace PeriodPair

/-- A function `f : ℂ → ℂ` is elliptic for `L` if it is meromorphic on `ℂ` and periodic under
every vector in `L.lattice` (Lang, *Elliptic Functions*, Chapter 1, §1). -/
structure IsEllipticFunction (L : PeriodPair) (f : ℂ → ℂ) : Prop where
  /-- The function is meromorphic on the complex plane. -/
  meromorphic : Meromorphic f
  /-- Every vector in the lattice is a period of the function. -/
  periodic : ∀ l ∈ L.lattice, Function.Periodic f l

/-- The derivative of an elliptic function for `L` is elliptic for the same lattice. -/
protected theorem IsEllipticFunction.deriv {L : PeriodPair} {f : ℂ → ℂ}
    (hf : L.IsEllipticFunction f) : L.IsEllipticFunction (deriv f) := by
  refine ⟨hf.meromorphic.deriv, ?_⟩
  exact fun l hl => (hf.periodic l hl).deriv

/-- Ellipticity is equivalent to meromorphy and periodicity under every lattice vector. -/
theorem isEllipticFunction_iff {L : PeriodPair} {f : ℂ → ℂ} :
    L.IsEllipticFunction f ↔ Meromorphic f ∧ ∀ l ∈ L.lattice, Function.Periodic f l :=
  ⟨fun hf => ⟨hf.meromorphic, hf.periodic⟩, fun h => ⟨h.1, h.2⟩⟩

end PeriodPair

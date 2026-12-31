/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.RSymbols
public import TauCeti.CategoryTheory.Monoidal.FSymbols.RSymbols.Reverse

/-!
# Changes of fusion basis and reversed R-symbols

A normalized gauge `g` changes the matrix `R^{ab}_c` of a braiding to
`g^{ab}_c R^{ab}_c (g^{ba}_c)⁻¹`. The inverse of `R^{ba}_c` changes to
`g^{ab}_c (R^{ba}_c)⁻¹ (g^{ba}_c)⁻¹`, by the same gauge. So reversal of R-symbols commutes with
changes of fusion basis.

## Main results

* `TauCeti.PreRSymbols.reverse_changeGauge` and `TauCeti.RSymbols.reverse_changeGauge`: reversal
  commutes with a change of fusion basis.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Definition 8.1.4
  and (8.3), p. 195, for the reversed braiding.
-/

public section

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : FSymbols R N} (g : N.gaugeGroup R)

/-- Reversal of pre-R-symbols commutes with a change of fusion basis. -/
@[simp]
theorem PreRSymbols.reverse_changeGauge (X : PreRSymbols P) :
    (X.changeGauge g).reverse = X.reverse.changeGauge g :=
  PreRSymbols.ext <| funext₃ fun a b c ↦ by
    simp only [reverse_R, changeGauge_R, changeGauge_Rinv]

/-- Reversal of R-symbols commutes with a change of fusion basis. -/
@[simp]
theorem RSymbols.reverse_changeGauge (Q : RSymbols P) :
    (Q.changeGauge g).reverse = Q.reverse.changeGauge g :=
  toPreRSymbols_injective <| by
    simp only [reverse_toPreRSymbols, changeGauge_toPreRSymbols, PreRSymbols.reverse_changeGauge]

end TauCeti

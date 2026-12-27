/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Basic
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.MilnorK

/-!
# The tame symbol of a discrete valuation ring on symbol candidates

Let `R` be a discrete valuation ring with fraction field `K`. This file evaluates the tame symbol
`TauCeti.IsDiscreteValuationRing.tameHom R K` of `R` on the classes in `K₂ᴹ(K)` of symbol candidates
(`TauCeti.SymbolCandidate`).

## Main results

* `TauCeti.IsDiscreteValuationRing.tameHom_toK2_single_of_algebraMap_eq`: the tame symbol of the
  class of `n {f, g}` is `n` times the residue of the tame unit of `f` and `g`.
* `TauCeti.IsDiscreteValuationRing.tameHom_toK2_eq_zero_of_forall_ord_eq_zero`: the tame symbol
  kills the class of a symbol candidate all of whose functions have order zero.

## References

* C. Weibel, *The K-book*, Lemma III.6.3.
-/

public section

open IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.IsDiscreteValuationRing

open SymbolCandidate

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The normalized valuation on `K`. -/
local notation "v" => valuation K (_root_.IsDiscreteValuationRing.maximalIdeal R)

/-- The tame symbol of `R` at the class of `n {f, g}` is `n` times the residue of the tame unit of
`f` and `g`, that is, of any unit `a` of `R` whose image in `K` is that tame unit. -/
theorem tameHom_toK2_single_of_algebraMap_eq {f g : Kˣ} {a : Rˣ}
    (h : algebraMap R K a = (v).tameUnit f g) (n : ℤ) :
    tameHom R K (toK2 (Finsupp.single (f, g) n)) =
      n • Additive.ofMul (Units.map (IsLocalRing.residue R : R →* _) a) := by
  have hsymbol : toK2 (Finsupp.single (f, g) n) =
      n • (MilnorK.degreeTwoEquiv K).symm (SymbolGroup.symbol f g) := by
    rw [← map_zsmul, LinearEquiv.eq_symm_apply, degreeTwoEquiv_toK2_single]
  rw [hsymbol, map_zsmul, tameHom_degreeTwoEquiv_symm_symbol_of_algebraMap_eq h]

/-- **The tame symbol of `R` kills the class of a candidate all of whose functions have order
zero.** -/
theorem tameHom_toK2_eq_zero_of_forall_ord_eq_zero {α : SymbolCandidate K}
    (h : ∀ fg ∈ α.support, (v).ord (fg.1 : K) = 0 ∧ (v).ord (fg.2 : K) = 0) :
    tameHom R K (toK2 α) = 0 := by
  rw [← α.sum_single, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun fg hfg ↦ ?_
  rw [tameHom_eq_zero_iff_tameSymbolHom, degreeTwoEquiv_toK2_single, map_zsmul,
    Valuation.tameSymbolHom_symbol, Valuation.tameSymbol_of_ord_eq_zero _ (h fg hfg).1 (h fg hfg).2,
    ofMul_one, smul_zero]

end TauCeti.IsDiscreteValuationRing

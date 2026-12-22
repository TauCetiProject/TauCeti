/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Polynomial.Gauss.Valuation.RatFunc
import TauCeti.FieldTheory.RatFunc.Map
import TauCeti.NumberTheory.Padics.ValuationSubring

/-!
# The Gauss extension of the `p`-adic valuation to `ℚ_[p](X)`

The Gauss extension of the `p`-adic valuation `Padic.mulValuation` on `ℚ_[p]` to the rational
function field `ℚ_[p](X)` has residue field `𝔽_p(X)`: the general isomorphism
`Valuation.gaussRatFuncResidueFieldEquiv` with the rational function field over the residue field
of `ℤ_[p]`, composed with the coefficient map of Mathlib's `PadicInt.residueField`. Since `p` lies
in the maximal ideal of its valuation ring `O`, the quotient `O / p O` is infinite, so its
cardinality in the sense of `Nat.card` is `0`, which is no power `p ^ d` with `d ≥ 1`.

## Main definitions

* `TauCeti.Padic.gaussRatFuncResidueFieldEquiv`: the isomorphism of `𝔽_p(X)` with the residue
  field of the Gauss extension, sending `X` to the residue of `X`.

## Main results

* `TauCeti.Padic.infinite_quotient_span_natCast_gaussRatFunc_mulValuation`: the valuation ring of
  the Gauss extension modulo `p` is infinite.
* `TauCeti.Padic.natCard_quotient_span_natCast_gaussRatFunc_mulValuation`: its `Nat.card` is `0`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, §2.
-/

public section

open IsLocalRing

namespace TauCeti.Padic

variable (p : ℕ) [Fact p.Prime]

/-- The residue field of the Gauss extension of the `p`-adic valuation to `ℚ_[p](X)` is `𝔽_p(X)`,
with the residue of `X` as variable. -/
noncomputable def gaussRatFuncResidueFieldEquiv :
    _root_.RatFunc (ZMod p) ≃+*
      ResidueField ((_root_.Padic.mulValuation (p := p)).gaussRatFunc 1).valuationSubring :=
  (RatFunc.mapRingEquiv ((PadicInt.residueField (p := p)).symm.trans
    (ResidueField.mapEquiv (_root_.Padic.mulValuationSubringEquiv p).symm))).trans
    _root_.Padic.mulValuation.gaussRatFuncResidueFieldEquiv.toRingEquiv

/-- The isomorphism `TauCeti.Padic.gaussRatFuncResidueFieldEquiv` sends `X` to the residue of
`X`. -/
@[simp]
theorem gaussRatFuncResidueFieldEquiv_X :
    gaussRatFuncResidueFieldEquiv p _root_.RatFunc.X = residue _
      ⟨_root_.RatFunc.X, _root_.Padic.mulValuation.X_mem_valuationSubring_gaussRatFunc⟩ := by
  simp [gaussRatFuncResidueFieldEquiv]

/-- The valuation ring of the Gauss extension of the `p`-adic valuation to `ℚ_[p](X)` modulo `p`
is infinite. -/
theorem infinite_quotient_span_natCast_gaussRatFunc_mulValuation :
    Infinite (((_root_.Padic.mulValuation (p := p)).gaussRatFunc 1).valuationSubring ⧸
      Ideal.span {(p : ((_root_.Padic.mulValuation (p := p)).gaussRatFunc 1).valuationSubring)}) :=
  _root_.Padic.mulValuation.infinite_quotient_span_natCast_gaussRatFunc <| by
    simpa using (_root_.Padic.norm_lt_norm_iff_mulValuation_lt (x := (p : ℚ_[p])) (y := 1)).mp
      (by simpa using _root_.Padic.norm_p_lt_one (p := p))

/-- The valuation ring of the Gauss extension of the `p`-adic valuation to `ℚ_[p](X)` modulo `p`
is infinite, so its `Nat.card` is `0`, which is no power `p ^ d` with `d ≥ 1`. -/
theorem natCard_quotient_span_natCast_gaussRatFunc_mulValuation :
    Nat.card (((_root_.Padic.mulValuation (p := p)).gaussRatFunc 1).valuationSubring ⧸
      Ideal.span {(p : ((_root_.Padic.mulValuation (p := p)).gaussRatFunc 1).valuationSubring)}) =
        0 :=
  have := infinite_quotient_span_natCast_gaussRatFunc_mulValuation p
  Nat.card_eq_zero_of_infinite

end TauCeti.Padic

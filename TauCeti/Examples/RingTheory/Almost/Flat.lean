/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Almost.Flat
import TauCeti.RingTheory.Almost.ValuationRing

/-!
# Examples of flat almost modules over a valuation ring

These examples test `TauCeti.Almost.Module.Flat` for the basic setup
`TauCeti.Almost.BasicSetup.ofValuationRing` of a valuation domain `V` whose maximal ideal `m` is
not finitely generated: for a nonzero `x`, the almostification of `V ⧸ (x)` is flat exactly when
`x` is a unit, so `V^a` is flat while `(V ⧸ (ϖ))^a` is not for any nonzero `ϖ ∈ m`.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.4.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §4.
-/

open IsLocalRing TauCeti.Almost TauCeti.Almost.Module TauCeti.Almost.BasicSetup

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V] (h : ¬ (maximalIdeal V).FG)

-- For a nonzero `x`, the almostification of `V ⧸ (x)` is flat exactly when `x` is a unit.
example {x : V} (hx : x ≠ 0) :
    Flat ((toAlmost (ofValuationRing h)).obj (ModuleCat.of V (V ⧸ Ideal.span {x}))) ↔
      IsUnit x := by
  rw [flat_toAlmost_quotient_span_singleton_iff (IsSMulRegular.of_ne_zero hx),
    ofValuationRing_isAlmostZero_quotient_span_singleton_iff]

-- `V^a` is flat, while `(V ⧸ (ϖ))^a` is not flat for a nonzero `ϖ ∈ m`.
example {ϖ : V} (hϖ : ϖ ≠ 0) (hm : ϖ ∈ maximalIdeal V) :
    Flat ((toAlmost (ofValuationRing h)).obj (ModuleCat.of V V)) ∧
      ¬ Flat ((toAlmost (ofValuationRing h)).obj (ModuleCat.of V (V ⧸ Ideal.span {ϖ}))) := by
  refine ⟨inferInstance, ?_⟩
  rw [flat_toAlmost_quotient_span_singleton_iff (IsSMulRegular.of_ne_zero hϖ),
    ofValuationRing_isAlmostZero_quotient_span_singleton_iff]
  exact (mem_maximalIdeal ϖ).mp hm

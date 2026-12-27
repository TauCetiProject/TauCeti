/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Spectral
public import TauCeti.Topology.Spectral.ProConstructible
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Closure of an annulus between two units

For two topologically nilpotent units of a Huber ring, `closure_subset_strict_pow_annulus`
bounds the closure of a pro-constructible annulus in the adic spectrum by the strict
annulus at the next exponent.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Theorem 19.5, p. 112.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

/-- Let `t` and `ϖ` be topologically nilpotent units in a Huber ring. If the locus
`v(tⁿ) ≤ v(ϖ)` and `v(ϖⁿ) ≤ v(t)` in `Spa(A,A⁺)` is pro-constructible, its closure
in that space satisfies both strict inequalities at exponent `n + 1`. -/
theorem closure_subset_strict_pow_annulus {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] (Aplus : Subring A) {t ϖ : A}
    (ht : IsUnit t) (hϖ : IsUnit ϖ) (htn : IsTopologicallyNilpotent t)
    (hϖn : IsTopologicallyNilpotent ϖ) (n : ℕ)
    (hU : IsProConstructible {v : spa Aplus | v.val.valuation (t ^ n) ≤ v.val.valuation ϖ ∧
      v.val.valuation (ϖ ^ n) ≤ v.val.valuation t}) :
    closure {v : spa Aplus | v.val.valuation (t ^ n) ≤ v.val.valuation ϖ ∧
      v.val.valuation (ϖ ^ n) ≤ v.val.valuation t} ⊆
    {v | v.val.valuation (t ^ (n + 1)) < v.val.valuation ϖ ∧
      v.val.valuation (ϖ ^ (n + 1)) < v.val.valuation t} := by
  rw [hU.closure_eq_setOfPred_specializes]
  rintro y ⟨x, hx, hxy⟩
  have hc := (isContinuous_def x.val).mp ((mem_spa_iff _ _).mp x.property).1
  have bound (a b : A) (ha : IsUnit a) (hb : IsUnit b) (han : IsTopologicallyNilpotent a)
      (hle : x.val.valuation (a ^ n) ≤ x.val.valuation b) :
      y.val.valuation (a ^ (n + 1)) < y.val.valuation b := by
    have hlt : x.val.valuation (a ^ (n + 1)) < x.val.valuation b := by
      rw [pow_succ, map_mul]
      exact (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr ((ha.pow n).map x.val.valuation).ne_zero)
        (hc.lt_one_of_isTopologicallyNilpotent han)).trans_le hle
    exact (valuation_lt_iff _ _ _).mpr (vlt_of_specializes (hxy.map continuous_subtypeVal)
      ((valuation_lt_iff _ _ _).mp hlt)
      (Or.inr (@TauCeti.ValuativeRel.not_vle_zero_of_isUnit A _ y.val.toValuativeRel b hb)))
  exact ⟨bound t ϖ ht hϖ htn hx.1, bound ϖ t hϖ ht hϖn hx.2⟩

end TauCeti.ValuationSpectrum

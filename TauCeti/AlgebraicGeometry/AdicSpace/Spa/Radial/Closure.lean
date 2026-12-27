/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Basic
public import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Closure of mutual power bounds in the adic spectrum

For topologically nilpotent units `t` and `ϖ`, the annulus at exponent `n` is the locus
`v(tⁿ) ≤ v(ϖ)` and `v(ϖⁿ) ≤ v(t)`. Its closure satisfies both strict inequalities at
exponent `n + 1` by `closure_valuation_pow_le_subset_valuation_pow_succ_lt`.
Thus the next annulus contains the closure of the previous one. This is the local
estimate for the nested annuli in Scholze's compactification argument.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Theorem 19.5, p. 112.
-/

public section

namespace TauCeti.ValuationSpectrum

variable {A : Type*} [CommRing A]

/-- Comparison with a unit defines a closed strict inequality on the valuation spectrum. -/
theorem isClosed_setOfPred_valuation_lt {b : A} (hb : IsUnit b) (a : A) :
    IsClosed {v : Spv A | v.valuation a < v.valuation b} := by
  rw [← isOpen_compl_iff]
  convert isOpen_basicOpen b a using 1
  ext v
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, mem_basicOpen_iff_valuation]
  exact (and_iff_left_of_imp fun h ↦
    ((pos_iff_ne_zero.mpr (hb.map v.valuation).ne_zero).trans_le h).ne').symm

variable [TopologicalSpace A] (Aplus : Subring A)

/-- A weak power bound against a unit becomes strict on the closure after multiplication
by one more factor of the topologically nilpotent element. -/
theorem closure_valuation_pow_le_subset_valuation_pow_succ_lt_of_isUnit {a b : A} (hb : IsUnit b)
    (ha : IsTopologicallyNilpotent a) (n : ℕ) :
    closure {v : spa Aplus | v.val.valuation (a ^ n) ≤ v.val.valuation b} ⊆
      {v | v.val.valuation (a ^ (n + 1)) < v.val.valuation b} := by
  refine closure_minimal ?_ ((isClosed_setOfPred_valuation_lt hb (a ^ (n + 1))).preimage
    continuous_subtypeVal)
  intro x hx
  have hc := (isContinuous_def x.val).mp ((mem_spa_iff _ _).mp x.property).1
  rw [Set.mem_ofPred_eq, pow_succ, map_mul]
  exact (mul_le_mul_of_nonneg_right hx zero_le).trans_lt
    (mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (hb.map x.val.valuation).ne_zero)
      (hc.lt_one_of_isTopologicallyNilpotent ha))

/-- The closure of the mutual power locus in `Spa(A,A⁺)` satisfies both strict bounds
at the next exponent. -/
theorem closure_valuation_pow_le_subset_valuation_pow_succ_lt {t ϖ : A}
    (ht : IsUnit t) (hϖ : IsUnit ϖ) (htn : IsTopologicallyNilpotent t)
    (hϖn : IsTopologicallyNilpotent ϖ) (n : ℕ) :
    closure {v : spa Aplus | v.val.valuation (t ^ n) ≤ v.val.valuation ϖ ∧
      v.val.valuation (ϖ ^ n) ≤ v.val.valuation t} ⊆
    {v | v.val.valuation (t ^ (n + 1)) < v.val.valuation ϖ ∧
      v.val.valuation (ϖ ^ (n + 1)) < v.val.valuation t} := by
  exact (closure_inter_subset_inter_closure
    {v : spa Aplus | v.val.valuation (t ^ n) ≤ v.val.valuation ϖ}
    {v : spa Aplus | v.val.valuation (ϖ ^ n) ≤ v.val.valuation t}).trans
      (Set.inter_subset_inter
        (closure_valuation_pow_le_subset_valuation_pow_succ_lt_of_isUnit Aplus hϖ htn n)
        (closure_valuation_pow_le_subset_valuation_pow_succ_lt_of_isUnit Aplus ht hϖn n))

end TauCeti.ValuationSpectrum

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Rational annuli between two units

For two topologically nilpotent units of a Huber ring, `spa_pow_annuli` gives the
increasing rational cover of the adic spectrum by their mutual power bounds.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Theorem 19.5, pp. 111–112.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber

/-- For topologically nilpotent units `t` and `ϖ` in a Huber ring, the loci
`v(tⁿ) ≤ v(ϖ)` and `v(ϖⁿ) ≤ v(t)` taken together define rational subsets of
`Spa(A,A⁺)` that increase with `n ≥ 1` and cover the spectrum. -/
theorem spa_pow_annuli {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsHuberRing A] (Aplus : Subring A) {t ϖ : A} (ht : IsUnit t) (hϖ : IsUnit ϖ)
    (htn : IsTopologicallyNilpotent t) (hϖn : IsTopologicallyNilpotent ϖ) :
    let U : ℕ → Set (spa Aplus) := fun n ↦
      {v | v.val.valuation (t ^ n) ≤ v.val.valuation ϖ ∧
        v.val.valuation (ϖ ^ n) ≤ v.val.valuation t}
    (∀ n, U n ∈ spaRationalFamily Aplus) ∧ Monotone U ∧ (⋃ n ≥ 1, U n) = Set.univ := by
  intro U
  have hrat (a : A) {b : A} (hb : IsUnit b) :
      {v : spa Aplus | v.val.valuation a ≤ v.val.valuation b} ∈ spaRationalFamily Aplus := by
    have he : {v : spa Aplus | v.val.valuation a ≤ v.val.valuation b} =
        Subtype.val ⁻¹' rationalSubset Aplus {a} b := by
      ext v
      simp [← valuation_le_iff, (hb.map v.val.valuation).ne_zero]
    rw [he]
    exact val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit Aplus {a} hb
  -- The two power bounds are treated together to use one common exponent.
  have hmono : Monotone U := by
    intro n m hnm v hv
    have hc := (isContinuous_def v.val).mp ((mem_spa_iff _ _).mp v.property).1
    simp only [U, Set.mem_ofPred_eq, map_pow] at hv ⊢
    exact ⟨(pow_le_pow_of_le_one zero_le (hc.lt_one_of_isTopologicallyNilpotent htn).le
      hnm).trans hv.1, (pow_le_pow_of_le_one zero_le
      (hc.lt_one_of_isTopologicallyNilpotent hϖn).le hnm).trans hv.2⟩
  refine ⟨fun n ↦ inter_mem_spaRationalFamily (hrat (t ^ n) hϖ) (hrat (ϖ ^ n) ht),
    hmono, Set.eq_univ_of_forall fun v ↦ ?_⟩
  have hc := (isContinuous_def v.val).mp ((mem_spa_iff _ _).mp v.property).1
  obtain ⟨n, hn⟩ := (hc.cofinalValue_of_isTopologicallyNilpotent htn).exists_pow_lt
    (hϖ.map v.val.valuation).ne_zero
  obtain ⟨m, hm⟩ := (hc.cofinalValue_of_isTopologicallyNilpotent hϖn).exists_pow_lt
    (ht.map v.val.valuation).ne_zero
  refine Set.mem_iUnion₂.mpr ⟨max n m + 1, Nat.succ_pos _, ?_⟩
  simp only [U, Set.mem_ofPred_eq, map_pow]
  exact ⟨(pow_le_pow_of_le_one zero_le (hc.lt_one_of_isTopologicallyNilpotent htn).le
    ((le_max_left n m).trans (Nat.le_succ _))).trans hn.le,
    (pow_le_pow_of_le_one zero_le (hc.lt_one_of_isTopologicallyNilpotent hϖn).le
    ((le_max_right n m).trans (Nat.le_succ _))).trans hm.le⟩

end TauCeti.ValuationSpectrum

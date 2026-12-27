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

For two topologically nilpotent units in a commutative ring,
`iUnion_spa_pow_annuli_eq_univ` gives the
increasing rational cover of the adic spectrum by their mutual power bounds.

## References

* P. Scholze, *Étale cohomology of diamonds*, proof of Theorem 19.5, pp. 111–112.
-/

public section

namespace TauCeti.ValuationSpectrum

/-- For topologically nilpotent units `t` and `ϖ` in a commutative ring, the loci
`v(tⁿ) ≤ v(ϖ)` and `v(ϖⁿ) ≤ v(t)` taken together define rational subsets of
`Spa(A,A⁺)` that increase with `n ≥ 1` and cover the spectrum. -/
theorem iUnion_spa_pow_annuli_eq_univ {A : Type*} [CommRing A] [TopologicalSpace A]
    (Aplus : Subring A) {t ϖ : A} (ht : IsUnit t) (hϖ : IsUnit ϖ)
    (htn : IsTopologicallyNilpotent t) (hϖn : IsTopologicallyNilpotent ϖ) :
    let U : ℕ → Set (spa Aplus) := fun n ↦
      {v | v.val.valuation (t ^ n) ≤ v.val.valuation ϖ ∧
        v.val.valuation (ϖ ^ n) ≤ v.val.valuation t}
    (∀ n, U n ∈ spaRationalFamily Aplus) ∧ Monotone U ∧ (⋃ n ≥ 1, U n) = Set.univ := by
  intro U
  let B (a b : A) (n : ℕ) := {v : spa Aplus | v.val.valuation (a ^ n) ≤ v.val.valuation b}
  have mono {a : A} (ha : IsTopologicallyNilpotent a) (b : A) : Monotone (B a b) := by
    intro n m hnm v hv
    have hc := (isContinuous_def v.val).mp ((mem_spa_iff _ _).mp v.property).1
    simp only [B, Set.mem_ofPred_eq, map_pow] at hv ⊢
    exact (pow_le_pow_of_le_one zero_le
      (hc.lt_one_of_isTopologicallyNilpotent ha).le hnm).trans hv
  have hmono : Monotone U := (mono htn ϖ).inter (mono hϖn t)
  refine ⟨fun n ↦ ?_, hmono, Set.eq_univ_of_forall fun v ↦ ?_⟩
  · have he (a : A) {b : A} (hb : IsUnit b) :
        B a b n = Subtype.val ⁻¹' rationalSubset Aplus {a ^ n} b := by
      ext v
      simp [B, ← valuation_le_iff, (hb.map v.val.valuation).ne_zero]
    -- The conjunction defining U is definitionally the intersection of the two bounds.
    change B t ϖ n ∩ B ϖ t n ∈ spaRationalFamily Aplus
    rw [he t hϖ, he ϖ ht, ← Set.preimage_inter, rationalSubset_inter]
    exact val_preimage_rationalSubset_mem_spaRationalFamily_of_isUnit Aplus _ (hϖ.mul ht)
  · have exists_mem {a b : A} (ha : IsTopologicallyNilpotent a) (hb : IsUnit b) :
        ∃ n, v ∈ B a b n := by
      have hc := (isContinuous_def v.val).mp ((mem_spa_iff _ _).mp v.property).1
      have hopen := Valuation.isContinuous_def.mp hc b
      have h0 : v.val.valuation 0 < v.val.valuation b := by
        rw [map_zero]
        exact pos_iff_ne_zero.mpr (hb.map v.val.valuation).ne_zero
      obtain ⟨n, hn⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent
        (hopen.mem_nhds h0) ha
      exact ⟨n, by simpa only [B, Set.mem_ofPred_eq, map_pow] using hn.le⟩
    have mem_mono {a : A} (ha : IsTopologicallyNilpotent a) (b : A) :
        Monotone fun n ↦ v ∈ B a b n := fun _ _ h hv ↦ mono ha b h hv
    simp only [Set.mem_iUnion, exists_prop]
    apply (exists_ge_and_iff_exists (x₀ := 1) (P := fun n ↦ v ∈ U n)
      (fun _ _ h hv ↦ hmono h hv)).mpr
    exact (exists_and_iff_of_monotone (mem_mono htn ϖ) (mem_mono hϖn t)).mp
      ⟨exists_mem htn hϖ, exists_mem hϖn ht⟩

end TauCeti.ValuationSpectrum

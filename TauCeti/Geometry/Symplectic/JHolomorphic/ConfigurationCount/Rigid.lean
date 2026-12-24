/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount

/-!
# Configurations in the multiples of a rigid class

Let `S` be a candidate image whose class is separated from those of the other candidates: some
additive functional `f` on the group of classes is negative on `S` and nonnegative on every other
candidate. For an embedded pseudoholomorphic curve of negative square, such as an exceptional
sphere, positivity of intersections makes the intersection number with `S` such a functional. If
the candidates moreover have positive area, then the only configuration in the class `k • [S]` is
`S` itself with multiplicity `k`
(`TauCeti.compatibleConfigurations_nsmul_eq_singleton`), so the weighted count in this class is
the weight `w S k` (`TauCeti.configurationCount_nsmul_eq`).

Indeed, let `l` be a configuration in the class `k • [S]` and let `A'` be the class of its
components other than `S`, so that `A' = (k - l S) • [S]`. Since `f A' ≥ 0`, the multiplicity
`l S` is at least `k`; since `A'` has nonnegative area, it is at most `k`. So `A' = 0` has area
zero, and there are no other components.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

namespace TauCeti

variable {ι H R : Type*} [AddCommMonoid H] {r : ι → ι → Prop} {cls : ι → H} {s : Set ι}
  {ω : H →+ ℝ} {f : H →+ ℤ} {S : ι}

/-- **Configurations in the multiples of a rigid class.** Suppose that the candidates have positive
area and that an additive functional `f` is negative on the class of the candidate `S` and
nonnegative on that of every other candidate. Then the only configuration in the class
`k • cls S` is `S` with multiplicity `k`. -/
theorem compatibleConfigurations_nsmul_eq_singleton (hpos : ∀ c ∈ s, 0 < ω (cls c)) (hS : S ∈ s)
    (hfS : f (cls S) < 0) (hf : ∀ c ∈ s, c ≠ S → 0 ≤ f (cls c)) (k : ℕ) :
    compatibleConfigurations r cls s (k • cls S) = {Finsupp.single S k} := by
  have hsupp : (↑(Finsupp.single S k).support : Set ι) ⊆ {S} :=
    mod_cast Finsupp.support_single_subset
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_compatibleConfigurations.2
    ⟨hsupp.trans (Set.singleton_subset_iff.2 hS), (Set.pairwise_singleton S r).mono hsupp,
      by simp⟩, fun l hl ↦ ?_⟩
  rw [mem_compatibleConfigurations] at hl
  -- The components of `l` other than `S` form a configuration, in the class `A'`.
  set A' := Finsupp.linearCombination ℕ cls (l.erase S) with hA'
  have hsub : (l.erase S).support ⊆ l.support := by
    classical
    exact Finsupp.support_erase.trans_subset (Finset.erase_subset _ _)
  have hl' : l.erase S ∈ compatibleConfigurations r cls s A' :=
    mem_compatibleConfigurations.2 ⟨fun c hc ↦ hl.1 (hsub hc), hl.2.1.mono (mod_cast hsub), rfl⟩
  have hsum : l S • cls S + A' = k • cls S := by
    rw [← hl.2.2, hA', ← Finsupp.linearCombination_single, ← map_add, Finsupp.single_add_erase]
  have hf' : 0 ≤ f A' := by
    rw [hA', Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun c hc ↦ ?_
    rw [map_nsmul]
    have hcs : c ∈ s := (mem_compatibleConfigurations.1 hl').1 hc
    exact nsmul_nonneg (hf c hcs fun h ↦ by simp [h] at hc) _
  have hω' := area_nonneg_of_mem_compatibleConfigurations (fun c hc ↦ (hpos c hc).le) hl'
  have hfsum : l S * f (cls S) + f A' = k * f (cls S) := by
    simpa using congrArg f hsum
  have hωsum : l S * ω (cls S) + ω A' = k * ω (cls S) := by
    simpa using congrArg ω hsum
  have hle : (l S : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) (hpos S hS)
  have hge : (k : ℤ) ≤ l S := (mul_le_mul_right_of_neg hfS).1 (by linarith)
  have hlS : l S = k := le_antisymm (mod_cast hle) (mod_cast hge)
  have hzero : l.erase S = 0 :=
    eq_zero_of_mem_compatibleConfigurations_of_area_nonpos hpos hl' <| by
      rw [hlS] at hωsum
      linarith
  rw [← Finsupp.single_add_erase S l, hzero, hlS, add_zero]

/-- **The count in the multiples of a rigid class.** Under the hypotheses of
`TauCeti.compatibleConfigurations_nsmul_eq_singleton`, the weighted count in the class `k • cls S`
with `k ≠ 0` is the weight `w S k` of `S` with multiplicity `k`. -/
theorem configurationCount_nsmul_eq [CommSemiring R] {w : ι → ℕ → R}
    (hpos : ∀ c ∈ s, 0 < ω (cls c)) (hS : S ∈ s) (hfS : f (cls S) < 0)
    (hf : ∀ c ∈ s, c ≠ S → 0 ≤ f (cls c)) {k : ℕ} (hk : k ≠ 0) :
    configurationCount r cls w s (k • cls S) = w S k := by
  rw [configurationCount_def, compatibleConfigurations_nsmul_eq_singleton hpos hS hfS hf,
    finsum_mem_singleton, Finsupp.prod, Finsupp.support_single S hk, Finset.prod_singleton,
    Finsupp.single_eq_same]

end TauCeti

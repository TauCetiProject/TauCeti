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
zero, and there are no other components. The last two steps only use the area and that `l S ≥ k`
(`TauCeti.eq_single_of_mem_compatibleConfigurations_nsmul`).

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

namespace TauCeti

variable {ι H R : Type*} [AddCommMonoid H] {r : ι → ι → Prop} {cls : ι → H} {s : Set ι}
  {ω : H →+ ℝ} {f : H →+ ℤ} {S : ι}

/-- The candidate `S` with multiplicity `k` is a configuration in the class `k • cls S`. -/
theorem single_mem_compatibleConfigurations_nsmul (hS : S ∈ s) (k : ℕ) :
    Finsupp.single S k ∈ compatibleConfigurations r cls s (k • cls S) := by
  have hsupp : (↑(Finsupp.single S k).support : Set ι) ⊆ {S} :=
    mod_cast Finsupp.support_single_subset
  exact mem_compatibleConfigurations.2
    ⟨hsupp.trans (Set.singleton_subset_iff.2 hS), (Set.pairwise_singleton S r).mono hsupp, by simp⟩

/-- **A component that exhausts the area is the only one.** If the candidates have positive area
and a configuration in the class `k • cls S` contains the candidate `S` with multiplicity at least
`k`, then it is `S` with multiplicity `k`. -/
theorem eq_single_of_mem_compatibleConfigurations_nsmul (hpos : ∀ c ∈ s, 0 < ω (cls c))
    (hS : S ∈ s) {k : ℕ} {l : ι →₀ ℕ}
    (hl : l ∈ compatibleConfigurations r cls s (k • cls S)) (hk : k ≤ l S) :
    l = Finsupp.single S k := by
  have hle := mul_area_le_of_mem_compatibleConfigurations (fun c hc ↦ (hpos c hc).le) hl S
  rw [map_nsmul, nsmul_eq_mul] at hle
  rw [mem_compatibleConfigurations] at hl
  have hlS : l S = k := le_antisymm
    (Nat.cast_le.1 (le_of_mul_le_mul_right hle (hpos S hS))) hk
  -- The components of `l` other than `S` form a configuration, in a class of area zero.
  have hsub : (l.erase S).support ⊆ l.support := by
    classical
    exact Finsupp.support_erase.trans_subset (Finset.erase_subset _ _)
  have hl' : l.erase S ∈ compatibleConfigurations r cls s
      (Finsupp.linearCombination ℕ cls (l.erase S)) :=
    mem_compatibleConfigurations.2 ⟨fun c hc ↦ hl.1 (hsub hc), hl.2.1.mono (mod_cast hsub), rfl⟩
  have hsum : k • cls S + Finsupp.linearCombination ℕ cls (l.erase S) = k • cls S := by
    rw [← hlS, ← Finsupp.linearCombination_single, ← map_add, Finsupp.single_add_erase, hl.2.2,
      hlS, Finsupp.linearCombination_single]
  have hzero : l.erase S = 0 :=
    eq_zero_of_mem_compatibleConfigurations_of_area_nonpos hpos hl' <|
      (left_eq_add.1 ((map_add ω _ _).symm.trans (congrArg ω hsum)).symm).le
  rw [← Finsupp.single_add_erase S l, hzero, hlS, add_zero]

/-- **Configurations in the multiples of a rigid class.** Suppose that the candidates have positive
area and that an additive functional `f` is negative on the class of the candidate `S` and
nonnegative on that of every other candidate. Then the only configuration in the class
`k • cls S` is `S` with multiplicity `k`. -/
theorem compatibleConfigurations_nsmul_eq_singleton (hpos : ∀ c ∈ s, 0 < ω (cls c)) (hS : S ∈ s)
    (hfS : f (cls S) < 0) (hf : ∀ c ∈ s, c ≠ S → 0 ≤ f (cls c)) (k : ℕ) :
    compatibleConfigurations r cls s (k • cls S) = {Finsupp.single S k} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨single_mem_compatibleConfigurations_nsmul hS k,
    fun l hl ↦ eq_single_of_mem_compatibleConfigurations_nsmul hpos hS hl ?_⟩
  rw [mem_compatibleConfigurations] at hl
  -- The components of `l` other than `S` have nonnegative value under `f`.
  have hf' : 0 ≤ f (Finsupp.linearCombination ℕ cls (l.erase S)) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_nonneg fun c hc ↦ ?_
    rw [map_nsmul]
    have hcS : c ≠ S := fun h ↦ by simp [h] at hc
    exact nsmul_nonneg (hf c (hl.1 (Finsupp.mem_support_iff.2 <| by
      simpa [hcS] using Finsupp.mem_support_iff.1 hc)) hcS) _
  have hsum : l S * f (cls S) + f (Finsupp.linearCombination ℕ cls (l.erase S)) =
      k * f (cls S) := by
    have h := congrArg f hl.2.2
    rw [← Finsupp.single_add_erase S l, map_add, Finsupp.linearCombination_single] at h
    simpa using h
  exact_mod_cast (mul_le_mul_right_of_neg hfS).1 (by linarith : l S * f (cls S) ≤ k * f (cls S))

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

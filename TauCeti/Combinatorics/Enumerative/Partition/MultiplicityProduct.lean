/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic

/-!
# Generating products over part-size multiplicities

Every integer partition is uniquely determined by the multiplicity `m_i(λ)` of each positive
part size `i ≥ 1`. Given arbitrary constraint sets `S : ℕ → Set ℕ` — including sets with
`0 ∉ S i`, where the corresponding product factor has zero constant term — this file proves
Stanley's formal-product identities in the coefficientwise (`WithPiTopology`) topology over any
commutative semiring `R` with any topology:

* **Stanley's Proposition 1.8.1** (`TauCeti.hasProd_multiplicity`): in `MvPowerSeries ℕ R`,
  where `X r` marks part size `r + 1`, the infinite product of `∑_{j ∈ S (r + 1)} (X r) ^ j`
  converges to the series whose coefficient at `c : ℕ →₀ ℕ` is `1` if `∀ r, c r ∈ S (r + 1)` and
  `0` otherwise.
* **Stanley's Corollary 1.8.2** (`TauCeti.hasProd_card_multiplicity`): in `PowerSeries R`, the
  infinite product over `r : ℕ` of `∑_{j ∈ S (r + 1)} X ^ ((r + 1) * j)` converges to the
  generating series of `#{μ : n.Partition | ∀ r, μ.parts.count (r + 1) ∈ S (r + 1)}`.

Both proofs show that for each fixed monomial `c` (respectively degree `n`), the finite-product
coefficient stabilizes to the target value once the index set contains `c.support` (respectively
`Finset.range n`) together with any witness `r₀` where `0 ∉ S (r₀ + 1)`, so convergence holds in
every topology on `R` without separation or continuity assumptions.

## Main results

* `TauCeti.coeff_finset_prod_multiplicity`: exact formula for the coefficient at `c` of a finite
  product of single-variable multiplicity factors.
* `TauCeti.hasProd_multiplicity`: Stanley's Proposition 1.8.1 in `MvPowerSeries ℕ R`.
* `TauCeti.coeff_finset_prod_card_multiplicity`: exact formula for the degree-`n` coefficient of
  a finite product of univariate multiplicity factors.
* `TauCeti.hasProd_card_multiplicity`: Stanley's Corollary 1.8.2 in `PowerSeries R`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, second edition, Cambridge University Press,
  2012, Section 1.8, Proposition 1.8.1 and Corollary 1.8.2, pp. 68–69.
-/

public section

noncomputable section

open Finset Filter
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

namespace TauCeti

section MvPowerSeries

variable (R : Type*) [CommSemiring R]

/-- Equivalence of the multiplicity membership conditions when inserting `a ∉ I`. -/
private theorem multiplicity_insert_iff (S : ℕ → Set ℕ) {a : ℕ} {I : Finset ℕ} (ha : a ∉ I)
    (c : ℕ →₀ ℕ) :
    (c a ∈ S (a + 1) ∧ (c.erase a).support ⊆ I ∧ ∀ r ∈ I, c.erase a r ∈ S (r + 1)) ↔
      c.support ⊆ insert a I ∧ ∀ r ∈ insert a I, c r ∈ S (r + 1) := by
  constructor
  · rintro ⟨hca, hsub, hmem⟩
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rcases eq_or_ne r a with rfl | hra
      · exact mem_insert_self r I
      · exact mem_insert_of_mem (hsub (by simpa [Finsupp.mem_support_iff, hra] using hr))
    · rcases mem_insert.1 hr with rfl | hrI
      · exact hca
      · simpa [Finsupp.erase_ne (ne_of_mem_of_not_mem hrI ha)] using hmem r hrI
  · rintro ⟨hsub, hmem⟩
    refine ⟨hmem a (mem_insert_self a I), fun r hr ↦ ?_, fun r hrI ↦ ?_⟩
    · have hra : r ≠ a := by
        intro heq; subst heq; simp [Finsupp.mem_support_iff] at hr
      have hmem' : r ∈ c.support := by simpa [Finsupp.mem_support_iff, hra] using hr
      exact (mem_insert.1 (hsub hmem')).resolve_left hra
    · simpa [Finsupp.erase_ne (ne_of_mem_of_not_mem hrI ha)] using hmem r (mem_insert_of_mem hrI)

/-- Uniqueness of the splitting `p.1 + p.2 = c` with `p.1.support ⊆ {a}` and `p.2.support ⊆ I`. -/
private theorem antidiagonal_eq_single_erase {a : ℕ} {I : Finset ℕ} (ha : a ∉ I)
    {c : ℕ →₀ ℕ} {p : (ℕ →₀ ℕ) × (ℕ →₀ ℕ)} (hadd : p.1 + p.2 = c)
    (h1 : p.1.support ⊆ {a}) (h2 : p.2.support ⊆ I) :
    p = (Finsupp.single a (c a), c.erase a) := by
  have hp2a : p.2 a = 0 := by
    by_contra h0; exact ha (h2 (Finsupp.mem_support_iff.2 h0))
  have hp1r : ∀ r, r ≠ a → p.1 r = 0 := fun r hra ↦ by
    by_contra h0; exact hra (mem_singleton.1 (h1 (Finsupp.mem_support_iff.2 h0)))
  refine Prod.ext (Finsupp.ext fun r ↦ ?_) (Finsupp.ext fun r ↦ ?_)
  · rcases eq_or_ne r a with rfl | hra
    · have h := congrArg (fun d : ℕ →₀ ℕ ↦ d r) hadd
      rw [add_apply, hp2a, add_zero] at h
      simpa using h
    · dsimp only
      rw [hp1r r hra, Finsupp.single_eq_of_ne hra]
  · rcases eq_or_ne r a with rfl | hra
    · simp [hp2a]
    · have h := congrArg (fun d : ℕ →₀ ℕ ↦ d r) hadd
      rw [add_apply, hp1r r hra, zero_add] at h
      dsimp only
      rw [Finsupp.erase_ne hra, h]

open Classical in
/-- Coefficient of a finite product of single-variable multiplicity factors in `MvPowerSeries ℕ R`.
-/
theorem coeff_finset_prod_multiplicity (S : ℕ → Set ℕ) (I : Finset ℕ) (c : ℕ →₀ ℕ) :
    MvPowerSeries.coeff c
        (∏ r ∈ I, (fun d : ℕ →₀ ℕ ↦
          if d.support ⊆ {r} ∧ d r ∈ S (r + 1) then (1 : R) else 0 : MvPowerSeries ℕ R)) =
      if c.support ⊆ I ∧ ∀ r ∈ I, c r ∈ S (r + 1) then 1 else 0 := by
  let fac : ℕ → MvPowerSeries ℕ R :=
    fun r d ↦ if d.support ⊆ {r} ∧ d r ∈ S (r + 1) then (1 : R) else 0
  change MvPowerSeries.coeff c (∏ r ∈ I, fac r) = _
  induction I using Finset.induction_on generalizing c with
  | empty =>
    rw [prod_empty, MvPowerSeries.coeff_one]
    simp only [subset_empty, Finsupp.support_eq_empty, notMem_empty, false_implies, implies_true,
      and_true]
  | insert a I ha ih =>
    rw [prod_insert ha, MvPowerSeries.coeff_mul]
    set p₀ : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) := (Finsupp.single a (c a), c.erase a)
    have hp₀_mem : p₀ ∈ Finset.antidiagonal c := Finset.mem_antidiagonal.2 <| Finsupp.ext fun r ↦ by
      rcases eq_or_ne r a with rfl | hra
      · simp [p₀]
      · simp [p₀, Finsupp.single_eq_of_ne hra, Finsupp.erase_ne hra]
    rw [Finset.sum_eq_single p₀]
    · have hf : MvPowerSeries.coeff p₀.1 (fac a) = if c a ∈ S (a + 1) then 1 else 0 := by
        rw [MvPowerSeries.coeff_apply]
        dsimp only [fac, p₀]
        simp only [Finsupp.support_single_subset, true_and, Finsupp.single_eq_same]
      rw [hf, ih p₀.2]
      have hcond := multiplicity_insert_iff S ha c
      dsimp only [p₀]
      by_cases h1 : c a ∈ S (a + 1) <;>
        by_cases h2 : (c.erase a).support ⊆ I ∧ ∀ r ∈ I, c.erase a r ∈ S (r + 1)
      · have h3 := hcond.1 ⟨h1, h2⟩; rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, mul_one]
      · have h3 : ¬(c.support ⊆ insert a I ∧ ∀ r ∈ insert a I, c r ∈ S (r + 1)) :=
          fun h ↦ h2 (hcond.2 h).2
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, mul_zero]
      · have h3 : ¬(c.support ⊆ insert a I ∧ ∀ r ∈ insert a I, c r ∈ S (r + 1)) :=
          fun h ↦ h1 (hcond.2 h).1
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, zero_mul]
      · have h3 : ¬(c.support ⊆ insert a I ∧ ∀ r ∈ insert a I, c r ∈ S (r + 1)) :=
          fun h ↦ h1 (hcond.2 h).1
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, mul_zero]
    · intro p hp hne
      by_cases hsupp1 : p.1.support ⊆ {a}
      · by_cases hsupp2 : p.2.support ⊆ I
        · exact (hne (antidiagonal_eq_single_erase ha (Finset.mem_antidiagonal.1 hp)
            hsupp1 hsupp2)).elim
        · rw [ih p.2, ite_eq_right (fun h ↦ hsupp2 h.1), mul_zero]
      · rw [MvPowerSeries.coeff_apply]
        dsimp only [fac]
        rw [ite_eq_right (fun h ↦ hsupp1 h.1), zero_mul]
    · intro h; exact (h hp₀_mem).elim

open Classical in
/-- **Stanley's Proposition 1.8.1**: in countably many variables, `X r` standing for part size
`r + 1`, the product `∏ r, ∑_{j ∈ S (r + 1)} (X r) ^ j` converges in the coefficientwise topology
to the series whose coefficient at `c : ℕ →₀ ℕ` is `1` if `∀ r, c r ∈ S (r + 1)` and `0`
otherwise. Holds over any commutative semiring `R` with any topology, even when `0 ∉ S i`. -/
theorem hasProd_multiplicity [TopologicalSpace R] (S : ℕ → Set ℕ) :
    HasProd (α := MvPowerSeries ℕ R)
      (fun r : ℕ ↦ fun c : ℕ →₀ ℕ ↦
        if c.support ⊆ {r} ∧ c r ∈ S (r + 1) then (1 : R) else 0)
      (fun c ↦ if ∀ r, c r ∈ S (r + 1) then 1 else 0) := by
  refine (MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).2 fun c ↦ ?_
  by_cases hall : ∀ r, c r ∈ S (r + 1)
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.2 ⟨c.support, fun I hI ↦ ?_⟩
    dsimp only
    trans (if c.support ⊆ I ∧ ∀ r ∈ I, c r ∈ S (r + 1) then (1 : R) else 0)
    · change (if ∀ r, c r ∈ S (r + 1) then (1 : R) else 0) = _
      simp [hI, hall]
    · exact (coeff_finset_prod_multiplicity R S I c).symm
  · push Not at hall
    obtain ⟨r₀, hr₀⟩ := hall
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.2 ⟨insert r₀ c.support, fun I hI ↦ ?_⟩
    dsimp only
    trans (if c.support ⊆ I ∧ ∀ r ∈ I, c r ∈ S (r + 1) then (1 : R) else 0)
    · change (if ∀ r, c r ∈ S (r + 1) then (1 : R) else 0) = _
      have hnot : ¬(c.support ⊆ I ∧ ∀ r ∈ I, c r ∈ S (r + 1)) :=
        fun h ↦ hr₀ (h.2 r₀ (hI (mem_insert_self r₀ _)))
      have hnot' : ¬∀ r, c r ∈ S (r + 1) := fun h ↦ hr₀ (h r₀)
      simp [hnot, hnot']
    · exact (coeff_finset_prod_multiplicity R S I c).symm

end MvPowerSeries

section PowerSeries

variable (R : Type*) [CommSemiring R]

open Classical in
/-- Auxiliary Finset of partitions of `n` whose parts all satisfy `p - 1 ∈ I` and whose
multiplicity of `r + 1` lies in `S (r + 1)` for all `r ∈ I`. -/
private noncomputable def validParts (S : ℕ → Set ℕ) (I : Finset ℕ) (n : ℕ) :
    Finset n.Partition :=
  univ.filter fun μ ↦ (∀ p ∈ μ.parts, p - 1 ∈ I) ∧ ∀ r ∈ I, μ.parts.count (r + 1) ∈ S (r + 1)

/-- Adding `k` copies of `a + 1` to a partition of `n - (a + 1) * k` gives a partition of `n`. -/
private def addPartCopies (a k n : ℕ) (hk : (a + 1) * k ≤ n)
    (ν : (n - (a + 1) * k).Partition) : n.Partition where
  parts := Multiset.replicate k (a + 1) + ν.parts
  parts_pos {p} hp := by
    rcases Multiset.mem_add.1 hp with h1 | h2
    · rw [Multiset.eq_of_mem_replicate h1]; exact Nat.succ_pos a
    · exact ν.parts_pos h2
  parts_sum := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, ν.parts_sum, mul_comm k]
    omega

open Classical in
/-- `addPartCopies` lands in the `k`-fiber of `validParts S (insert a I) n`. -/
private theorem addPartCopies_mem_validParts (S : ℕ → Set ℕ) {a : ℕ} {I : Finset ℕ} (ha : a ∉ I)
    {n k : ℕ} (hk : (a + 1) * k ≤ n) (hkS : k ∈ S (a + 1)) {ν : (n - (a + 1) * k).Partition}
    (hν : ν ∈ validParts S I (n - (a + 1) * k)) :
    addPartCopies a k n hk ν ∈
      (validParts S (insert a I) n).filter fun μ ↦ μ.parts.count (a + 1) = k := by
  simp only [validParts, mem_filter, mem_univ, true_and] at hν ⊢
  obtain ⟨hsupp, hmult⟩ := hν
  have hnotmem : a + 1 ∉ ν.parts := fun hmem ↦ ha (by simpa using hsupp (a + 1) hmem)
  have hcnt : (addPartCopies a k n hk ν).parts.count (a + 1) = k := by
    simp [addPartCopies, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero_of_notMem hnotmem]
  refine ⟨⟨fun p hp ↦ ?_, fun r hr ↦ ?_⟩, hcnt⟩
  · rcases Multiset.mem_add.1 hp with h1 | h2
    · rw [Multiset.eq_of_mem_replicate h1]; simp
    · exact mem_insert_of_mem (hsupp p h2)
  · rcases mem_insert.1 hr with rfl | hrI
    · simpa [hcnt] using hkS
    · have hne : a ≠ r := fun h ↦ ha (h ▸ hrI)
      have hcr : (addPartCopies a k n hk ν).parts.count (r + 1) = ν.parts.count (r + 1) := by
        simp [addPartCopies, Multiset.count_add, Multiset.count_replicate, hne]
      rw [hcr]; exact hmult r hrI

open Classical in
/-- Removing all parts equal to `a + 1` gives a bijection between partitions in
`validParts S (insert a I) n` with exactly `k` parts equal to `a + 1` and
`validParts S I (n - (a + 1) * k)`. -/
private theorem card_validParts_insert_filter (S : ℕ → Set ℕ) {a : ℕ} {I : Finset ℕ} (ha : a ∉ I)
    {n k : ℕ} (hk : (a + 1) * k ≤ n) (hkS : k ∈ S (a + 1)) :
    #((validParts S (insert a I) n).filter fun μ ↦ μ.parts.count (a + 1) = k) =
      #(validParts S I (n - (a + 1) * k)) := by
  refine Finset.card_bij
    (fun μ hμ ↦
      { parts := μ.parts.filter (· ≠ a + 1)
        parts_pos := fun hp ↦ μ.parts_pos (Multiset.mem_of_mem_filter hp)
        parts_sum := by
          have hcnt : μ.parts.count (a + 1) = k := (mem_filter.1 hμ).2
          have hsum := Multiset.sum_filter_add_sum_filter_not (s := μ.parts) (fun p ↦ a + 1 = p)
          have h1 : (μ.parts.filter (fun p ↦ a + 1 = p)).sum = (a + 1) * k := by
            rw [Multiset.filter_eq, Multiset.sum_replicate, smul_eq_mul, mul_comm, hcnt]
          have hne : μ.parts.filter (fun p ↦ ¬a + 1 = p) = μ.parts.filter (· ≠ a + 1) :=
            Multiset.filter_congr fun _ _ ↦ ne_comm
          have h2 : μ.parts.sum = n := μ.parts_sum
          rw [h1, hne, h2] at hsum; omega })
    (fun μ hμ ↦ ?_) (fun μ₁ hμ₁ μ₂ hμ₂ heq ↦ ?_) (fun ν hν ↦ ?_)
  · simp only [validParts, mem_filter, mem_univ, true_and] at hμ ⊢
    obtain ⟨⟨hsupp, hmult⟩, _⟩ := hμ
    refine ⟨fun p hp ↦ ?_, fun r hrI ↦ ?_⟩
    · obtain ⟨hpμ, hne⟩ := Multiset.mem_filter.1 hp
      have hp1 : p - 1 ≠ a := by have := μ.parts_pos hpμ; omega
      exact (mem_insert.1 (hsupp p hpμ)).resolve_left hp1
    · have hne : r + 1 ≠ a + 1 := fun h ↦ ha ((Nat.succ_inj.1 h) ▸ hrI)
      rw [Multiset.count_filter_of_pos (p := (· ≠ a + 1)) hne]
      exact hmult r (mem_insert_of_mem hrI)
  · have h1 : μ₁.parts.count (a + 1) = k := (mem_filter.1 hμ₁).2
    have h2 : μ₂.parts.count (a + 1) = k := (mem_filter.1 hμ₂).2
    have hf : μ₁.parts.filter (· ≠ a + 1) = μ₂.parts.filter (· ≠ a + 1) :=
      congrArg Nat.Partition.parts heq
    ext p
    by_cases hp : p = a + 1
    · subst hp; rw [h1, h2]
    · have h := congrArg (Multiset.count p) hf
      rwa [Multiset.count_filter_of_pos (p := (· ≠ a + 1)) hp,
        Multiset.count_filter_of_pos (p := (· ≠ a + 1)) hp] at h
  · refine ⟨addPartCopies a k n hk ν, addPartCopies_mem_validParts S ha hk hkS hν, ?_⟩
    have hnotmem : a + 1 ∉ ν.parts :=
      fun hmem ↦ ha (by simpa using (mem_filter.1 hν).2.1 (a + 1) hmem)
    ext p
    by_cases hp : p = a + 1
    · subst hp
      rw [Multiset.count_filter_of_neg (p := (· ≠ a + 1)) (not_not.2 rfl),
        Multiset.count_eq_zero_of_notMem hnotmem]
    · rw [Multiset.count_filter_of_pos (p := (· ≠ a + 1)) hp]
      simp [addPartCopies, Multiset.count_add, Multiset.count_replicate, Ne.symm hp]

open Classical in
/-- Cardinality of `validParts S ∅ n` is `1` if `n = 0` and `0` otherwise. -/
private theorem card_validParts_empty (S : ℕ → Set ℕ) (n : ℕ) :
    #(validParts S ∅ n) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [↓reduceIte, Finset.card_eq_one]
    refine ⟨Nat.Partition.indiscrete 0, ?_⟩
    ext μ
    simp only [validParts, mem_filter, mem_univ, true_and, notMem_empty, false_implies,
      implies_true, and_true, mem_singleton]
    refine ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ by subst h; simp⟩
  · simp only [hn, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    have h0 : μ.parts = 0 := Multiset.eq_zero_iff_forall_notMem.2 (by simpa [validParts] using hμ)
    exact hn (by simpa [h0] using μ.parts_sum.symm)

open Classical in
/-- Splitting `validParts S (insert a I) n` by the multiplicity of `a + 1`. -/
private theorem card_validParts_insert (S : ℕ → Set ℕ) {a : ℕ} {I : Finset ℕ} (ha : a ∉ I)
    (n : ℕ) :
    #(validParts S (insert a I) n) =
      ∑ p ∈ Finset.antidiagonal n,
        if (a + 1) ∣ p.1 ∧ p.1 / (a + 1) ∈ S (a + 1) then #(validParts S I p.2) else 0 := by
  have hmaps : ∀ μ ∈ validParts S (insert a I) n,
      ((a + 1) * μ.parts.count (a + 1), n - (a + 1) * μ.parts.count (a + 1)) ∈
        Finset.antidiagonal n := by
    intro μ _
    have hle : (a + 1) * μ.parts.count (a + 1) ≤ n := by
      have hsum := Multiset.sum_filter_add_sum_filter_not (s := μ.parts) (fun p ↦ a + 1 = p)
      rw [Multiset.filter_eq, Multiset.sum_replicate, smul_eq_mul, mul_comm, μ.parts_sum] at hsum
      omega
    exact Finset.mem_antidiagonal.2 (Nat.add_sub_of_le hle)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_add : p.1 + p.2 = n := Finset.mem_antidiagonal.1 hp
  by_cases hcond : (a + 1) ∣ p.1 ∧ p.1 / (a + 1) ∈ S (a + 1)
  · rw [ite_eq_left hcond]
    obtain ⟨hdvd, hkS⟩ := hcond
    set k := p.1 / (a + 1)
    have hmul : (a + 1) * k = p.1 := Nat.mul_div_cancel' hdvd
    have hp2 : p.2 = n - (a + 1) * k := by omega
    rw [hp2, ← card_validParts_insert_filter S ha (by omega) hkS]
    apply congrArg Finset.card
    ext μ
    simp only [mem_filter]
    refine and_congr_right fun _ ↦ ⟨fun h ↦
      Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a) ((congrArg Prod.fst h).trans hmul.symm),
      fun h ↦ Prod.ext (by rw [h, hmul]) (by rw [h, ← hp2])⟩
  · rw [ite_eq_right hcond, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ hμ heq
    apply hcond
    have h1 : (a + 1) * μ.parts.count (a + 1) = p.1 := congrArg Prod.fst heq
    refine ⟨⟨μ.parts.count (a + 1), h1.symm⟩, ?_⟩
    rw [← h1, Nat.mul_div_cancel_left _ (Nat.succ_pos a)]
    exact (mem_filter.1 hμ).2.2 a (mem_insert_self a I)

open Classical in
/-- Degree-`n` coefficient of a finite product of univariate multiplicity factors over `I` counts
partitions of `n` supported on `I` with multiplicities in `S`. -/
theorem coeff_finset_prod_card_multiplicity (S : ℕ → Set ℕ) (I : Finset ℕ) (n : ℕ) :
    PowerSeries.coeff n
        (∏ r ∈ I, PowerSeries.mk fun m ↦
          if (r + 1) ∣ m ∧ m / (r + 1) ∈ S (r + 1) then (1 : R) else 0) =
      (#{μ : n.Partition | (∀ p ∈ μ.parts, p - 1 ∈ I) ∧
        ∀ r ∈ I, μ.parts.count (r + 1) ∈ S (r + 1)} : R) := by
  change _ = (#(validParts S I n) : R)
  induction I using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty, PowerSeries.coeff_one, card_validParts_empty]
    split_ifs <;> simp
  | insert a I ha ih =>
    rw [prod_insert ha, PowerSeries.coeff_mul]
    simp_rw [PowerSeries.coeff_mk, ih]
    rw [card_validParts_insert S ha n, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp

open Classical in
/-- **Stanley's Corollary 1.8.2**: over any commutative semiring `R` with any topology and any
multiplicity constraints `S : ℕ → Set ℕ` (including sets with `0 ∉ S i`), the infinite product
`∏_{r ≥ 0} ∑_{j ∈ S (r + 1)} X ^ ((r + 1) * j)` converges in `PowerSeries.WithPiTopology` to the
generating series of `#{μ : n.Partition | ∀ r, μ.parts.count (r + 1) ∈ S (r + 1)}`. -/
theorem hasProd_card_multiplicity [TopologicalSpace R] (S : ℕ → Set ℕ) :
    HasProd
      (fun r : ℕ ↦ PowerSeries.mk fun m ↦
        if (r + 1) ∣ m ∧ m / (r + 1) ∈ S (r + 1) then (1 : R) else 0)
      (PowerSeries.mk fun n ↦
        (#{μ : n.Partition | ∀ r, μ.parts.count (r + 1) ∈ S (r + 1)} : R)) := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  rw [PowerSeries.coeff_mk]
  have hpart_le (μ : n.Partition) {p : ℕ} (hp : p ∈ μ.parts) : p ≤ n :=
    (Multiset.le_sum_of_mem hp).trans μ.parts_sum.le
  by_cases htail : ∀ r, n ≤ r → 0 ∈ S (r + 1)
  · refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.2 ⟨range n, fun I hI ↦ ?_⟩
    dsimp only
    rw [coeff_finset_prod_card_multiplicity]
    congr 2; ext μ
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hall ↦ ⟨fun p hp ↦ ?_, fun r _ ↦ hall r⟩, fun ⟨_, hmult⟩ r ↦ ?_⟩
    · have hp1 := μ.parts_pos hp; have hpn := hpart_le μ hp
      exact hI (mem_range.2 (by omega))
    · by_cases hrI : r ∈ I
      · exact hmult r hrI
      · have hrn : n ≤ r := not_lt.1 fun hlt ↦ hrI (hI (mem_range.2 hlt))
        have hcnt0 : μ.parts.count (r + 1) = 0 :=
          Multiset.count_eq_zero.2 fun hmem ↦ by have := hpart_le μ hmem; omega
        rw [hcnt0]; exact htail r hrn
  · push Not at htail
    obtain ⟨r₀, hr₀n, hr₀S⟩ := htail
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_atTop.2 ⟨{r₀}, fun I hI ↦ ?_⟩
    dsimp only
    rw [coeff_finset_prod_card_multiplicity]
    have hcnt0 (μ : n.Partition) : μ.parts.count (r₀ + 1) = 0 :=
      Multiset.count_eq_zero.2 fun hmem ↦ by have := hpart_le μ hmem; omega
    have h1 : (univ.filter fun μ : n.Partition ↦ (∀ p ∈ μ.parts, p - 1 ∈ I) ∧
        ∀ r ∈ I, μ.parts.count (r + 1) ∈ S (r + 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro μ hμ; exact hr₀S (hcnt0 μ ▸ (mem_filter.1 hμ).2.2 r₀ (hI (mem_singleton_self r₀)))
    have h2 : (univ.filter fun μ : n.Partition ↦ ∀ r, μ.parts.count (r + 1) ∈ S (r + 1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro μ hμ; exact hr₀S (hcnt0 μ ▸ (mem_filter.1 hμ).2 r₀)
    rw [h1, h2]

end PowerSeries

end TauCeti

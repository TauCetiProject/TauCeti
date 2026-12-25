/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Comparison
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Data.List.Zip
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure

/-!
# Comparison of random walks on a finite group by words

Let `μ` and `μ'` be step laws on a finite group `G`. The walk driven by `μ` moves from `x` to `x *
s` with `s` of law `μ`. Suppose that every step `a` of the walk driven by `μ'` is written as a word
`s₁ s₂ ⋯ sₖ = a` in steps charged by `μ`, or more generally is given a probability weight `ν a` on
such words. If

  `Σ_a μ'(a) Σ_w ν_a(w) N(s, w) |w| ≤ B μ(s)` for every `s ≠ 1` charged by `μ`,

where `N(s, w)` is the number of occurrences of `s` in `w` and `|w|` is the length of `w`, then the
two walks compare: under a left-invariant law, such as the uniform law on `G`, the Dirichlet forms
satisfy `E' ≤ B E` and the spectral gaps satisfy `γ' ≤ B γ`. The gap of a walk is thus bounded below
by the gap of a walk that is easier to analyse. Neither step law needs to be symmetric, and their
supports need not generate `G`.

This is the comparison of Dirichlet forms by paths, `Kernel.dirichletForm_le_of_edgeLoad_le`, for
the paths `x, x s₁, x s₁ s₂, …, x a` of partial products. For a fixed word `w`, each occurrence of
`s` in `w` crosses the edge from `z` to `z * s` for exactly one starting point `x`, so the load of
this edge does not depend on `z`.

## Main statements

* `MeasureTheory.Measure.dirichletForm_multiplicativeWalk_le`: the comparison of Dirichlet forms.
* `MeasureTheory.Measure.spectralGap_multiplicativeWalk_le`: the comparison of spectral gaps.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, 2017: Corollary 13.24 (one word for each element) and Remark 13.25 (weighted
  words).
* P. Diaconis and L. Saloff-Coste, *Comparison techniques for random walk on finite groups*,
  Annals of Probability 21 (1993), 2131–2156.
-/

public section

open MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

variable {G : Type*} [Group G]

/-- For a fixed word `w`, each occurrence of the letter `s` crosses the edge from `z` to `z * s` for
exactly one starting point `x` of the path of partial products. -/
private theorem sum_count_consecutivePairs_scanl [Fintype G] [DecidableEq G] (z s : G)
    (w : List G) :
    ∑ x, (w.scanl (· * ·) x).consecutivePairs.count (z, z * s) = w.count s := by
  induction w with
  | nil => simp [List.consecutivePairs]
  | cons a t ih =>
    have hshift := Equiv.sum_comp (Equiv.mulRight a)
      fun x ↦ (t.scanl (· * ·) x).consecutivePairs.count (z, z * s)
    simp only [Equiv.coe_mulRight, ih] at hshift
    simp only [List.consecutivePairs_scanl_cons, List.count_cons, Finset.sum_add_distrib, hshift]
    congr 1
    rw [Finset.sum_eq_single z (by simp +contextual) (by simp)]
    simp

variable [MeasurableSpace G]

/-- The partial products of a word, started at `x`, form a path from `x` to `x * w.prod`. -/
private theorem isChainPath_scanl {κ : Kernel G G} {π : Measure G} (w : List G)
    (h : ∀ x, ∀ s ∈ w, 0 < π.real {x} * (κ x).real {x * s}) (x : G) :
    κ.IsChainPath π x (x * w.prod) (w.scanl (· * ·) x) := by
  induction w generalizing x with
  | nil => simp
  | cons a t ih =>
    rw [List.scanl_cons, List.prod_cons, ← mul_assoc]
    exact (ih (fun y s hs ↦ h y s (List.mem_cons_of_mem a hs)) (x * a)).cons
      (h x a List.mem_cons_self)

variable [MeasurableSingletonClass G]

/-- The walk moves from `x` to `x * s` with the probability that its step law gives to `s`. -/
private theorem real_multiplicativeWalk_mul [MeasurableMul₂ G] (μ : Measure G) [SFinite μ]
    (x s : G) : (multiplicativeWalk μ x).real {x * s} = μ.real {s} := by
  rw [measureReal_def, multiplicativeWalk_apply' μ x (measurableSet_singleton _),
    Set.preimage_mul_left_singleton, inv_mul_cancel_left, measureReal_def]

omit [MeasurableSingletonClass G] in
/-- A left-invariant measure gives the same mass to all points. -/
private theorem real_singleton_eq (π : Measure G) [MeasurableMul₂ G] [π.IsMulLeftInvariant]
    (x : G) : π.real {x} = π.real {1} := by
  rw [measureReal_def, measureReal_def, ← measure_preimage_mul π x {x},
    Set.preimage_mul_left_singleton, inv_mul_cancel]

variable [Fintype G] [DecidableEq G]

/-- The load that the paths of partial products put on the edge from `z` to `z * s` is the
length-weighted number of occurrences of `s` in the words, times the mass of a point. -/
private theorem edgeLoad_scanl (μ π : Measure G) [SFinite μ] [π.IsMulLeftInvariant]
    (ν : G → List G →₀ ℝ) (z s : G) :
    (multiplicativeWalk μ).edgeLoad π
        (fun x y ↦ (ν (x⁻¹ * y)).mapDomain (List.scanl (· * ·) x)) z (z * s) =
      π.real {1} * ∑ a, μ.real {a} *
        (ν a).sum (fun w r ↦ r * ((w.count s : ℝ) * (w.length : ℝ))) := by
  have hy (x : G) := Equiv.sum_comp (Equiv.mulLeft x) fun y ↦
    π.real {x} * (multiplicativeWalk μ x).real {y} *
      ((ν (x⁻¹ * y)).mapDomain (List.scanl (· * ·) x)).sum (fun l r ↦
        r * (l.consecutivePairs.count (z, z * s) : ℝ) * (l.consecutivePairs.length : ℝ))
  simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, real_multiplicativeWalk_mul] at hy
  rw [Kernel.edgeLoad_def, Finset.sum_congr rfl fun x _ ↦ (hy x).symm]
  simp only [real_singleton_eq π]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.mul_sum, mul_assoc]
  congr 2
  have hsum (x : G) := Finsupp.sum_mapDomain_index (s := ν a) (f := List.scanl (· * ·) x)
    (h := fun l r ↦
      r * (l.consecutivePairs.count (z, z * s) : ℝ) * (l.consecutivePairs.length : ℝ))
    (by simp) (by intros; ring)
  simp only [hsum]
  rw [← Finsupp.sum_finsetSum_comm]
  refine Finsupp.sum_congr fun w _ ↦ ?_
  have hlen (x : G) : (w.scanl (· * ·) x).consecutivePairs.length = w.length := by simp
  simp only [hlen, ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum,
    sum_count_consecutivePairs_scanl, mul_assoc]

/-- **Comparison of random walks on a finite group: Dirichlet forms.** Suppose that every `a`
charged by `μ'` carries a probability weight `ν a` on words with product `a` whose letters are
charged by `μ`, and that `Σ_a μ'(a) Σ_w ν_a(w) N(s, w) |w| ≤ B μ(s)` for every `s ≠ 1` charged by
`μ`, where `N(s, w)` counts the occurrences of `s` in `w` and `|w|` is the length of `w`. Then the
Dirichlet forms of the walks under a left-invariant measure satisfy `E'(f) ≤ B E(f)`. -/
theorem dirichletForm_multiplicativeWalk_le {μ μ' : Measure G} [IsFiniteMeasure μ] [SFinite μ']
    (π : Measure G) [π.IsMulLeftInvariant] {ν : G → List G →₀ ℝ}
    (hν : ∀ a, μ' {a} ≠ 0 →
      (∀ w ∈ (ν a).support, w.prod = a ∧ (∀ s ∈ w, μ {s} ≠ 0) ∧ 0 ≤ ν a w) ∧
        (ν a).sum (fun _ r ↦ r) = 1) {B : ℝ}
    (hB : ∀ s, s ≠ 1 → μ {s} ≠ 0 →
      ∑ a, μ'.real {a} * (ν a).sum (fun w r ↦ r * ((w.count s : ℝ) * (w.length : ℝ))) ≤
        B * μ.real {s}) (f : G → ℝ) :
    (multiplicativeWalk μ').dirichletForm π f ≤ B * (multiplicativeWalk μ).dirichletForm π f := by
  refine Kernel.dirichletForm_le_of_edgeLoad_le
    (ν := fun x y ↦ (ν (x⁻¹ * y)).mapDomain (List.scanl (· * ·) x)) ?_ ?_ f
  · rw [Kernel.isPathFlow_iff]
    intro x y hxy
    obtain ⟨a, rfl⟩ : ∃ a, y = x * a := ⟨x⁻¹ * y, by simp⟩
    rw [real_multiplicativeWalk_mul] at hxy
    have hπ : 0 < π.real {1} := by
      rw [← real_singleton_eq π x]
      exact pos_of_mul_pos_left hxy measureReal_nonneg
    obtain ⟨hw, hone⟩ := hν a fun h ↦ by simp [measureReal_def, h] at hxy
    simp only [inv_mul_cancel_left]
    refine ⟨fun l hl ↦ ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨w, hwa, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hl)
      obtain ⟨rfl, hs, -⟩ := hw w hwa
      refine isChainPath_scanl w (fun z s hsw ↦ ?_) x
      rw [real_multiplicativeWalk_mul, real_singleton_eq π]
      exact mul_pos hπ (ENNReal.toReal_pos (hs s hsw) (measure_ne_top μ _))
    · refine Finsupp.mapDomain_nonneg (fun w ↦ ?_) l
      by_cases hwa : w ∈ (ν a).support
      · exact (hw w hwa).2.2
      · simp [Finsupp.notMem_support_iff.mp hwa]
    · rw [Finsupp.sum_mapDomain_index (by simp) (by simp), hone]
  · intro z y hzy hpos
    obtain ⟨s, rfl⟩ : ∃ s, y = z * s := ⟨z⁻¹ * y, by simp⟩
    rw [real_multiplicativeWalk_mul] at hpos ⊢
    rw [edgeLoad_scanl, real_singleton_eq π z, mul_left_comm]
    refine mul_le_mul_of_nonneg_left (hB s (fun h ↦ hzy (by simp [h])) fun h ↦ ?_)
      measureReal_nonneg
    simp [measureReal_def, h] at hpos

/-- **Comparison of random walks on a finite group: spectral gaps.** Suppose that every `a`
charged by `μ'` carries a probability weight `ν a` on words with product `a` whose letters are
charged by `μ`, and that `Σ_a μ'(a) Σ_w ν_a(w) N(s, w) |w| ≤ B μ(s)` for every `s ≠ 1` charged by
`μ`, where `N(s, w)` counts the occurrences of `s` in `w` and `|w|` is the length of `w`. Then the
spectral gaps of the walks under a left-invariant probability measure, that is under the uniform
law, satisfy `γ' ≤ B γ`. One word for each element is the case of point masses `ν a`. -/
theorem spectralGap_multiplicativeWalk_le {μ μ' : Measure G} [IsProbabilityMeasure μ]
    [SFinite μ'] (π : Measure G) [IsProbabilityMeasure π] [π.IsMulLeftInvariant]
    {ν : G → List G →₀ ℝ}
    (hν : ∀ a, μ' {a} ≠ 0 →
      (∀ w ∈ (ν a).support, w.prod = a ∧ (∀ s ∈ w, μ {s} ≠ 0) ∧ 0 ≤ ν a w) ∧
        (ν a).sum (fun _ r ↦ r) = 1) {B : ℝ}
    (hB : ∀ s, s ≠ 1 → μ {s} ≠ 0 →
      ∑ a, μ'.real {a} * (ν a).sum (fun w r ↦ r * ((w.count s : ℝ) * (w.length : ℝ))) ≤
        B * μ.real {s}) :
    (multiplicativeWalk μ').spectralGap π ≤ B * (multiplicativeWalk μ).spectralGap π := by
  have h := Kernel.spectralGap_le_of_dirichletForm_le
    (invariant_multiplicativeWalk_of_isMulRightInvariant μ π) (π' := π) .rfl
    (dirichletForm_multiplicativeWalk_le π hν hB)
  have hone (x : G) : π.real {x} / π.real {x} = 1 := by
    refine div_self fun h0 ↦ ?_
    have hzero (y : G) : π.real {y} = 0 := by
      rw [real_singleton_eq π, ← real_singleton_eq π x, h0]
    have := sum_measureReal_singleton (μ := π) Finset.univ
    simp [hzero] at this
  simpa only [hone, ciSup_const, one_mul] using h

end MeasureTheory.Measure

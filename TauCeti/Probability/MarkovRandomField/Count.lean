/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovRandomField.Basic
public import TauCeti.Probability.GraphicalModel.UndirectedMarkov

/-!
# Agreement with the finite local Markov property

For finite site and state spaces and counting reference measures, the pointwise
full-conditional Markov property `TauCeti.IsMarkovRandomField` is equivalent to the local
conditional-independence property `SimpleGraph.IsLocalMarkov`, for arbitrary nonnegative laws,
with no positivity assumption.

## Main results

* `TauCeti.siteNormalizer_count_eq_margin`: the counting normalizer at `i` is the margin on all
  sites other than `i`.
* `TauCeti.fullConditional_count_eq_iff`, `TauCeti.isMarkovRandomField_count_iff`: at nonzero
  margins, equality of counting full conditionals is the cross-multiplied margin identity, and
  the Markov property in these terms.
* `TauCeti.IsMarkovRandomField.mul_margin_eq`: the cross-multiplied full-conditional identity
  of a Markov random field, valid also at zero margins.
* `TauCeti.IsMarkovRandomField.isLocalMarkov`, `SimpleGraph.IsLocalMarkov.isMarkovRandomField`:
  the two directions of the agreement.
* `TauCeti.isMarkovRandomField_count_iff_isLocalMarkov`: the agreement.

## References

* J. Besag, Spatial interaction and the statistical analysis of lattice systems, *J. Roy.
  Statist. Soc. Ser. B* 36 (1974), 192–236, §3.
* S. L. Lauritzen, *Graphical Models*, Oxford University Press, 1996, §3.2.
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S] {E : S → Type*}
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]

variable [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)]

/-- On a finite state space the counting normalizer is the margin on the other sites. -/
theorem siteNormalizer_count_eq_margin (π : (∀ i, E i) → ℝ≥0) (i : S) (x : ∀ i, E i) :
    siteNormalizer (fun _ ↦ Measure.count) π i x = GraphicalModel.margin π (univ.erase i) x := by
  rw [siteNormalizer_count, tsum_fintype, GraphicalModel.margin_erase]
  norm_cast

variable {π : (∀ i, E i) → ℝ≥0} {G : SimpleGraph S}

/-- Where the margins on the sites other than `i` at `x` and `x'` are nonzero, the counting full
conditionals at `x` and `x'` agree exactly when the cross-multiplied margin identity holds. -/
theorem fullConditional_count_eq_iff {i : S} {x x' : ∀ i, E i}
    (h0 : GraphicalModel.margin π (univ.erase i) x ≠ 0)
    (h0' : GraphicalModel.margin π (univ.erase i) x' ≠ 0) :
    fullConditional (fun _ ↦ Measure.count) π i x =
        fullConditional (fun _ ↦ Measure.count) π i x' ↔
      ∀ y, π (Function.update x i y) * GraphicalModel.margin π (univ.erase i) x' =
        π (Function.update x' i y) * GraphicalModel.margin π (univ.erase i) x := by
  simp only [funext_iff, fullConditional_def, siteNormalizer_count_eq_margin]
  refine forall_congr' fun y ↦ ?_
  rw [ENNReal.div_eq_div_iff (ENNReal.coe_ne_zero.2 h0') ENNReal.coe_ne_top
    (ENNReal.coe_ne_zero.2 h0) ENNReal.coe_ne_top, mul_comm, eq_comm, mul_comm]
  norm_cast
  exact eq_comm

/-- With counting reference measures, the Markov property is the cross-multiplied margin
identity at every pair of configurations agreeing on the neighbours of `i` and having nonzero
margins on the sites other than `i`. -/
theorem isMarkovRandomField_count_iff :
    IsMarkovRandomField (fun _ ↦ Measure.count) G π ↔ ∀ i x x', (∀ j, G.Adj i j → x j = x' j) →
      GraphicalModel.margin π (univ.erase i) x ≠ 0 →
      GraphicalModel.margin π (univ.erase i) x' ≠ 0 →
      ∀ y, π (Function.update x i y) * GraphicalModel.margin π (univ.erase i) x' =
        π (Function.update x' i y) * GraphicalModel.margin π (univ.erase i) x := by
  simp only [isMarkovRandomField_iff, siteNormalizer_count_eq_margin, ne_eq,
    ENNReal.coe_eq_zero, ENNReal.coe_ne_top, not_false_eq_true, forall_const]
  exact forall₄_congr fun i x x' _ ↦ forall₂_congr fun h0 h0' ↦
    fullConditional_count_eq_iff h0 h0'

/-- In a finite counting model, neighbouring agreement implies the cross-multiplied
full-conditional identity, including where a conditioning margin is zero. -/
theorem IsMarkovRandomField.mul_margin_eq
    (h : IsMarkovRandomField (fun _ ↦ Measure.count) G π) (i : S)
    {x x' : ∀ i, E i} (hx : ∀ j, G.Adj i j → x j = x' j) :
    π x * GraphicalModel.margin π (univ.erase i) x' =
      π (Function.update x' i (x i)) * GraphicalModel.margin π (univ.erase i) x := by
  have hle : π (Function.update x' i (x i)) ≤ GraphicalModel.margin π (univ.erase i) x' := by
    rw [← GraphicalModel.margin_update_of_notMem (notMem_erase i univ) (x i)]
    exact GraphicalModel.le_margin
  rcases eq_or_ne (GraphicalModel.margin π (univ.erase i) x) 0 with h0 | h0
  · have hp : π x = 0 := nonpos_iff_eq_zero.1 (GraphicalModel.le_margin.trans_eq h0)
    simp [hp, h0]
  rcases eq_or_ne (GraphicalModel.margin π (univ.erase i) x') 0 with h0' | h0'
  · have hp : π (Function.update x' i (x i)) = 0 := nonpos_iff_eq_zero.1 (hle.trans_eq h0')
    simp [hp, h0']
  simpa only [Function.update_eq_self] using
    isMarkovRandomField_count_iff.1 h i x x' hx h0 h0' (x i)

open GraphicalModel

/-- The pointwise Markov property of a finite counting model implies local conditional
independence, even when the law has zeros. -/
theorem IsMarkovRandomField.isLocalMarkov [DecidableRel G.Adj]
    (h : IsMarkovRandomField (fun _ ↦ Measure.count) G π) : G.IsLocalMarkov π := by
  rw [SimpleGraph.isLocalMarkov_iff_margin]
  intro i x
  let R := (insert i (G.neighborFinset i))ᶜ
  let F := univ.filter fun z : ∀ i, E i ↦ ∀ j ∉ R, z j = x j
  have hsum : ∑ z ∈ F, margin π (univ.erase i) z = margin π (G.neighborFinset i) x := by
    rw [sum_margin_eq_margin_sdiff]
    · congr 1
      ext j
      simp only [R, mem_sdiff, mem_erase, mem_univ, and_true, mem_compl, not_not,
        mem_insert, SimpleGraph.mem_neighborFinset]
      have hnot := (G.irrefl : ¬ G.Adj i i)
      grind
    · intro j hj
      simp only [R, mem_compl, mem_insert, not_or] at hj
      exact mem_erase.2 ⟨hj.1, mem_univ _⟩
  calc margin π (G.neighborFinset i) x * π x
      = ∑ z ∈ F, π x * margin π (univ.erase i) z := by rw [← hsum, mul_comm, mul_sum]
    _ = ∑ z ∈ F, π z * margin π (univ.erase i) x := by
      refine sum_congr rfl fun z hz ↦ ?_
      have hz' := (mem_filter.1 hz).2
      have hzi : z i = x i := hz' i (by simp [R])
      have heq := h.mul_margin_eq i (fun j hj ↦ (hz' j (by simp [R, hj])).symm)
      rwa [← hzi, Function.update_eq_self] at heq
    _ = margin π (insert i (G.neighborFinset i)) x * margin π (univ.erase i) x := by
      rw [← sum_mul]
      simp only [F, R, margin_def, mem_compl, not_not]

end TauCeti

namespace SimpleGraph

open TauCeti TauCeti.GraphicalModel

variable {S : Type*} [Fintype S] [DecidableEq S] {E : S → Type*}
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)]
  {G : SimpleGraph S} [DecidableRel G.Adj] {π : (∀ i, E i) → ℝ≥0}

/-- Local conditional independence in a finite model gives the pointwise Markov property
for counting reference measures, with no positivity assumption. -/
theorem IsLocalMarkov.isMarkovRandomField (h : G.IsLocalMarkov π) :
    IsMarkovRandomField (fun _ ↦ Measure.count) G π := by
  rw [isLocalMarkov_iff_margin] at h
  rw [isMarkovRandomField_count_iff]
  intro i x x' hx h0 h0' y
  have hN : margin π (G.neighborFinset i) x = margin π (G.neighborFinset i) x' :=
    dependsOn_margin fun j hj ↦ hx j ((G.mem_neighborFinset i j).1 hj)
  have hN0 : margin π (G.neighborFinset i) x ≠ 0 := fun hz ↦ h0 <| margin_eq_zero_of_subset
    (subset_erase.2 ⟨subset_univ _, G.notMem_neighborFinset_self i⟩) hz
  have hE : margin π (insert i (G.neighborFinset i)) (Function.update x i y) =
      margin π (insert i (G.neighborFinset i)) (Function.update x' i y) := by
    apply dependsOn_margin
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · simp
    · simp [ne_of_mem_of_not_mem hj (G.notMem_neighborFinset_self i),
        hx j ((G.mem_neighborFinset i j).1 hj)]
  have hm (u : ∀ i, E i) := h i (Function.update u i y)
  simp only [margin_update_of_notMem (G.notMem_neighborFinset_self i),
    margin_update_of_notMem (notMem_erase i univ)] at hm
  apply mul_left_cancel₀ hN0
  calc margin π (G.neighborFinset i) x *
        (π (Function.update x i y) * margin π (univ.erase i) x')
      = margin π (insert i (G.neighborFinset i)) (Function.update x i y) *
        margin π (univ.erase i) x * margin π (univ.erase i) x' := by rw [← mul_assoc, hm x]
    _ = margin π (G.neighborFinset i) x *
        (π (Function.update x' i y) * margin π (univ.erase i) x) := by
      rw [hE, hN]
      calc _ = (margin π (insert i (G.neighborFinset i)) (Function.update x' i y) *
          margin π (univ.erase i) x') * margin π (univ.erase i) x := by ring
           _ = _ := by rw [← hm x', mul_assoc]

end SimpleGraph

namespace TauCeti

variable {S : Type*} [Fintype S] [DecidableEq S] {E : S → Type*}
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)]
  {G : SimpleGraph S} [DecidableRel G.Adj] {π : (∀ i, E i) → ℝ≥0}

/-- With finite state spaces and counting measures, the full-conditional Markov property
agrees with the finite local conditional-independence property, without positivity. -/
theorem isMarkovRandomField_count_iff_isLocalMarkov :
    IsMarkovRandomField (fun _ ↦ Measure.count) G π ↔ G.IsLocalMarkov π :=
  ⟨IsMarkovRandomField.isLocalMarkov, SimpleGraph.IsLocalMarkov.isMarkovRandomField⟩

end TauCeti

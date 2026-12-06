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

For finite state spaces and counting reference measures, the pointwise full-conditional
Markov property is equivalent to `SimpleGraph.IsLocalMarkov`, for arbitrary nonnegative
laws. The counting normalizer is the margin on all sites other than the updated site.
Summing the equality of conditionals gives the defining local conditional-independence
identity. Zero margins are handled without division.

This implements the agreement target in §1.2 of the MarkovRandomFieldsAndAutoModels roadmap.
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

/-- In a finite counting model, neighbouring agreement implies the cross-multiplied
full-conditional identity, including where a conditioning margin is zero. -/
theorem IsMarkovRandomField.mul_margin_eq
    (h : IsMarkovRandomField (fun _ ↦ Measure.count) G π) (i : S)
    {x x' : ∀ i, E i} (hx : ∀ j, G.Adj i j → x j = x' j) :
    π x * GraphicalModel.margin π (univ.erase i) x' =
      π (Function.update x' i (x i)) * GraphicalModel.margin π (univ.erase i) x := by
  have hle : π (Function.update x' i (x i)) ≤ GraphicalModel.margin π (univ.erase i) x' := by
    have heq : GraphicalModel.margin π (univ.erase i) (Function.update x' i (x i)) =
        GraphicalModel.margin π (univ.erase i) x' :=
      GraphicalModel.dependsOn_margin fun j hj ↦ Function.update_of_ne (ne_of_mem_erase hj) _ _
    rw [← heq]
    exact GraphicalModel.le_margin
  rcases eq_or_ne (GraphicalModel.margin π (univ.erase i) x) 0 with h0 | h0
  · have hp : π x = 0 := nonpos_iff_eq_zero.1 (GraphicalModel.le_margin.trans_eq h0)
    simp [hp, h0]
  rcases eq_or_ne (GraphicalModel.margin π (univ.erase i) x') 0 with h0' | h0'
  · have hp : π (Function.update x' i (x i)) = 0 := nonpos_iff_eq_zero.1 (hle.trans_eq h0')
    simp [hp, h0']
  have heq := congrFun ((isMarkovRandomField_iff.1 h) i x x' hx
    (by simpa [siteNormalizer_count_eq_margin] using h0)
    (by simp [siteNormalizer_count_eq_margin])
    (by simpa [siteNormalizer_count_eq_margin] using h0')
    (by simp [siteNormalizer_count_eq_margin])) (x i)
  simp only [fullConditional_def, Function.update_eq_self, siteNormalizer_count_eq_margin] at heq
  have hr := congrArg ENNReal.toReal heq
  simp only [ENNReal.toReal_div, ENNReal.coe_toReal] at hr
  exact_mod_cast (div_eq_div_iff (NNReal.coe_ne_zero.2 h0) (NNReal.coe_ne_zero.2 h0')).1 hr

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
  rw [isMarkovRandomField_iff]
  intro i x x' hx h0 _ h0' _
  have hN : margin π (G.neighborFinset i) x = margin π (G.neighborFinset i) x' :=
    dependsOn_margin fun j hj ↦ hx j ((G.mem_neighborFinset i j).1 hj)
  have hN0 : margin π (G.neighborFinset i) x ≠ 0 := by
    intro hz
    apply h0
    have hsub : G.neighborFinset i ⊆ univ.erase i := fun j hj ↦
      mem_erase.2 ⟨(G.ne_of_adj ((G.mem_neighborFinset i j).1 hj)).symm, mem_univ _⟩
    simp only [siteNormalizer_count_eq_margin, margin_eq_zero_of_subset hsub hz,
      ENNReal.coe_zero]
  funext y
  have hn (u : ∀ i, E i) : margin π (G.neighborFinset i) (Function.update u i y) =
      margin π (G.neighborFinset i) u :=
    dependsOn_margin fun j hj ↦ Function.update_of_ne
      (G.ne_of_adj ((G.mem_neighborFinset i j).1 hj)).symm _ _
  have hE : margin π (insert i (G.neighborFinset i)) (Function.update x i y) =
      margin π (insert i (G.neighborFinset i)) (Function.update x' i y) := by
    apply dependsOn_margin
    intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · simp
    · simp [(G.ne_of_adj ((G.mem_neighborFinset i j).1 hj)).symm,
        hx j ((G.mem_neighborFinset i j).1 hj)]
  have hm (u : ∀ i, E i) := h i (Function.update u i y)
  have herase (u : ∀ i, E i) : margin π (univ.erase i) (Function.update u i y) =
      margin π (univ.erase i) u :=
    dependsOn_margin fun j hj ↦ Function.update_of_ne (ne_of_mem_erase hj) _ _
  simp only [hn, herase] at hm
  have heq : π (Function.update x i y) * margin π (univ.erase i) x' =
      π (Function.update x' i y) * margin π (univ.erase i) x := by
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
  simp only [fullConditional_def, siteNormalizer_count_eq_margin]
  apply (ENNReal.div_eq_div_iff
    (by simpa [siteNormalizer_count_eq_margin] using h0') ENNReal.coe_ne_top
    (by simpa [siteNormalizer_count_eq_margin] using h0) ENNReal.coe_ne_top).2
  exact_mod_cast (by simpa only [mul_comm] using heq)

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

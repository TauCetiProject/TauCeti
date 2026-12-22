/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.WeightedGraph.Laplacian.Basic

/-!
# Volume, cut weight and normalized cut of a weighted graph

For a weighted graph `W` with degrees `dᵢ` and a set `S` of vertices,
`TauCeti.WeightedGraph.graphVolume W S = ∑_{i ∈ S} dᵢ` is its volume,
`TauCeti.WeightedGraph.cutWeight W S = ∑_{i ∈ S} ∑_{j ∉ S} Wᵢⱼ` the weight of the edges leaving it,
and `TauCeti.WeightedGraph.normalizedCut W S = cut(S) (1 / vol S + 1 / vol Sᶜ)` its normalized cut.

## Main definitions

* `TauCeti.WeightedGraph.graphVolume W S`, `TauCeti.WeightedGraph.cutWeight W S` and
  `TauCeti.WeightedGraph.normalizedCut W S`: the volume, cut weight and normalized cut of `S`.

## Main results

* `TauCeti.WeightedGraph.cutWeight_eq_dotProduct_laplacian_mulVec`: the cut weight of `S` is the
  Laplacian quadratic form of the indicator of `S`.
* `TauCeti.WeightedGraph.sum_sum_mul_abs_indicator_sub`: the weighted total variation of the
  indicator of `S` is `cut(S) + cut(Sᶜ)`.
* `TauCeti.WeightedGraph.cutWeight_le_graphVolume`: for nonnegative weights the cut weight of a
  set is at most its volume.
* `TauCeti.WeightedGraph.cutWeight_le_min_graphVolume`: `cut(S) ≤ min (vol S) (vol Sᶜ)`.
* `TauCeti.WeightedGraph.cutWeight_add_diagonal`: loops do not contribute to cut weights.

## References

* F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997, (1.2).
* U. von Luxburg, *A tutorial on spectral clustering*, Statistics and Computing 17 (2007),
  395–416, §5.
-/

public section

open Finset Matrix

namespace TauCeti.WeightedGraph

variable {V : Type*} [Fintype V]

/-- The volume `vol S = ∑_{i ∈ S} dᵢ` of a set of vertices. -/
def graphVolume (W : Matrix V V ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, degree W i

/-- The defining formula of the volume. -/
theorem graphVolume_def (W : Matrix V V ℝ) (S : Finset V) :
    graphVolume W S = ∑ i ∈ S, degree W i := (rfl)

/-- The empty set has volume `0`. -/
@[simp] theorem graphVolume_empty (W : Matrix V V ℝ) : graphVolume W ∅ = 0 := by
  simp [graphVolume_def]

/-- The volume of all vertices is the sum of their degrees. -/
@[simp] theorem graphVolume_univ (W : Matrix V V ℝ) :
    graphVolume W univ = ∑ i, degree W i := by
  simp [graphVolume_def]

/-- For nonnegative weights the volume is monotone in the set of vertices. -/
theorem graphVolume_mono {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) {S T : Finset V}
    (h : S ⊆ T) : graphVolume W S ≤ graphVolume W T := by
  rw [graphVolume_def, graphVolume_def]
  exact sum_le_sum_of_subset_of_nonneg h fun i _ _ ↦ degree_nonneg (hW i)

variable [DecidableEq V]

/-- The volumes of a set and its complement sum to the total degree. -/
theorem graphVolume_add_graphVolume_compl (W : Matrix V V ℝ) (S : Finset V) :
    graphVolume W S + graphVolume W Sᶜ = ∑ i, degree W i := by
  rw [graphVolume_def, graphVolume_def, sum_add_sum_compl]

omit [DecidableEq V] in
/-- Nonnegative weights give nonnegative volume. -/
theorem graphVolume_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    0 ≤ graphVolume W S :=
  sum_nonneg fun i _ ↦ degree_nonneg (hW i)

/-- The weight `cut(S) = ∑_{i ∈ S} ∑_{j ∉ S} Wᵢⱼ` of the cut between `S` and its complement. -/
def cutWeight (W : Matrix V V ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j

/-- The defining formula of the cut weight. -/
theorem cutWeight_def (W : Matrix V V ℝ) (S : Finset V) :
    cutWeight W S = ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j := (rfl)

/-- The empty set cuts no edge. -/
@[simp] theorem cutWeight_empty (W : Matrix V V ℝ) : cutWeight W ∅ = 0 := by
  simp [cutWeight_def]

/-- The set of all vertices cuts no edge. -/
@[simp] theorem cutWeight_univ (W : Matrix V V ℝ) : cutWeight W univ = 0 := by
  simp [cutWeight_def]

/-- For symmetric weights, a set and its complement have the same cut weight. -/
theorem cutWeight_compl {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    cutWeight W Sᶜ = cutWeight W S := by
  rw [cutWeight_def, cutWeight_def, compl_compl]
  exact sum_comm.trans (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ hW.apply i j)

/-- The cut weight of `S` is the Laplacian quadratic form of the indicator of `S`. -/
theorem cutWeight_eq_dotProduct_laplacian_mulVec (W : Matrix V V ℝ) (S : Finset V) :
    cutWeight W S = (fun i ↦ if i ∈ S then (1 : ℝ) else 0) ⬝ᵥ
      (laplacian W *ᵥ fun i ↦ if i ∈ S then (1 : ℝ) else 0) := by
  have h (i : V) : (if i ∈ S then (1 : ℝ) else 0) *
      (laplacian W *ᵥ fun i ↦ if i ∈ S then (1 : ℝ) else 0) i =
      if i ∈ S then ∑ j, if j ∈ Sᶜ then W i j else 0 else 0 := by
    split_ifs with hi
    · rw [one_mul, laplacian_mulVec_apply]
      exact sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hi, hj]
    · rw [zero_mul]
  simp only [cutWeight_def, dotProduct, h, sum_ite_mem, univ_inter]

/-- The weighted sum of `|χᵢ - χⱼ|` over all ordered pairs, for the indicator `χ` of `S`, is the
sum of the cut weights of `S` and of its complement. -/
theorem sum_sum_mul_abs_indicator_sub (W : Matrix V V ℝ) (S : Finset V) :
    ∑ i, ∑ j, W i j * |(if i ∈ S then (1 : ℝ) else 0) - if j ∈ S then 1 else 0| =
      cutWeight W S + cutWeight W Sᶜ := by
  rw [cutWeight_def, cutWeight_def, compl_compl, ← sum_add_sum_compl S]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi ↦ ?_) (sum_congr rfl fun i hi ↦ ?_)
  · calc ∑ j, W i j * |(if i ∈ S then (1 : ℝ) else 0) - if j ∈ S then 1 else 0|
        = ∑ j, if j ∈ Sᶜ then W i j else 0 :=
          sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hi, hj]
      _ = ∑ j ∈ Sᶜ, W i j := by rw [sum_ite_mem, univ_inter]
  · calc ∑ j, W i j * |(if i ∈ S then (1 : ℝ) else 0) - if j ∈ S then 1 else 0|
        = ∑ j, if j ∈ S then W i j else 0 :=
          sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [mem_compl.1 hi, hj]
      _ = ∑ j ∈ S, W i j := by rw [sum_ite_mem, univ_inter]

/-- For nonnegative weights the cut weight is nonnegative. -/
theorem cutWeight_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    0 ≤ cutWeight W S :=
  sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hW i j

/-- For nonnegative weights the cut weight of a set is at most its volume. -/
theorem cutWeight_le_graphVolume {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    cutWeight W S ≤ graphVolume W S :=
  sum_le_sum fun i _ ↦ (degree_def W i).symm ▸ sum_le_univ_sum_of_nonneg fun j ↦ hW i j

/-- In a weighted graph, the cut weight of a set is at most its volume and at most the volume of
its complement. -/
theorem cutWeight_le_min_graphVolume {W : Matrix V V ℝ} (hW : IsWeightedGraph W) (S : Finset V) :
    cutWeight W S ≤ min (graphVolume W S) (graphVolume W Sᶜ) :=
  le_min (cutWeight_le_graphVolume hW.nonneg S)
    ((cutWeight_compl hW.symm S).symm.trans_le (cutWeight_le_graphVolume hW.nonneg Sᶜ))

/-- Loops do not contribute to cut weights: adding `diagonal c` leaves every cut weight
unchanged. -/
@[simp] theorem cutWeight_add_diagonal (W : Matrix V V ℝ) (c : V → ℝ) (S : Finset V) :
    cutWeight (W + diagonal c) S = cutWeight W S := by
  rw [cutWeight_def, cutWeight_def]
  refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ mem_compl.1 hj (h ▸ hi)
  rw [Matrix.add_apply, diagonal_apply_ne _ hij, add_zero]

/-- The normalized cut `cut(S) (1 / vol S + 1 / vol Sᶜ)` of a set of vertices. -/
noncomputable def normalizedCut (W : Matrix V V ℝ) (S : Finset V) : ℝ :=
  cutWeight W S * ((graphVolume W S)⁻¹ + (graphVolume W Sᶜ)⁻¹)

/-- The defining formula of the normalized cut. -/
theorem normalizedCut_def (W : Matrix V V ℝ) (S : Finset V) :
    normalizedCut W S = cutWeight W S * ((graphVolume W S)⁻¹ + (graphVolume W Sᶜ)⁻¹) := (rfl)

/-- The normalized cut of the empty set is `0`. -/
@[simp] theorem normalizedCut_empty (W : Matrix V V ℝ) : normalizedCut W ∅ = 0 := by
  simp [normalizedCut_def]

/-- The normalized cut of the set of all vertices is `0`. -/
@[simp] theorem normalizedCut_univ (W : Matrix V V ℝ) : normalizedCut W univ = 0 := by
  simp [normalizedCut_def]

/-- For symmetric weights, a set and its complement have the same normalized cut. -/
theorem normalizedCut_compl {W : Matrix V V ℝ} (hW : W.IsSymm) (S : Finset V) :
    normalizedCut W Sᶜ = normalizedCut W S := by
  rw [normalizedCut_def, normalizedCut_def, cutWeight_compl hW, compl_compl, add_comm]

/-- The normalized cut is nonnegative for nonnegative weights. -/
theorem normalizedCut_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (S : Finset V) :
    0 ≤ normalizedCut W S :=
  mul_nonneg (cutWeight_nonneg hW S)
    (add_nonneg (inv_nonneg.2 (graphVolume_nonneg hW S))
      (inv_nonneg.2 (graphVolume_nonneg hW Sᶜ)))

end TauCeti.WeightedGraph

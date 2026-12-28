/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Basic
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Hutchinson

/-!
# The golden-mean graph-directed system

The golden-mean system is the graph-directed system on `ℝ` with the vertices `0`, `1` and three
edges of ratio `1/2`: the edge `0 → 0` with the map `x ↦ x/2`, the edge `0 → 1` with the map
`x ↦ x/2 + 1/2`, and the edge `1 → 0` with the map `x ↦ x/2`. In a walk in its graph the
vertex `1` is always followed by `0`.

An attractor `K` satisfies `K 0 = K 0/2 ∪ (K 1/2 + 1/2)` and `K 1 = K 0/2`. Substituting the second
equation in the first shows that `K 0` is the attractor of the iterated function system
`x ↦ x/2`, `x ↦ x/4 + 1/2`, whose ratios `1/2` and `1/4` are different.
-/

public section

open Function Set
open scoped NNReal

namespace TauCeti.Examples

/-- The golden-mean graph-directed system: the edges `0`, `1`, `2` run `0 → 0`, `0 → 1`, `1 → 0` and
carry the maps `x ↦ x/2`, `x ↦ x/2 + 1/2`, `x ↦ x/2`, all of ratio `1/2`. -/
noncomputable def goldenMean : GraphIFS (Fin 2) (Fin 3) ℝ where
  toFun := ![fun x ↦ x / 2, fun x ↦ x / 2 + 1 / 2, fun x ↦ x / 2]
  ratio _ := 1 / 2
  ratio_pos _ := by positivity
  ratio_lt_one _ := NNReal.half_lt_self one_ne_zero
  lipschitz e := by
    refine .of_dist_le_mul fun x y ↦ le_of_eq ?_
    fin_cases e <;> simp [Real.dist_eq, ← sub_div, abs_div] <;> ring
  src := ![0, 0, 1]
  tgt := ![0, 1, 0]

/-- The iterated function system `x ↦ x/2`, `x ↦ x/4 + 1/2` on `ℝ`, with the ratios `1/2`, `1/4`. -/
noncomputable def goldenMeanIFS : IFS (Fin 2) ℝ where
  toFun := ![fun x ↦ x / 2, fun x ↦ x / 4 + 1 / 2]
  ratio := ![1 / 2, 1 / 4]
  ratio_pos i := by fin_cases i <;> simp
  ratio_lt_one i := by
    fin_cases i
    · exact NNReal.half_lt_self one_ne_zero
    · exact NNReal.coe_lt_coe.1 (by norm_num)
  lipschitz i := by
    refine .of_dist_le_mul fun x y ↦ le_of_eq ?_
    fin_cases i <;> simp [Real.dist_eq, ← sub_div, abs_div] <;> ring

@[simp]
theorem coe_goldenMean :
    goldenMean = ![fun x : ℝ ↦ x / 2, fun x ↦ x / 2 + 1 / 2, fun x ↦ x / 2] :=
  (rfl)

@[simp]
theorem goldenMean_ratio (e : Fin 3) : goldenMean.ratio e = 1 / 2 :=
  (rfl)

@[simp]
theorem goldenMean_src : goldenMean.src = ![0, 0, 1] :=
  (rfl)

@[simp]
theorem goldenMean_tgt : goldenMean.tgt = ![0, 1, 0] :=
  (rfl)

@[simp]
theorem coe_goldenMeanIFS : goldenMeanIFS = ![fun x : ℝ ↦ x / 2, fun x ↦ x / 4 + 1 / 2] :=
  (rfl)

@[simp]
theorem goldenMeanIFS_ratio : goldenMeanIFS.ratio = ![1 / 2, 1 / 4] :=
  (rfl)

/-- The golden-mean system is a similarity system. -/
theorem isSimilarity_goldenMean : goldenMean.IsSimilarity where
  dist_image e x y := by
    fin_cases e <;> simp [Real.dist_eq, ← sub_div, abs_div] <;> ring

/-- The equations of the golden-mean system: `K` is an attractor exactly when `K 0` is the attractor
of `x ↦ x/2`, `x ↦ x/4 + 1/2` and `K 1` is the image of `K 0` under `x ↦ x/2`. -/
theorem isAttractor_goldenMean_iff {K : Fin 2 → Set ℝ} :
    goldenMean.IsAttractor K ↔ goldenMeanIFS.IsAttractor (K 0) ∧ K 1 = (· / 2) '' K 0 := by
  have h₀ : ⋃ (e : Fin 3) (_ : goldenMean.src e = 0), goldenMean e '' K (goldenMean.tgt e) =
      (· / 2) '' K 0 ∪ (· / 2 + 1 / 2) '' K 1 := by
    ext x
    simp [Fin.exists_fin_succ]
  have h₁ : ⋃ (e : Fin 3) (_ : goldenMean.src e = 1), goldenMean e '' K (goldenMean.tgt e) =
      (· / 2) '' K 0 := by
    ext x
    simp [Fin.exists_fin_succ]
  have h : ⋃ i, goldenMeanIFS i '' K 0 =
      (· / 2) '' K 0 ∪ (· / 2 + 1 / 2) '' ((· / 2) '' K 0) := by
    ext x
    simp [div_div]
    norm_num
  constructor
  · intro hK
    have hK₁ : K 1 = (· / 2) '' K 0 := (hK.iUnion_image_eq 1).symm.trans h₁
    refine ⟨⟨hK.isCompact 0, hK.nonempty 0, h.trans (.trans ?_ (hK.iUnion_image_eq 0))⟩, hK₁⟩
    rw [h₀, hK₁]
  · rintro ⟨hK, hK₁⟩
    have hcont : Continuous fun x : ℝ ↦ x / 2 := by fun_prop
    refine ⟨Fin.forall_fin_two.2 ⟨hK.isCompact, hK₁ ▸ hK.isCompact.image hcont⟩,
      Fin.forall_fin_two.2 ⟨hK.nonempty, hK₁ ▸ hK.nonempty.image _⟩,
      Fin.forall_fin_two.2 ⟨?_, h₁.trans hK₁.symm⟩⟩
    rw [h₀, hK₁, ← h, hK.iUnion_image_eq]

/-- The golden-mean system has exactly one attractor. -/
theorem existsUnique_isAttractor_goldenMean : ∃! K, goldenMean.IsAttractor K :=
  GraphIFS.existsUnique_isAttractor (Fin.forall_fin_two.2 ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩)

/-- The set of the vertex `0` in the attractor of the golden-mean system lies in `[0, 2/3]`. -/
theorem subset_Icc_of_isAttractor_goldenMean {K : Fin 2 → Set ℝ} (hK : goldenMean.IsAttractor K) :
    K 0 ⊆ Icc 0 (2 / 3) := by
  refine (isAttractor_goldenMean_iff.1 hK).1.subset_of_isClosed isClosed_Icc
    ⟨0, by norm_num⟩ fun i x hx ↦ ?_
  rw [mem_Icc] at hx ⊢
  fin_cases i <;> simp <;> constructor <;> linarith

end TauCeti.Examples

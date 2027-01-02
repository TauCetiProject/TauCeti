/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.PerronRoot
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CantorSet
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Digits
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Hutchinson
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.MeasureEquations

/-!
# The hypotheses of the theorem of Mauldin and Williams

Let `G` be a graph-directed system of similarities of a finite-dimensional real normed space with
finitely many vertices and edges, and let `s` be the exponent at which its Perron root is `1`. If
`G` is strongly connected and satisfies the open set condition, then every set `K v` of its
attractor has positive and finite `s`-dimensional Hausdorff measure, hence Hausdorff dimension `s`
(Mauldin and Williams 1988, Theorem 3; see
`TauCeti.GraphIFS.IsAttractor.dimH_eq_of_perronRoot_eq_one`). This file has three systems on `ℝ`
which show that strong connectivity and the similarity hypothesis cannot be dropped. All of them
satisfy the open set condition, with `(0, 1)` as the open set of every vertex. Let `C` be the
middle-thirds Cantor set, of dimension `log 2 / log 3`.

## Infinite measure without strong connectivity

The system `TauCeti.Examples.cantorChain` has the vertices `0`, `1`. Each has the two loops
`x ↦ x/3` and `x ↦ (x + 2)/3` of the Cantor set, and there is one more edge, `0 → 1` with
`x ↦ (x + 1)/3`. The Perron root at `β` is `2 * 3⁻¹ ^ β`, so `s = log 2 / log 3`. The set `K 1` is
`C`, but `K 0`, which contains a scaled copy of `C` in every gap of the construction of `C`, has
infinite `s`-dimensional measure. Indeed `3⁻¹ ^ s = 1/2`, so the measures `m` of `K 0` and `c > 0`
of `C` satisfy `m = m/2 + m/2 + c/2`.

## Smaller dimension without strong connectivity

The system `TauCeti.Examples.cantorInterval` has the vertices `0`, `1` and no edge between them. The
vertex `0` has the two loops of the Cantor set, and the vertex `1` has the loops `x ↦ x/2` and
`x ↦ (x + 1)/2`, whose attractor is `[0, 1]`. The Perron root at `β` is the larger of `2 * 3⁻¹ ^ β`
and `2 * 2⁻¹ ^ β`, so `s = 1`. This is the dimension of `K 1 = [0, 1]`, but not of `K 0 = C`.

## Smaller dimension when the prescribed ratios are not exact

The ratio of an edge is only an upper bound for the Lipschitz constant of its map. The system
`TauCeti.Examples.looseCantor` has one vertex and the two loops of the Cantor set, with the ratios
`1/2` in place of `1/3`. It is strongly connected and `s = 1`, but its set is `C`.

## References

* R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*, Trans.
  Amer. Math. Soc. 309 (1988), 811–829, Theorem 3.
-/

public section

open Function MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Examples

/-- The exponent `log 2 / log 3` is the solution of `2 * 3⁻¹ ^ β = 1`. -/
private theorem two_mul_inv_three_rpow_eq_one_iff {β : ℝ} :
    2 * (3 : ℝ)⁻¹ ^ β = 1 ↔ β = Real.log 2 / Real.log 3 := by
  rw [Real.log_div_log, eq_comm (a := β), Real.logb_eq_iff_rpow_eq three_pos (by norm_num) two_pos,
    Real.inv_rpow zero_le_three, mul_inv_eq_one₀ (by positivity), eq_comm]

private theorem log_two_div_log_three_pos : 0 < Real.log 2 / Real.log 3 :=
  div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num))

/-! ### Infinite measure without strong connectivity -/

/-- Two copies of the system of the Cantor set, joined by an edge: the edges `0`, `1`, `2`, `3`, `4`
run `0 → 0`, `0 → 0`, `0 → 1`, `1 → 1`, `1 → 1` and carry the maps `x ↦ x/3`, `x ↦ (x + 2)/3`,
`x ↦ (x + 1)/3`, `x ↦ x/3`, `x ↦ (x + 2)/3`, all of ratio `1/3`. -/
noncomputable def cantorChain : GraphIFS (Fin 2) (Fin 5) ℝ where
  toFun e := digitIFS (b := 3) (by norm_num) (![0, 2, 1, 0, 2] e)
  ratio _ := 3⁻¹
  ratio_pos _ := by positivity
  ratio_lt_one _ := inv_lt_one_of_one_lt₀ (by norm_num)
  lipschitz _ := ((isSimilarity_digitIFS _).lipschitzWith_iff _).2 (by simp)
  src := ![0, 0, 0, 1, 1]
  tgt := ![0, 0, 1, 1, 1]

private theorem cantorChain_eq_digitIFS (e : Fin 5) :
    cantorChain e = digitIFS (b := 3) (by norm_num) (![0, 2, 1, 0, 2] e) :=
  rfl

@[simp]
theorem coe_cantorChain :
    cantorChain = ![fun x : ℝ ↦ x / 3, fun x ↦ (x + 2) / 3, fun x ↦ (x + 1) / 3, fun x ↦ x / 3,
      fun x ↦ (x + 2) / 3] := by
  ext e x
  rw [cantorChain_eq_digitIFS]
  fin_cases e <;> simp

@[simp]
theorem cantorChain_ratio (e : Fin 5) : cantorChain.ratio e = 3⁻¹ :=
  (rfl)

@[simp]
theorem cantorChain_src : cantorChain.src = ![0, 0, 0, 1, 1] :=
  (rfl)

@[simp]
theorem cantorChain_tgt : cantorChain.tgt = ![0, 0, 1, 1, 1] :=
  (rfl)

/-- The maps of `cantorChain` are similarities with the prescribed ratios, so strong connectivity
is the only hypothesis of the theorem of Mauldin and Williams that fails. -/
theorem isSimilarity_cantorChain : cantorChain.IsSimilarity where
  dist_image e x y := by
    rw [cantorChain_eq_digitIFS, (isSimilarity_digitIFS _).dist_image]
    simp

private theorem cantorChain_src_le_tgt : ∀ e, cantorChain.src e ≤ cantorChain.tgt e := by
  simp [Fin.forall_fin_succ]

/-- The system `cantorChain` is not strongly connected: no edge leads from the vertex `1` to the
vertex `0`. -/
theorem not_isSStronglyConnected_cantorChain : ¬ cantorChain.IsSStronglyConnected :=
  MultiDigraph.not_isSStronglyConnected_of_src_le_tgt cantorChain_src_le_tgt

/-- Two edges of `cantorChain` with the same source carry the maps of different digits. -/
private theorem cantorChain_digit_ne {e e' : Fin 5} (h : e ≠ e')
    (hsrc : cantorChain.src e = cantorChain.src e') :
    (![0, 2, 1, 0, 2] : Fin 5 → Fin 3) e ≠ ![0, 2, 1, 0, 2] e' := by
  rw [cantorChain_src] at hsrc
  revert e e'
  decide

/-- The system `cantorChain` satisfies the open set condition, with the open set `(0, 1)` at both
vertices. -/
theorem openSetCondition_cantorChain : cantorChain.OpenSetCondition :=
  GraphIFS.openSetCondition_iff.2 ⟨fun _ ↦ Ioo 0 1, fun _ ↦ isOpen_Ioo, by simp,
    fun e ↦ by rw [cantorChain_eq_digitIFS]; exact mapsTo_digitIFS_Ioo _ _,
    fun e e' h hsrc ↦ by
      rw [cantorChain_eq_digitIFS, cantorChain_eq_digitIFS]
      exact disjoint_digitIFS_image_Ioo _ (cantorChain_digit_ne h hsrc)⟩

/-- The weighted incidence matrices of `cantorChain`. -/
theorem weightMatrix_cantorChain (β : ℝ) :
    cantorChain.weightMatrix β =
      !![2 * (3 : ℝ)⁻¹ ^ β, (3 : ℝ)⁻¹ ^ β; 0, 2 * (3 : ℝ)⁻¹ ^ β] := by
  ext u v
  rw [GraphIFS.weightMatrix_apply, Finset.sum_filter, Fin.sum_univ_five]
  fin_cases u <;> fin_cases v <;> simp [two_mul]

/-- The Perron root of `cantorChain` at the exponent `β` is `2 * 3⁻¹ ^ β`. -/
theorem perronRoot_cantorChain (β : ℝ) : cantorChain.perronRoot β = 2 * (3 : ℝ)⁻¹ ^ β := by
  rw [cantorChain.perronRoot_eq_iSup_of_src_le_tgt cantorChain_src_le_tgt, weightMatrix_cantorChain,
    iSup, Fin.range_fin_two, sSup_pair]
  simp

/-- The Perron root of `cantorChain` is `1` at the dimension `log 2 / log 3` of the Cantor set. -/
theorem perronRoot_cantorChain_eq_one_iff {β : ℝ} :
    cantorChain.perronRoot β = 1 ↔ β = Real.log 2 / Real.log 3 := by
  rw [perronRoot_cantorChain, two_mul_inv_three_rpow_eq_one_iff]

/-- The system `cantorChain` has exactly one attractor. -/
theorem existsUnique_isAttractor_cantorChain : ∃! K, cantorChain.IsAttractor K :=
  GraphIFS.existsUnique_isAttractor (Fin.forall_fin_two.2 ⟨⟨0, by simp⟩, ⟨3, by simp⟩⟩)

/-- The set of the vertex `1` in the attractor of `cantorChain` is the Cantor set. -/
theorem eq_cantorSet_of_isAttractor_cantorChain {K : Fin 2 → Set ℝ}
    (hK : cantorChain.IsAttractor K) : K 1 = cantorSet := by
  refine eq_cantorSet_of_image_union_image_eq (hK.isCompact 1) (hK.nonempty 1) ?_
  conv_rhs => rw [← hK.iUnion_image_eq 1]
  ext x
  simp [Fin.exists_fin_succ, add_comm]

/-- **Strong connectivity is needed for finite measure.** The Perron root of `cantorChain` is `1` at
the exponent `log 2 / log 3`, but the set of the vertex `0` in its attractor has infinite Hausdorff
measure in this dimension. -/
theorem hausdorffMeasure_eq_top_of_isAttractor_cantorChain {K : Fin 2 → Set ℝ}
    (hK : cantorChain.IsAttractor K) : μH[Real.log 2 / Real.log 3] (K 0) = ∞ := by
  have hs := log_two_div_log_three_pos
  have := Measure.nullSingletonClass_hausdorff ℝ hs
  have hI := hK.subset_of_isClosed (C := fun _ ↦ Icc 0 1) (fun _ ↦ isClosed_Icc) (fun _ ↦ by simp)
    fun e ↦ by rw [cantorChain_eq_digitIFS]; exact mapsTo_digitIFS_Icc _ _
  have hC : μH[Real.log 2 / Real.log 3] (K 1) ≠ 0 := by
    rw [eq_cantorSet_of_isAttractor_cantorChain hK, hausdorffMeasure_cantorSet]
    exact one_ne_zero
  have hr : ((3⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (Real.log 2 / Real.log 3) = 2⁻¹ := by
    rw [← ENNReal.coe_rpow_of_nonneg _ hs.le, ← ENNReal.coe_two, ← ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_inj, ← NNReal.coe_inj]
    simpa using eq_inv_of_mul_eq_one_right (two_mul_inv_three_rpow_eq_one_iff.2 rfl)
  have key := hK.hausdorffMeasure_eq_sum isSimilarity_cantorChain (s := Real.log 2 / Real.log 3)
    (v := 0) fun e he e' he' h ↦ by
      simp only [onFun, cantorChain_eq_digitIFS]
      exact aedisjoint_digitIFS_image _ (cantorChain_digit_ne h (by simp_all)) (hI _) (hI _)
  have hout : cantorChain.outEdges 0 = {0, 1, 2} := by
    ext e
    fin_cases e <;> simp
  simp only [hout, cantorChain_ratio, hr] at key
  -- The measures `m` and `c` of `K 0` and `K 1` satisfy `m = m + c / 2`, and `c ≠ 0`.
  by_contra hm
  refine hC ?_
  have : μH[Real.log 2 / Real.log 3] (K 0) + 2⁻¹ * μH[Real.log 2 / Real.log 3] (K 1) =
      μH[Real.log 2 / Real.log 3] (K 0) + 0 := by
    conv_rhs => rw [add_zero, key]
    simp [← add_assoc, ← add_mul, ENNReal.inv_two_add_inv_two]
  simpa using (ENNReal.add_right_inj hm).1 this

/-! ### Smaller dimension without strong connectivity -/

/-- The systems of the Cantor set and of the interval `[0, 1]`, side by side: the edges `0`, `1` are
loops at the vertex `0` with the maps `x ↦ x/3`, `x ↦ (x + 2)/3` of ratio `1/3`, and the edges `2`,
`3` are loops at the vertex `1` with the maps `x ↦ x/2`, `x ↦ (x + 1)/2` of ratio `1/2`. -/
noncomputable def cantorInterval : GraphIFS (Fin 2) (Fin 4) ℝ where
  toFun := ![digitIFS (b := 3) (by norm_num) 0, digitIFS (b := 3) (by norm_num) 2,
    digitIFS one_lt_two 0, digitIFS one_lt_two 1]
  ratio := ![3⁻¹, 3⁻¹, 2⁻¹, 2⁻¹]
  ratio_pos e := by fin_cases e <;> simp
  ratio_lt_one e := by fin_cases e <;> exact inv_lt_one_of_one_lt₀ (by norm_num)
  lipschitz e := by
    fin_cases e <;> exact ((isSimilarity_digitIFS _).lipschitzWith_iff _).2 (by simp)
  src := ![0, 0, 1, 1]
  tgt := ![0, 0, 1, 1]

private theorem cantorInterval_eq_digitIFS :
    cantorInterval = ![digitIFS (b := 3) (by norm_num) 0, digitIFS (b := 3) (by norm_num) 2,
      digitIFS one_lt_two 0, digitIFS one_lt_two 1] :=
  rfl

@[simp]
theorem coe_cantorInterval :
    cantorInterval =
      ![fun x : ℝ ↦ x / 3, fun x ↦ (x + 2) / 3, fun x ↦ x / 2, fun x ↦ (x + 1) / 2] := by
  ext e x
  rw [cantorInterval_eq_digitIFS]
  fin_cases e <;> simp

@[simp]
theorem cantorInterval_ratio : cantorInterval.ratio = ![3⁻¹, 3⁻¹, 2⁻¹, 2⁻¹] :=
  (rfl)

@[simp]
theorem cantorInterval_src : cantorInterval.src = ![0, 0, 1, 1] :=
  (rfl)

@[simp]
theorem cantorInterval_tgt : cantorInterval.tgt = ![0, 0, 1, 1] :=
  (rfl)

/-- The maps of `cantorInterval` are similarities with the prescribed ratios, so strong connectivity
is the only hypothesis of the theorem of Mauldin and Williams that fails. -/
theorem isSimilarity_cantorInterval : cantorInterval.IsSimilarity where
  dist_image e x y := by
    rw [cantorInterval_eq_digitIFS]
    fin_cases e <;> exact ((isSimilarity_digitIFS _).dist_image _ x y).trans (by simp)

private theorem cantorInterval_src_le_tgt (e : Fin 4) :
    cantorInterval.src e ≤ cantorInterval.tgt e := by
  simp

/-- The system `cantorInterval` is not strongly connected: no edge joins its two vertices. -/
theorem not_isSStronglyConnected_cantorInterval : ¬ cantorInterval.IsSStronglyConnected :=
  MultiDigraph.not_isSStronglyConnected_of_src_le_tgt cantorInterval_src_le_tgt

/-- The system `cantorInterval` satisfies the open set condition, with the open set `(0, 1)` at both
vertices. -/
theorem openSetCondition_cantorInterval : cantorInterval.OpenSetCondition := by
  refine GraphIFS.openSetCondition_iff.2 ⟨fun _ ↦ Ioo 0 1, fun _ ↦ isOpen_Ioo, by simp,
    fun e ↦ ?_, fun e e' h hsrc ↦ ?_⟩ <;>
  rw [cantorInterval_eq_digitIFS]
  · fin_cases e <;> exact mapsTo_digitIFS_Ioo _ _
  · fin_cases e <;> fin_cases e' <;>
      first
      | exact absurd rfl h
      | exact disjoint_digitIFS_image_Ioo _ (by decide)
      | simp at hsrc

/-- The weighted incidence matrices of `cantorInterval`. -/
theorem weightMatrix_cantorInterval (β : ℝ) :
    cantorInterval.weightMatrix β = !![2 * (3 : ℝ)⁻¹ ^ β, 0; 0, 2 * (2 : ℝ)⁻¹ ^ β] := by
  ext u v
  rw [GraphIFS.weightMatrix_apply, Finset.sum_filter, Fin.sum_univ_four]
  fin_cases u <;> fin_cases v <;> simp [two_mul]

/-- The Perron root of `cantorInterval` at the exponent `β` is the larger of `2 * 3⁻¹ ^ β` and
`2 * 2⁻¹ ^ β`. -/
theorem perronRoot_cantorInterval (β : ℝ) :
    cantorInterval.perronRoot β = max (2 * (3 : ℝ)⁻¹ ^ β) (2 * (2 : ℝ)⁻¹ ^ β) := by
  rw [cantorInterval.perronRoot_eq_iSup_of_src_le_tgt cantorInterval_src_le_tgt,
    weightMatrix_cantorInterval, iSup, Fin.range_fin_two, sSup_pair]
  simp

/-- The Perron root of `cantorInterval` is `1` at the exponent `1`. -/
theorem perronRoot_cantorInterval_one : cantorInterval.perronRoot 1 = 1 := by
  rw [perronRoot_cantorInterval]
  norm_num

/-- The attractor of `cantorInterval` consists of the Cantor set and the interval `[0, 1]`. -/
theorem isAttractor_cantorInterval_iff {K : Fin 2 → Set ℝ} :
    cantorInterval.IsAttractor K ↔ K = ![cantorSet, Icc 0 1] := by
  have h : cantorInterval.IsAttractor ![cantorSet, Icc 0 1] := by
    refine ⟨Fin.forall_fin_two.2 ⟨isCompact_cantorSet, isCompact_Icc⟩,
      Fin.forall_fin_two.2 ⟨⟨0, zero_mem_cantorSet⟩, by simp⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · refine Eq.trans ?_ cantorSet_eq_union_halves.symm
      ext x
      simp [Fin.exists_fin_succ, add_comm]
    · refine Eq.trans ?_ (isAttractor_digitIFS one_lt_two).iUnion_image_eq
      ext x
      simp [Fin.exists_fin_succ]
  exact ⟨fun hK ↦ hK.unique h, fun hK ↦ hK ▸ h⟩

/-- The set of the vertex `1` in the attractor of `cantorInterval` has the dimension `1`, the
exponent at which the Perron root is `1`. -/
theorem dimH_one_of_isAttractor_cantorInterval {K : Fin 2 → Set ℝ}
    (hK : cantorInterval.IsAttractor K) : dimH (K 1) = 1 := by
  rw [isAttractor_cantorInterval_iff.1 hK]
  exact (Real.dimH_of_nonempty_interior (by simp [interior_Icc])).trans (by simp)

/-- **Strong connectivity is needed for the dimension.** The Perron root of `cantorInterval` is `1`
at the exponent `1`, but the set of the vertex `0` in its attractor has a smaller dimension. -/
theorem dimH_zero_lt_one_of_isAttractor_cantorInterval {K : Fin 2 → Set ℝ}
    (hK : cantorInterval.IsAttractor K) : dimH (K 0) < 1 := by
  rw [isAttractor_cantorInterval_iff.1 hK]
  exact dimH_cantorSet_lt_one

/-! ### Smaller dimension when the prescribed ratios are not exact -/

/-- The system of the Cantor set with ratios that are too large: over a graph with one vertex, the
loops `x ↦ x/3` and `x ↦ (x + 2)/3`, with the Lipschitz bound `1/2`. -/
noncomputable def looseCantor : GraphIFS Unit (Fin 2) ℝ where
  toFun e := digitIFS (b := 3) (by norm_num) (![0, 2] e)
  ratio _ := 2⁻¹
  ratio_pos _ := by positivity
  ratio_lt_one _ := inv_lt_one_of_one_lt₀ (by norm_num)
  lipschitz _ := ((isSimilarity_digitIFS _).lipschitzWith_iff _).2 <| by
    rw [digitIFS_ratio]
    gcongr
    norm_num
  src _ := ()
  tgt _ := ()

private theorem looseCantor_eq_digitIFS (e : Fin 2) :
    looseCantor e = digitIFS (b := 3) (by norm_num) (![0, 2] e) :=
  rfl

@[simp]
theorem coe_looseCantor : looseCantor = ![fun x : ℝ ↦ x / 3, fun x ↦ (x + 2) / 3] := by
  ext e x
  rw [looseCantor_eq_digitIFS]
  fin_cases e <;> simp

@[simp]
theorem looseCantor_ratio (e : Fin 2) : looseCantor.ratio e = 2⁻¹ :=
  (rfl)

/-- The ratios of `looseCantor` are not the factors by which its maps scale distances. -/
theorem not_isSimilarity_looseCantor : ¬ looseCantor.IsSimilarity := fun h ↦ by
  have := h.dist_image 0 1 0
  norm_num [Real.dist_eq] at this

/-- The system `looseCantor` is strongly connected: its one vertex has a loop. -/
theorem isSStronglyConnected_looseCantor : looseCantor.IsSStronglyConnected :=
  MultiDigraph.isSStronglyConnected_iff_forall_transGen.2 fun _ _ ↦ .single ⟨0, rfl, rfl⟩

/-- The system `looseCantor` satisfies the open set condition, with the open set `(0, 1)`. -/
theorem openSetCondition_looseCantor : looseCantor.OpenSetCondition :=
  GraphIFS.openSetCondition_iff.2 ⟨fun _ ↦ Ioo 0 1, fun _ ↦ isOpen_Ioo, by simp,
    fun e ↦ by rw [looseCantor_eq_digitIFS]; exact mapsTo_digitIFS_Ioo _ _,
    fun e e' h _ ↦ by
      rw [looseCantor_eq_digitIFS, looseCantor_eq_digitIFS]
      exact disjoint_digitIFS_image_Ioo _ (by revert e e'; decide)⟩

/-- The Perron root of `looseCantor` is `1` at the exponent `1`. -/
theorem perronRoot_looseCantor_one : looseCantor.perronRoot 1 = 1 := by
  rw [GraphIFS.perronRoot_eq_sum_of_subsingleton]
  norm_num

/-- The set of the vertex of `looseCantor` in its attractor is the Cantor set. -/
theorem isAttractor_looseCantor_iff {K : Unit → Set ℝ} :
    looseCantor.IsAttractor K ↔ K = fun _ ↦ cantorSet := by
  have h : looseCantor.IsAttractor fun _ ↦ cantorSet := by
    refine ⟨fun _ ↦ isCompact_cantorSet, fun _ ↦ ⟨0, zero_mem_cantorSet⟩, fun _ ↦ ?_⟩
    refine Eq.trans ?_ cantorSet_eq_union_halves.symm
    ext x
    simp [Fin.exists_fin_succ, add_comm]
  exact ⟨fun hK ↦ hK.unique h, fun hK ↦ hK ▸ h⟩

/-- **The similarity hypothesis is needed.** The Perron root of `looseCantor` is `1` at the exponent
`1`, but the set of its vertex in its attractor has a smaller dimension. -/
theorem dimH_lt_one_of_isAttractor_looseCantor {K : Unit → Set ℝ}
    (hK : looseCantor.IsAttractor K) (v : Unit) : dimH (K v) < 1 := by
  rw [isAttractor_looseCantor_iff.1 hK]
  exact dimH_cantorSet_lt_one

end TauCeti.Examples

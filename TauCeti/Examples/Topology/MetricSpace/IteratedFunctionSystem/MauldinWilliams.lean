/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.PerronRoot
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.OpenSetCondition
public import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Similarity.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CantorSet
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.Digits
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.HausdorffMeasure
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.GraphDirected.Hutchinson

/-!
# The hypotheses of the theorem of Mauldin and Williams

Let `G` be a graph-directed system of similarities of a finite-dimensional real normed space with
finitely many vertices and edges, and let `s` be the exponent at which its Perron root is `1`. If
`G` is strongly connected and satisfies the open set condition, then every set `K v` of its
attractor has positive and finite `s`-dimensional Hausdorff measure, hence Hausdorff dimension `s`
(Mauldin and Williams 1988, Theorem 3). This file has three systems on `ℝ` which show that strong
connectivity and the similarity hypothesis cannot be dropped. In all of them `(0, 1)` serves as the
open set of every vertex. Let `C` be the middle-thirds Cantor set, of dimension `log 2 / log 3`.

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

## Smaller dimension for maps that are not similarities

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

/-! ### Maps of digits -/

section Digits

variable {b : ℕ} (hb : 1 < b) {d d' : Fin b}

private theorem dist_digitIFS (d : Fin b) (x y : ℝ) :
    dist (digitIFS hb d x) (digitIFS hb d y) = ((b : ℝ≥0)⁻¹ : ℝ≥0) * dist x y := by
  simp [Real.dist_eq, div_eq_inv_mul]

private theorem lipschitzWith_digitIFS (d : Fin b) {r : ℝ≥0} (hr : (b : ℝ≥0)⁻¹ ≤ r) :
    LipschitzWith r (digitIFS hb d) :=
  ((digitIFS hb).lipschitz d).weaken (by simpa using hr)

private theorem mapsTo_digitIFS_Icc (d : Fin b) : MapsTo (digitIFS hb d) (Icc 0 1) (Icc 0 1) := by
  intro x hx
  have hb₀ : (0 : ℝ) < b := by positivity
  have hd : ((d : ℕ) : ℝ) + 1 ≤ b := mod_cast d.isLt
  rw [digitIFS_apply]
  exact ⟨div_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)) hb₀.le,
    (div_le_one hb₀).2 (by linarith [hx.2])⟩

private theorem mapsTo_digitIFS_Ioo (d : Fin b) : MapsTo (digitIFS hb d) (Ioo 0 1) (Ioo 0 1) := by
  intro x hx
  have hb₀ : (0 : ℝ) < b := by positivity
  have hd : ((d : ℕ) : ℝ) + 1 ≤ b := mod_cast d.isLt
  rw [digitIFS_apply]
  exact ⟨div_pos (add_pos_of_pos_of_nonneg hx.1 (Nat.cast_nonneg _)) hb₀,
    (div_lt_one hb₀).2 (by linarith [hx.2])⟩

/-- The images of `(0, 1)` under the maps of two different digits are disjoint. -/
private theorem disjoint_digitIFS_image_Ioo (h : d ≠ d') :
    Disjoint (digitIFS hb d '' Ioo 0 1) (digitIFS hb d' '' Ioo 0 1) := by
  wlog hlt : d < d' generalizing d d'
  · exact (this h.symm (h.lt_or_gt.resolve_left hlt)).symm
  have hd : ((d : ℕ) : ℝ) + 1 ≤ (d' : ℕ) := mod_cast hlt
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  rw [digitIFS_apply, digitIFS_apply, div_left_inj₀ (by positivity)] at hxy
  linarith [hx.2, hy.1]

/-- The images of two subsets of `[0, 1]` under the maps of two different digits meet in at most one
point, so in a set of measure zero in every positive dimension. -/
private theorem aedisjoint_digitIFS_image {s : ℝ} (hs : 0 < s) (h : d ≠ d') {A A' : Set ℝ}
    (hA : A ⊆ Icc 0 1) (hA' : A' ⊆ Icc 0 1) :
    AEDisjoint μH[s] (digitIFS hb d '' A) (digitIFS hb d' '' A') := by
  wlog hlt : d < d' generalizing d d' A A'
  · exact (this h.symm hA' hA (h.lt_or_gt.resolve_left hlt)).symm
  have hd : ((d : ℕ) : ℝ) + 1 ≤ (d' : ℕ) := mod_cast hlt
  have := Measure.nullSingletonClass_hausdorff ℝ hs
  refine measure_mono_null (t := {((d' : ℕ) : ℝ) / b}) ?_ (measure_singleton _)
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
  rw [digitIFS_apply, digitIFS_apply, div_left_inj₀ (by positivity)] at hxy
  rw [mem_singleton_iff, digitIFS_apply, div_left_inj₀ (by positivity)]
  linarith [(hA hx).2, (hA' hy).1]

end Digits

/-- A graph with the vertices `0`, `1` and no edge from `1` to `0` is not strongly connected. -/
private theorem not_isSStronglyConnected {E : Type*} {G : MultiDigraph (Fin 2) E}
    (h : ∀ e, G.src e ≤ G.tgt e) : ¬ G.IsSStronglyConnected := fun hG ↦ by
  have hle {u v : Fin 2} (huv : Relation.TransGen (fun u v ↦ ∃ e, G.src e = u ∧ G.tgt e = v) u v) :
      u ≤ v := by
    induction huv with
    | single he =>
      obtain ⟨e, rfl, rfl⟩ := he
      exact h e
    | tail _ he ih =>
      obtain ⟨e, rfl, rfl⟩ := he
      exact ih.trans (h e)
  exact absurd (hle (MultiDigraph.isSStronglyConnected_iff_forall_transGen.1 hG 1 0)) (by decide)

/-- The exponent `log 2 / log 3` is the solution of `2 * 3⁻¹ ^ β = 1`. -/
private theorem two_mul_inv_three_rpow_eq_one_iff {β : ℝ} :
    2 * (3 : ℝ)⁻¹ ^ β = 1 ↔ β = Real.log 2 / Real.log 3 := by
  rw [Real.log_div_log, eq_comm (a := β), Real.logb_eq_iff_rpow_eq three_pos (by norm_num) two_pos,
    Real.inv_rpow zero_le_three, mul_inv_eq_one₀ (by positivity), eq_comm]

private theorem log_two_div_log_three_pos : 0 < Real.log 2 / Real.log 3 :=
  div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num))

private theorem dimH_cantorSet_lt_one : dimH cantorSet < 1 := by
  rw [dimH_cantorSet, ENNReal.ofReal_lt_one, div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log two_pos (by norm_num)

/-! ### Infinite measure without strong connectivity -/

/-- Two copies of the system of the Cantor set, joined by an edge: the edges `0`, `1`, `2`, `3`, `4`
run `0 → 0`, `0 → 0`, `0 → 1`, `1 → 1`, `1 → 1` and carry the maps `x ↦ x/3`, `x ↦ (x + 2)/3`,
`x ↦ (x + 1)/3`, `x ↦ x/3`, `x ↦ (x + 2)/3`, all of ratio `1/3`. -/
noncomputable def cantorChain : GraphIFS (Fin 2) (Fin 5) ℝ where
  toFun e := digitIFS (b := 3) (by norm_num) (![0, 2, 1, 0, 2] e)
  ratio _ := 3⁻¹
  ratio_pos _ := by positivity
  ratio_lt_one _ := inv_lt_one_of_one_lt₀ (by norm_num)
  lipschitz _ := lipschitzWith_digitIFS _ _ (by simp)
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

theorem isSimilarity_cantorChain : cantorChain.IsSimilarity where
  dist_image e x y := by
    rw [cantorChain_eq_digitIFS, dist_digitIFS]
    simp

private theorem cantorChain_src_le_tgt : ∀ e, cantorChain.src e ≤ cantorChain.tgt e := by
  simp [Fin.forall_fin_succ]

/-- No edge leads from the vertex `1` to the vertex `0`. -/
theorem not_isSStronglyConnected_cantorChain : ¬ cantorChain.IsSStronglyConnected :=
  not_isSStronglyConnected cantorChain_src_le_tgt

/-- Two edges of `cantorChain` with the same source carry the maps of different digits. -/
private theorem cantorChain_digit_ne {e e' : Fin 5} (h : e ≠ e')
    (hsrc : cantorChain.src e = cantorChain.src e') :
    (![0, 2, 1, 0, 2] : Fin 5 → Fin 3) e ≠ ![0, 2, 1, 0, 2] e' := by
  rw [cantorChain_src] at hsrc
  revert e e'
  decide

/-- The maps of `cantorChain` send `(0, 1)` into itself. With
`TauCeti.Examples.disjoint_cantorChain_image_Ioo`, this is the open set condition with the open set
`(0, 1)` at both vertices. -/
theorem mapsTo_cantorChain_Ioo (e : Fin 5) : MapsTo (cantorChain e) (Ioo 0 1) (Ioo 0 1) :=
  mapsTo_digitIFS_Ioo _ _

/-- The images of `(0, 1)` under two edges of `cantorChain` with the same source are disjoint. -/
theorem disjoint_cantorChain_image_Ioo {e e' : Fin 5} (h : e ≠ e')
    (hsrc : cantorChain.src e = cantorChain.src e') :
    Disjoint (cantorChain e '' Ioo 0 1) (cantorChain e' '' Ioo 0 1) :=
  disjoint_digitIFS_image_Ioo _ (cantorChain_digit_ne h hsrc)

/-- The Perron root of `cantorChain` at the exponent `β` is `2 * 3⁻¹ ^ β`. -/
theorem perronRoot_cantorChain (β : ℝ) : cantorChain.perronRoot β = 2 * (3 : ℝ)⁻¹ ^ β := by
  have h (v : Fin 2) : cantorChain.weightMatrix β v v = 2 * (3 : ℝ)⁻¹ ^ β := by
    rw [GraphIFS.weightMatrix_apply, Finset.sum_filter, Fin.sum_univ_five]
    fin_cases v <;> simp [two_mul]
  simp only [cantorChain.perronRoot_eq_iSup_of_src_le_tgt cantorChain_src_le_tgt, h, ciSup_const]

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
  have hI := hK.subset_of_isClosed (C := fun _ ↦ Icc 0 1) (fun _ ↦ isClosed_Icc) (fun _ ↦ by simp)
    fun e ↦ mapsTo_digitIFS_Icc _ _
  have hC : μH[Real.log 2 / Real.log 3] (K 1) ≠ 0 :=
    eq_cantorSet_of_isAttractor_cantorChain hK ▸ hausdorffMeasure_cantorSet_pos.ne'
  have hr : ((3⁻¹ : ℝ≥0) : ℝ≥0∞) ^ (Real.log 2 / Real.log 3) = 2⁻¹ := by
    rw [← ENNReal.coe_rpow_of_nonneg _ hs.le, ← ENNReal.coe_two, ← ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_inj, ← NNReal.coe_inj]
    simpa using eq_inv_of_mul_eq_one_right (two_mul_inv_three_rpow_eq_one_iff.2 rfl)
  have key := hK.hausdorffMeasure_eq_sum isSimilarity_cantorChain hs.le (v := 0) fun e he e' he' h ↦
    aedisjoint_digitIFS_image _ hs (cantorChain_digit_ne h (by simp_all)) (hI _) (hI _)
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
  lipschitz e := by fin_cases e <;> exact lipschitzWith_digitIFS _ _ (by simp)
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

theorem isSimilarity_cantorInterval : cantorInterval.IsSimilarity where
  dist_image e x y := by
    rw [cantorInterval_eq_digitIFS]
    fin_cases e <;> exact (dist_digitIFS _ _ x y).trans (by simp)

private theorem cantorInterval_src_le_tgt (e : Fin 4) :
    cantorInterval.src e ≤ cantorInterval.tgt e := by
  simp

/-- No edge joins the two vertices. -/
theorem not_isSStronglyConnected_cantorInterval : ¬ cantorInterval.IsSStronglyConnected :=
  not_isSStronglyConnected cantorInterval_src_le_tgt

/-- The maps of `cantorInterval` send `(0, 1)` into itself. With
`TauCeti.Examples.disjoint_cantorInterval_image_Ioo`, this is the open set condition with the open
set `(0, 1)` at both vertices. -/
theorem mapsTo_cantorInterval_Ioo (e : Fin 4) : MapsTo (cantorInterval e) (Ioo 0 1) (Ioo 0 1) := by
  rw [cantorInterval_eq_digitIFS]
  fin_cases e <;> exact mapsTo_digitIFS_Ioo _ _

/-- The images of `(0, 1)` under two edges of `cantorInterval` with the same source are disjoint. -/
theorem disjoint_cantorInterval_image_Ioo {e e' : Fin 4} (h : e ≠ e')
    (hsrc : cantorInterval.src e = cantorInterval.src e') :
    Disjoint (cantorInterval e '' Ioo 0 1) (cantorInterval e' '' Ioo 0 1) := by
  rw [cantorInterval_eq_digitIFS]
  fin_cases e <;> fin_cases e' <;>
    first
    | exact absurd rfl h
    | exact disjoint_digitIFS_image_Ioo _ (by decide)
    | simp at hsrc

/-- The Perron root of `cantorInterval` at the exponent `β` is the larger of `2 * 3⁻¹ ^ β` and
`2 * 2⁻¹ ^ β`. -/
theorem perronRoot_cantorInterval (β : ℝ) :
    cantorInterval.perronRoot β = max (2 * (3 : ℝ)⁻¹ ^ β) (2 * (2 : ℝ)⁻¹ ^ β) := by
  have h₀ : cantorInterval.weightMatrix β 0 0 = 2 * (3 : ℝ)⁻¹ ^ β := by
    simp [Finset.sum_filter, Fin.sum_univ_four, two_mul]
  have h₁ : cantorInterval.weightMatrix β 1 1 = 2 * (2 : ℝ)⁻¹ ^ β := by
    simp [Finset.sum_filter, Fin.sum_univ_four, two_mul]
  rw [cantorInterval.perronRoot_eq_iSup_of_src_le_tgt cantorInterval_src_le_tgt, ← h₀, ← h₁]
  have hb := finite_range fun v ↦ cantorInterval.weightMatrix β v v
  exact (ciSup_le (Fin.forall_fin_two.2 ⟨le_max_left _ _, le_max_right _ _⟩)).antisymm
    (max_le (le_ciSup hb.bddAbove 0) (le_ciSup hb.bddAbove 1))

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
    · have h₂ : Icc (0 : ℝ) 1 = (· / 2) '' Icc 0 1 ∪ (fun x ↦ (x + 1) / 2) '' Icc 0 1 := by
        have h₀ : (fun x : ℝ ↦ x / 2) = fun x ↦ 2⁻¹ * x + 0 := by
          ext x
          ring
        have h₁ : (fun x : ℝ ↦ (x + 1) / 2) = fun x ↦ 2⁻¹ * x + 2⁻¹ := by
          ext x
          ring
        rw [h₀, h₁, image_affine_Icc (by norm_num), image_affine_Icc (by norm_num)]
        norm_num [Icc_union_Icc_eq_Icc]
      refine Eq.trans ?_ h₂.symm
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

/-! ### Smaller dimension for maps that are not similarities -/

/-- The system of the Cantor set with ratios that are too large: over a graph with one vertex, the
loops `x ↦ x/3` and `x ↦ (x + 2)/3`, with the Lipschitz bound `1/2`. -/
noncomputable def looseCantor : GraphIFS Unit (Fin 2) ℝ where
  toFun e := digitIFS (b := 3) (by norm_num) (![0, 2] e)
  ratio _ := 2⁻¹
  ratio_pos _ := by positivity
  ratio_lt_one _ := inv_lt_one_of_one_lt₀ (by norm_num)
  lipschitz _ := lipschitzWith_digitIFS _ _ (by gcongr; norm_num)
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

/-- A graph with one vertex and a loop is strongly connected. -/
theorem isSStronglyConnected_looseCantor : looseCantor.IsSStronglyConnected :=
  MultiDigraph.isSStronglyConnected_iff_forall_transGen.2 fun _ _ ↦ .single ⟨0, rfl, rfl⟩

/-- The system `looseCantor` satisfies the open set condition, with the open set `(0, 1)`. -/
theorem openSetCondition_looseCantor : looseCantor.toIFS.OpenSetCondition :=
  IFS.openSetCondition_iff.2 ⟨Ioo 0 1, isOpen_Ioo, by simp, fun _ ↦ mapsTo_digitIFS_Ioo _ _,
    fun e e' h ↦ disjoint_digitIFS_image_Ioo _ (by revert e e'; decide)⟩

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

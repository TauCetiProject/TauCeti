/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.TimeConstant
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.ProductMeasure

/-!
# First-passage percolation: the Hammersley–Welsh inequality

Consider i.i.d. nonnegative edge weights of law `ν` on the lattice `ι → ℤ`. Along any coordinate
axis `eᵢ`, the straight path gives `μ(eᵢ) ≤ E τ` (`timeConstantAt_single_le_lintegral`). When the
lattice has at least two directions (`Nontrivial ι`, in particular `ℤ^d` for `d ≥ 2`), comparing
the straight path from `0` to `n eᵢ` with the length-`(n + 2)` parallel detour through a second
direction `eⱼ` yields the quantitative additive bound

    meanPassageTime ν (n • eᵢ) + (n b - (n + 2) a) · ν([b, ∞))ⁿ · ν([0, a])ⁿ⁺² ≤ n · E τ

for all `a, b : ℝ≥0` and `n : ℕ`, where `n b - (n + 2) a` is truncated subtraction in `ℝ≥0`. If `ν`
is not a point mass, then `0 < ν([0, a])` and `0 < ν([b, ∞))` for some `a < b`
(`MeasureTheory.Measure.exists_lt_measure_Iic_pos_measure_Ici_pos`); choosing `n > 2 a / (b - a)`
makes the additive term positive and gives the strict Hammersley–Welsh inequality `μ(eᵢ) < E τ`
whenever `μ(eᵢ) < ∞` (in particular whenever `E T(0, eᵢ) < ∞` or `E τ < ∞`).

For sharpness checks and an explicit `1 / 768` bound on `{1, 2}`, see
`TauCeti.Examples.Probability.Percolation.HammersleyWelsh`.

## Main results

* `TauCeti.FirstPassage.meanPassageTime_nsmul_single_add_le`: quantitative Hammersley–Welsh
  additive bound for expected passage times along axis `i` when a second axis `j ≠ i` exists.
* `TauCeti.FirstPassage.timeConstantAt_single_add_le`: normalized quantitative Hammersley–Welsh
  additive bound for the axial time constant.
* `TauCeti.FirstPassage.timeConstantAt_single_lt_lintegral_iff`,
  `TauCeti.FirstPassage.timeConstantAt_single_lt_lintegral_of_meanPassageTime_lt_top`,
  `TauCeti.FirstPassage.timeConstantAt_single_lt_lintegral`: the Hammersley–Welsh strict
  inequality on any lattice with `Nontrivial ι`.
* `TauCeti.FirstPassage.timeConstant_lt_lintegral_iff`,
  `TauCeti.FirstPassage.timeConstant_lt_lintegral_of_meanPassageTime_lt_top`,
  `TauCeti.FirstPassage.timeConstant_lt_lintegral`: the Hammersley–Welsh strict inequality on `ℤ^d`
  for `d ≥ 2`.

## References

* A. Auffinger, M. Damron and J. Hanson, *50 years of first-passage percolation*, University
  Lecture Series 68, American Mathematical Society, 2017; arXiv:1511.03262v2, Theorem 2.4, p. 10
  (page of the arXiv version).
* J. M. Hammersley and D. J. A. Welsh, *First-passage percolation, subadditive processes,
  stochastic networks, and generalized renewal theory*, in Bernoulli–Bayes–Laplace Anniversary
  Volume, Springer, 1965, 61–110.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti.FirstPassage

/-! ### Detour paths and disjoint edge cylinders -/

section Detour

variable {ι : Type*} [DecidableEq ι]

private def detourPath (i j : ι) (n : ℕ) : List (ι × Bool) :=
  (j, true) :: (List.replicate n (i, true) ++ [(j, false)])

private theorem pathEnd_detourPath (i j : ι) (n : ℕ) :
    pathEnd 0 (detourPath i j n) = n • Pi.single i 1 := by
  rw [detourPath, pathEnd_cons, pathEnd_append, pathEnd_cons, pathEnd_nil, pathEnd_def]
  simp only [stepVec_true, stepVec_false, List.map_replicate, List.sum_replicate, zero_add]
  abel

private theorem pathWeight_detourPath (τ : ι × (ι → ℤ) → ℝ≥0) (i j : ι) (n : ℕ) :
    pathWeight τ 0 (detourPath i j n) =
      τ (j, 0) + (∑ k ∈ Finset.range n, τ (i, Pi.single j 1 + k • Pi.single i 1)) +
        τ (j, n • Pi.single i 1) := by
  simp only [detourPath, pathWeight_cons, Bool.false_eq_true, ↓reduceIte, stepVec_true, zero_add,
    pathWeight_append, pathWeight_replicate_true, pathEnd_def, List.map_replicate,
    List.sum_replicate, pathWeight_nil, add_zero, add_sub_cancel_left, add_assoc]

private def straightEdgeEmb (i : ι) : ℕ ↪ ι × (ι → ℤ) where
  toFun k := (i, k • Pi.single i 1)
  inj' k₁ k₂ h := by
    have hi := congrFun (congrArg Prod.snd h) i
    simpa [Pi.single_eq_same] using hi

private def detourMidEdgeEmb {i j : ι} (hij : i ≠ j) : ℕ ↪ ι × (ι → ℤ) where
  toFun k := (i, Pi.single j 1 + k • Pi.single i 1)
  inj' k₁ k₂ h := by
    have hi := congrFun (congrArg Prod.snd h) i
    simpa [Pi.single_eq_same, Pi.single_eq_of_ne hij] using hi

private def straightEdges (i : ι) (n : ℕ) : Finset (ι × (ι → ℤ)) :=
  (Finset.range n).map (straightEdgeEmb i)

private def detourMidEdges {i j : ι} (hij : i ≠ j) (n : ℕ) : Finset (ι × (ι → ℤ)) :=
  (Finset.range n).map (detourMidEdgeEmb hij)

private theorem notMem_detourMidEdges_of_fst_eq {i j : ι} (hij : i ≠ j) (n : ℕ) (z : ι → ℤ) :
    (j, z) ∉ detourMidEdges hij n := by
  simp [detourMidEdges, detourMidEdgeEmb, hij]

private def detourEdges {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : 0 < n) : Finset (ι × (ι → ℤ)) :=
  Finset.cons (j, 0)
    (Finset.cons (j, n • Pi.single i 1) (detourMidEdges hij n)
      (notMem_detourMidEdges_of_fst_eq hij n _))
    (by
      rw [Finset.mem_cons, not_or]
      refine ⟨fun h ↦ ?_, notMem_detourMidEdges_of_fst_eq hij n 0⟩
      have hi := congrFun (congrArg Prod.snd h) i
      simp [Pi.single_eq_same] at hi
      omega)

private theorem card_straightEdges (i : ι) (n : ℕ) : (straightEdges i n).card = n := by
  rw [straightEdges, Finset.card_map, Finset.card_range]

private theorem card_detourEdges {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : 0 < n) :
    (detourEdges hij hn).card = n + 2 := by
  rw [detourEdges, Finset.card_cons, Finset.card_cons, detourMidEdges, Finset.card_map,
    Finset.card_range]

private theorem disjoint_straightEdges_detourEdges {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : 0 < n) :
    Disjoint (straightEdges i n) (detourEdges hij hn) := by
  rw [Finset.disjoint_left]
  intro e heS heR
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp heS
  simp only [detourEdges, detourMidEdges, Finset.mem_cons, Finset.mem_map] at heR
  rcases heR with h | h | ⟨m, -, hm⟩
  · exact hij (congrArg Prod.fst h)
  · exact hij (congrArg Prod.fst h)
  · have hj := congrFun (congrArg Prod.snd hm) j
    simp [straightEdgeEmb, detourMidEdgeEmb, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at hj

private noncomputable def detourEvent {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : 0 < n) (a b : ℝ≥0) :
    Set (ι × (ι → ℤ) → ℝ≥0) :=
  (((straightEdges i n).disjUnion (detourEdges hij hn)
      (disjoint_straightEdges_detourEdges hij hn) : Finset _) : Set _).pi
    (open scoped Classical in fun e ↦ if e ∈ straightEdges i n then Set.Ici b else Set.Iic a)

private theorem measurableSet_detourEvent {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : 0 < n)
    (a b : ℝ≥0) : MeasurableSet (detourEvent hij hn a b) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun e _ ↦ by
    split_ifs
    · exact measurableSet_Ici
    · exact measurableSet_Iic

private theorem infinitePi_detourEvent (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : 0 < n) (a b : ℝ≥0) :
    Measure.infinitePi (fun _ : ι × (ι → ℤ) ↦ ν) (detourEvent hij hn a b) =
      ν (Set.Ici b) ^ n * ν (Set.Iic a) ^ (n + 2) := by
  have hdisj := disjoint_straightEdges_detourEdges hij hn
  rw [detourEvent, TauCeti.infinitePi_pi', Finset.prod_disjUnion hdisj]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ ↦ ν (Set.Ici b)) fun e he ↦ by simp [he],
      Finset.prod_const, card_straightEdges]
  · rw [Finset.prod_congr rfl (g := fun _ ↦ ν (Set.Iic a)) fun e he ↦ by
      have hnot : e ∉ straightEdges i n := Finset.disjoint_right.mp hdisj he
      simp [hnot], Finset.prod_const, card_detourEdges hij hn]

private theorem straight_ge_of_mem_detourEvent {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : 0 < n)
    {a b : ℝ≥0} {τ : ι × (ι → ℤ) → ℝ≥0} (hτ : τ ∈ detourEvent hij hn a b) :
    n * b ≤ pathWeight τ 0 (List.replicate n (i, true)) := by
  rw [pathWeight_replicate_true]
  calc (n : ℝ≥0) * b = ∑ _k ∈ Finset.range n, b := by simp
    _ ≤ ∑ k ∈ Finset.range n, τ (i, 0 + k • Pi.single i 1) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [zero_add]
        have he : (i, k • Pi.single i 1) ∈ straightEdges i n :=
          Finset.mem_map.mpr ⟨k, hk, rfl⟩
        have h := hτ _ (Finset.mem_coe.mpr (Finset.mem_disjUnion.mpr (Or.inl he)))
        simp only [he, ↓reduceIte, Set.mem_Ici] at h
        exact h

private theorem detour_le_of_mem_detourEvent {i j : ι} (hij : i ≠ j) {n : ℕ} (hn : 0 < n)
    {a b : ℝ≥0} {τ : ι × (ι → ℤ) → ℝ≥0} (hτ : τ ∈ detourEvent hij hn a b) :
    pathWeight τ 0 (detourPath i j n) ≤ (n + 2) * a := by
  have hdisj := disjoint_straightEdges_detourEdges hij hn
  have hdetour_mem (e : ι × (ι → ℤ)) (he : e ∈ detourEdges hij hn) : τ e ≤ a := by
    have h := hτ e (Finset.mem_coe.mpr (Finset.mem_disjUnion.mpr (Or.inr he)))
    have hnot : e ∉ straightEdges i n := Finset.disjoint_right.mp hdisj he
    simp only [hnot, ↓reduceIte, Set.mem_Iic] at h
    exact h
  rw [pathWeight_detourPath]
  have h0 : τ (j, 0) ≤ a := hdetour_mem _ (Finset.mem_cons_self _ _)
  have hlast : τ (j, n • Pi.single i 1) ≤ a :=
    hdetour_mem _ (Finset.mem_cons.mpr (Or.inr (Finset.mem_cons_self _ _)))
  have hmid : ∑ k ∈ Finset.range n, τ (i, Pi.single j 1 + k • Pi.single i 1) ≤ n * a := by
    calc _ ≤ ∑ _k ∈ Finset.range n, a := Finset.sum_le_sum fun k hk ↦
            hdetour_mem _ (Finset.mem_cons.mpr (Or.inr (Finset.mem_cons.mpr
              (Or.inr (Finset.mem_map.mpr ⟨k, hk, rfl⟩)))))
      _ = n * a := by simp
  calc τ (j, 0) + (∑ k ∈ Finset.range n, τ (i, Pi.single j 1 + k • Pi.single i 1)) +
          τ (j, n • Pi.single i 1)
        ≤ a + n * a + a := add_le_add (add_le_add h0 hmid) hlast
    _ = (n + 2) * a := by ring

private theorem passageTime_add_le_straight_of_mem_detourEvent {i j : ι} (hij : i ≠ j)
    {n : ℕ} (hn : 0 < n) {a b : ℝ≥0} {τ : ι × (ι → ℤ) → ℝ≥0}
    (hτ : τ ∈ detourEvent hij hn a b) :
    passageTime τ 0 (n • Pi.single i 1) + (n * b - (n + 2) * a) ≤
      pathWeight τ 0 (List.replicate n (i, true)) := by
  rcases le_or_gt ((n + 2) * a) (n * b) with hle | hgt
  · calc passageTime τ 0 (n • Pi.single i 1) + (n * b - (n + 2) * a)
          ≤ pathWeight τ 0 (detourPath i j n) + (n * b - (n + 2) * a) :=
            add_le_add_left (passageTime_le_pathWeight (pathEnd_detourPath i j n)) _
      _ ≤ (n + 2) * a + (n * b - (n + 2) * a) :=
            add_le_add_left (detour_le_of_mem_detourEvent hij hn hτ) _
      _ = n * b := add_tsub_cancel_of_le hle
      _ ≤ pathWeight τ 0 (List.replicate n (i, true)) :=
            straight_ge_of_mem_detourEvent hij hn hτ
  · rw [tsub_eq_zero_of_le hgt.le, add_zero]
    exact passageTime_le_pathWeight (by simp [pathEnd_def])

end Detour

/-! ### Quantitative and strict Hammersley–Welsh bounds -/

section GeneralLattice

variable {ι : Type*} [DecidableEq ι]

/-- **Quantitative Hammersley–Welsh bound for expected passage times.** On any lattice with two
distinct directions `i ≠ j`, the expected passage time to `n eᵢ` plus
`(n b - (n + 2) a) ν([b, ∞))ⁿ ν([0, a])ⁿ⁺²` (with truncated subtraction in `ℝ≥0`) is at most
`n E τ` for all `a, b : ℝ≥0` and `n : ℕ`. This represents a genuine shortfall below `n E τ` only
when `meanPassageTime ν (n • Pi.single i 1)` is finite. -/
theorem meanPassageTime_nsmul_single_add_le (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {i j : ι} (hij : i ≠ j) (n : ℕ) (a b : ℝ≥0) :
    meanPassageTime ν (n • Pi.single i 1) +
      ((n * b - (n + 2) * a : ℝ≥0) : ℝ≥0∞) *
        (ν (Set.Ici b) ^ n * ν (Set.Iic a) ^ (n + 2)) ≤
      n * ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  set P := Measure.infinitePi fun _ : ι × (ι → ℤ) ↦ ν
  set A := detourEvent hij hn a b
  set δ : ℝ≥0 := n * b - (n + 2) * a
  have hA : MeasurableSet A := measurableSet_detourEvent hij hn a b
  have hpt (τ : ι × (ι → ℤ) → ℝ≥0) :
      (passageTime τ 0 (n • Pi.single i 1) : ℝ≥0∞) + A.indicator (fun _ ↦ (δ : ℝ≥0∞)) τ ≤
        (pathWeight τ 0 (List.replicate n (i, true)) : ℝ≥0∞) := by
    by_cases hτ : τ ∈ A
    · rw [Set.indicator_of_mem hτ, ← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.mpr (passageTime_add_le_straight_of_mem_detourEvent hij hn hτ)
    · rw [Set.indicator_of_notMem hτ, add_zero]
      exact ENNReal.coe_le_coe.mpr (passageTime_le_pathWeight (by simp [pathEnd_def]))
  calc meanPassageTime ν (n • Pi.single i 1) +
          (δ : ℝ≥0∞) * (ν (Set.Ici b) ^ n * ν (Set.Iic a) ^ (n + 2))
        = (∫⁻ τ, (passageTime τ 0 (n • Pi.single i 1) : ℝ≥0∞) ∂P) +
            ∫⁻ τ, A.indicator (fun _ ↦ (δ : ℝ≥0∞)) τ ∂P := by
          rw [meanPassageTime_def, lintegral_indicator hA, setLIntegral_const,
            infinitePi_detourEvent ν hij hn a b]
    _ = ∫⁻ τ, ((passageTime τ 0 (n • Pi.single i 1) : ℝ≥0∞) +
          A.indicator (fun _ ↦ (δ : ℝ≥0∞)) τ) ∂P :=
        (lintegral_add_right _ (measurable_const.indicator hA)).symm
    _ ≤ ∫⁻ τ, (pathWeight τ 0 (List.replicate n (i, true)) : ℝ≥0∞) ∂P := lintegral_mono hpt
    _ = n * ∫⁻ t, (t : ℝ≥0∞) ∂ν := lintegral_pathWeight_replicate_true ν 0 i n

/-- **Quantitative Hammersley–Welsh bound for the axial time constant.** On any lattice with two
distinct directions `i ≠ j`, `timeConstantAt ν eᵢ` plus
`(n b - (n + 2) a) ν([b, ∞))ⁿ ν([0, a])ⁿ⁺² / n` (with truncated subtraction in `ℝ≥0`) is at most
`E τ` for all `n : ℕ` and `a, b : ℝ≥0`. This represents a genuine shortfall below `E τ` only when
`timeConstantAt ν (Pi.single i 1)` is finite. -/
theorem timeConstantAt_single_add_le (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {i j : ι} (hij : i ≠ j) (n : ℕ) (a b : ℝ≥0) :
    timeConstantAt ν (Pi.single i 1) +
      ((n * b - (n + 2) * a : ℝ≥0) : ℝ≥0∞) *
        (ν (Set.Ici b) ^ n * ν (Set.Iic a) ^ (n + 2)) / n ≤
      ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using timeConstantAt_single_le_lintegral ν i
  calc timeConstantAt ν (Pi.single i 1) +
          ((n * b - (n + 2) * a : ℝ≥0) : ℝ≥0∞) *
            (ν (Set.Ici b) ^ n * ν (Set.Iic a) ^ (n + 2)) / n
        ≤ meanPassageTime ν (n • Pi.single i 1) / n +
            ((n * b - (n + 2) * a : ℝ≥0) : ℝ≥0∞) *
              (ν (Set.Ici b) ^ n * ν (Set.Iic a) ^ (n + 2)) / n :=
          add_le_add_left (timeConstantAt_le_div ν _ hn) _
    _ = (meanPassageTime ν (n • Pi.single i 1) +
          ((n * b - (n + 2) * a : ℝ≥0) : ℝ≥0∞) *
            (ν (Set.Ici b) ^ n * ν (Set.Iic a) ^ (n + 2))) / n := ENNReal.add_div.symm
    _ ≤ (n * ∫⁻ t, (t : ℝ≥0∞) ∂ν) / n :=
        ENNReal.div_le_div_right (meanPassageTime_nsmul_single_add_le ν hij n a b) _
    _ = ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
        rw [mul_comm, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr hn.ne')
          (ENNReal.natCast_ne_top n)]

/-- **Hammersley–Welsh characterization on a general lattice.** On a lattice with at least two
directions, for i.i.d. edge weights whose law `ν` is not a point mass, the axial time constant is
strictly smaller than the mean weight if and only if the axial time constant is finite. -/
theorem timeConstantAt_single_lt_lintegral_iff [Nontrivial ι] (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] (hν : ∀ c : ℝ≥0, ν ≠ Measure.dirac c) (i : ι) :
    timeConstantAt ν (Pi.single i 1) < ∫⁻ t, (t : ℝ≥0∞) ∂ν ↔
      timeConstantAt ν (Pi.single i 1) < ∞ := by
  refine ⟨fun h ↦ h.trans_le le_top, fun hfin ↦ ?_⟩
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨a, b, hab, ha, hb⟩ := Measure.exists_lt_measure_Iic_pos_measure_Ici_pos hν
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (2 * a / (b - a))
  have hδ : 0 < n * b - (n + 2) * a := by
    refine tsub_pos_of_lt ?_
    have hmul : 2 * a < n * (b - a) := (div_lt_iff₀ (tsub_pos_of_lt hab)).mp hn_gt
    calc ((n : ℝ≥0) + 2) * a = n * a + 2 * a := by ring
      _ < n * a + n * (b - a) := add_lt_add_right hmul _
      _ = n * (a + (b - a)) := by rw [mul_add]
      _ = n * b := by rw [add_tsub_cancel_of_le hab.le]
  have hgap : 0 < ((n * b - (n + 2) * a : ℝ≥0) : ℝ≥0∞) *
      (ν (Set.Ici b) ^ n * ν (Set.Iic a) ^ (n + 2)) / n :=
    ENNReal.div_pos
      (mul_ne_zero (ENNReal.coe_ne_zero.mpr hδ.ne')
        (mul_ne_zero (pow_ne_zero n hb.ne') (pow_ne_zero (n + 2) ha.ne')))
      (ENNReal.natCast_ne_top n)
  exact (ENNReal.lt_add_right hfin.ne hgap.ne').trans_le
    (timeConstantAt_single_add_le ν hij.symm n a b)

/-- **Hammersley–Welsh under finite mean passage time.** On a lattice with at least two directions,
if `E T(0, eᵢ) < ∞` and the edge-weight law `ν` is not a point mass, then the axial time constant
`timeConstantAt ν eᵢ` is strictly smaller than the mean weight `E τ`. -/
theorem timeConstantAt_single_lt_lintegral_of_meanPassageTime_lt_top [Nontrivial ι]
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] (i : ι)
    (hmean : meanPassageTime ν (Pi.single i 1) < ∞) (hν : ∀ c : ℝ≥0, ν ≠ Measure.dirac c) :
    timeConstantAt ν (Pi.single i 1) < ∫⁻ t, (t : ℝ≥0∞) ∂ν :=
  (timeConstantAt_single_lt_lintegral_iff ν hν i).mpr
    ((timeConstantAt_le_meanPassageTime ν _).trans_lt hmean)

/-- **Hammersley–Welsh under finite mean edge weight.** On a lattice with at least two directions,
if the edge weights have finite mean `E τ < ∞` and their law `ν` is not a point mass, then the
axial time constant `timeConstantAt ν eᵢ` is strictly smaller than `E τ`. -/
theorem timeConstantAt_single_lt_lintegral [Nontrivial ι] (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] (i : ι) (hmean : ∫⁻ t, (t : ℝ≥0∞) ∂ν < ∞)
    (hν : ∀ c : ℝ≥0, ν ≠ Measure.dirac c) :
    timeConstantAt ν (Pi.single i 1) < ∫⁻ t, (t : ℝ≥0∞) ∂ν :=
  (timeConstantAt_single_lt_lintegral_iff ν hν i).mpr
    ((timeConstantAt_single_le_lintegral ν i).trans_lt hmean)

end GeneralLattice

section FiniteDim

/-- **Hammersley–Welsh characterization on `ℤ^d`.** In dimension `d ≥ 2`, if the edge-weight law
`ν` is not a point mass, then `timeConstant ν < E τ` if and only if `timeConstant ν < ∞`. -/
theorem timeConstant_lt_lintegral_iff {d : ℕ} [NeZero d] (hd : 2 ≤ d) (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] (hν : ∀ c : ℝ≥0, ν ≠ Measure.dirac c) :
    timeConstant (d := d) ν < ∫⁻ t, (t : ℝ≥0∞) ∂ν ↔ timeConstant (d := d) ν < ∞ := by
  have : Nontrivial (Fin d) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [timeConstant_def]
  exact timeConstantAt_single_lt_lintegral_iff ν hν (0 : Fin d)

/-- **Hammersley–Welsh on `ℤ^d` under finite mean passage time.** In dimension `d ≥ 2`, if
`E T(0, e₀) < ∞` and the edge-weight law `ν` is not a point mass, then the axial time constant
`timeConstant ν` is strictly smaller than the mean weight `E τ`. -/
theorem timeConstant_lt_lintegral_of_meanPassageTime_lt_top {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hmean : meanPassageTime ν (Pi.single (0 : Fin d) 1) < ∞)
    (hν : ∀ c : ℝ≥0, ν ≠ Measure.dirac c) :
    timeConstant (d := d) ν < ∫⁻ t, (t : ℝ≥0∞) ∂ν := by
  refine (timeConstant_lt_lintegral_iff hd ν hν).mpr ?_
  rw [timeConstant_def]
  exact (timeConstantAt_le_meanPassageTime ν _).trans_lt hmean

/-- **The Hammersley–Welsh inequality.** In dimension `d ≥ 2`, if the edge weights have finite mean
and their law is not a point mass, the axial time constant is strictly smaller than the mean
weight. -/
theorem timeConstant_lt_lintegral {d : ℕ} [NeZero d] (hd : 2 ≤ d) (ν : Measure ℝ≥0)
    [IsProbabilityMeasure ν] (hmean : ∫⁻ t, (t : ℝ≥0∞) ∂ν < ∞)
    (hν : ∀ c : ℝ≥0, ν ≠ Measure.dirac c) :
    timeConstant (d := d) ν < ∫⁻ t, (t : ℝ≥0∞) ∂ν :=
  (timeConstant_lt_lintegral_iff hd ν hν).mpr ((timeConstant_le_lintegral ν).trans_lt hmean)

end FiniteDim

end TauCeti.FirstPassage

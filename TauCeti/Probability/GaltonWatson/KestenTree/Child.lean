/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.KestenTree.Basic
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.MeasurableSpace.Projection
import TauCeti.Probability.GaltonWatson.BranchingProperty
import TauCeti.Probability.GaltonWatson.GenerationSize

/-!
# The subtree at a child of the root of Kesten's tree

Let `ν` be an offspring law of mean `m ∈ (0, ∞)`. The root of Kesten's tree has `k` children with
probability `k ν {k} / m`. One of them, chosen uniformly, is on the spine. Its subtree is again a
Kesten tree, and the subtrees at the other children are BGW trees. So, for a fixed `j ≥ 1`, the
subtree at the child `[j]` is Kesten's tree with probability `∑_{k ≥ j} ν {k} / m`, a BGW tree with
probability `∑_{k ≥ j} (k - 1) ν {k} / m`, and there is no such child otherwise.

This is proved here from size biasing: up to height `h + 1` the law of Kesten's tree has density
`Z_{h + 1} m ^ (-(h + 1))` with respect to that of the BGW tree, and the number `Z_{h + 1}` of
vertices at depth `h + 1` is the sum over the children of the root of the numbers of vertices of
their subtrees at depth `h`. The subtrees of the BGW tree are independent, so the child `[j]`
contributes the first term and its `k - 1` siblings the second.

Going from the root to the first child again and again gives the probability that the leftmost
branch of Kesten's tree has length at least `n`. In the critical case it is
`(1 - ν {0}) ^ n + n ν {0} (1 - ν {0}) ^ (n - 1)`: the branch follows the spine for a while, and
after leaving it goes on for a geometric number of steps.

## Main statements

* `MeasureTheory.Measure.kestenLaw_setOf_child_mem`: the law of the subtree at the child `[j]`.
* `MeasureTheory.Measure.kestenLaw_setOf_isVertex_replicate_one`: the length of the leftmost branch.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), §5, construction (T1), for the decomposition at the
  root.
-/

public section

open MeasureTheory TauCeti TauCeti.LocallyFiniteTree
open scoped ENNReal

namespace MeasureTheory.Measure

/-- The contribution of the trees whose root has `k` children to
`MeasureTheory.Measure.setLIntegral_generationSize_succ_bgwLaw`. Among the `k` independent subtrees,
the one at `[j]` has truncation `t`, and the other `k - 1` are free. -/
private theorem setLIntegral_rootDegree_generationSize_succ_bgwLaw (ν : Measure ℕ) {j k : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ k) (h : ℕ) (t : PlaneTree Unit) :
    ∫⁻ T in rootDegree ⁻¹' {k} ∩ (child · j) ⁻¹' {T | T.truncate h = t},
        (T.generationSize (h + 1) : ℝ≥0∞) ∂bgwLaw ν =
      ν {k} * (∫⁻ T in {T | T.truncate h = t}, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν +
        (k - 1 : ℕ) * ((∫⁻ T, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν) *
          bgwLaw ν {T | T.truncate h = t})) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [bgwLaw_of_not_isProbabilityMeasure hν]
  have hA : MeasurableSet {T : LocallyFiniteTree | T.truncate h = t} :=
    measurableSet_setOf_truncate_eq h t
  set A := {T : LocallyFiniteTree | T.truncate h = t}
  -- `C` lists the subtrees at the children, and `s` prescribes that the one at `[j]` lies in `A`.
  let i : Fin k := ⟨j - 1, by omega⟩
  let C (T : LocallyFiniteTree) (l : Fin k) : LocallyFiniteTree := T.child ((l : ℕ) + 1)
  have hC : Measurable C := by fun_prop
  let s : Fin k → Set LocallyFiniteTree := Function.update (fun _ ↦ Set.univ) i A
  have hs (l : Fin k) : MeasurableSet (s l) := by
    obtain rfl | hl := eq_or_ne l i <;> simp [s, *]
  have hpre : (child · j) ⁻¹' A = C ⁻¹' Set.univ.pi s := by
    ext T
    simp [s, C, i, Set.univ_pi_update_univ, Nat.sub_add_cancel hj]
  have hpi (l : Fin k) : ∫⁻ x in Set.univ.pi s, ((x l).generationSize h : ℝ≥0∞)
        ∂Measure.pi (fun _ ↦ bgwLaw ν) =
      if l = i then ∫⁻ T in A, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν
      else (∫⁻ T, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν) * bgwLaw ν A := by
    rw [setLIntegral_univ_pi_comp_eval (fun _ ↦ bgwLaw ν) s l fun T ↦ (T.generationSize h : ℝ≥0∞)]
    split_ifs with hl
    · subst hl
      rw [Finset.prod_eq_one fun l hl ↦ by simp [s, Finset.ne_of_mem_erase hl]]
      simp [s]
    · rw [Finset.prod_eq_single_of_mem i (by simp [Ne.symm hl]) fun l _ hl ↦ by simp [s, hl]]
      simp [s, hl, mul_comm]
  calc _ = ∫⁻ T in C ⁻¹' Set.univ.pi s, ∑ l, ((C T l).generationSize h : ℝ≥0∞)
          ∂(bgwLaw ν).restrict (rootDegree ⁻¹' {k}) := by
        rw [Set.inter_comm, hpre, ← restrict_restrict (hC (.univ_pi hs))]
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [ae_restrict_mem (measurable_rootDegree (measurableSet_singleton k))] with
          T hT
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hT
        rw [generationSize_succ, Nat.cast_sum, hT, Fin.sum_univ_eq_sum_range
          (fun l ↦ ((T.child (l + 1)).generationSize h : ℝ≥0∞)) k, Finset.range_eq_Ico,
          Finset.sum_Ico_add' (fun l ↦ ((T.child l).generationSize h : ℝ≥0∞)) 0 k 1, zero_add,
          Finset.Ico_add_one_right_eq_Icc]
    _ = ν {k} * ∑ l, ∫⁻ x in Set.univ.pi s, ((x l).generationSize h : ℝ≥0∞)
          ∂Measure.pi (fun _ ↦ bgwLaw ν) := by
        rw [← setLIntegral_map (f := fun x : Fin k → LocallyFiniteTree ↦
            ∑ l, ((x l).generationSize h : ℝ≥0∞))
          (.univ_pi hs) (by fun_prop) hC, map_restrict_rootDegree_bgwLaw,
          setLIntegral_smul_measure, smul_eq_mul, lintegral_finsetSum _ fun l _ ↦ by fun_prop]
    _ = _ := by
        rw [Finset.sum_congr rfl fun l _ ↦ hpi l, Finset.sum_ite]
        simp [Finset.filter_ne', Finset.card_erase_of_mem, Finset.filter_eq']

/-- The mean number of vertices of the BGW tree at depth `h + 1`, on the event that the child `[j]`
of the root exists and its subtree has truncation `t` at height `h`. The first term counts the
vertices in this subtree, and the second those in the subtrees at its siblings. -/
private theorem setLIntegral_generationSize_succ_bgwLaw (ν : Measure ℕ) {j : ℕ} (hj : 1 ≤ j)
    (h : ℕ) (t : PlaneTree Unit) :
    ∫⁻ T in {T | j ≤ T.rootDegree ∧ T.child j ∈ {T | T.truncate h = t}},
        (T.generationSize (h + 1) : ℝ≥0∞) ∂bgwLaw ν =
      ν (Set.Ici j) * ∫⁻ T in {T | T.truncate h = t}, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν +
        (∫⁻ k in Set.Ici j, (k - 1 : ℕ) ∂ν) * ((∫⁻ T, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν) *
          bgwLaw ν {T | T.truncate h = t}) := by
  have hA : MeasurableSet {T : LocallyFiniteTree | T.truncate h = t} :=
    measurableSet_setOf_truncate_eq h t
  set A := {T : LocallyFiniteTree | T.truncate h = t}
  have hset : {T : LocallyFiniteTree | j ≤ T.rootDegree ∧ T.child j ∈ A} =
      ⋃ k ∈ Set.Ici j, rootDegree ⁻¹' {k} ∩ (child · j) ⁻¹' A := by
    ext T
    simp
  have hchild : MeasurableSet ((child · j) ⁻¹' A) :=
    (by fun_prop : Measurable fun T : LocallyFiniteTree ↦ T.child j) hA
  rw [hset, lintegral_biUnion (Set.to_countable _)
    fun k _ ↦ (measurable_rootDegree (measurableSet_singleton k)).inter hchild]
  · rw [tsum_congr fun k : Set.Ici j ↦
        (setLIntegral_rootDegree_generationSize_succ_bgwLaw ν hj k.property h t).trans
          (mul_comm _ _),
      ← lintegral_countable (fun k ↦ ∫⁻ T in A, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν +
        (k - 1 : ℕ) * ((∫⁻ T, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν) * bgwLaw ν A))
        (Set.to_countable _),
      lintegral_add_left measurable_const, setLIntegral_const, mul_comm (lintegral _ _) (ν _),
      lintegral_mul_const _ (measurable_of_countable _)]
  · exact (Set.pairwiseDisjoint_fiber _ _).mono fun _ ↦ Set.inter_subset_left

/-- `MeasureTheory.Measure.kestenLaw_setOf_child_mem` as an identity of measures. The two sides
agree on the truncation cylinders, by size biasing. -/
private theorem map_restrict_child_kestenLaw (ν : Measure ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ((kestenLaw ν).restrict (rootDegree ⁻¹' Set.Ici j)).map (child · j) =
      (offspringMean ν)⁻¹ • (ν (Set.Ici j) • kestenLaw ν +
        (∫⁻ k in Set.Ici j, (k - 1 : ℕ) ∂ν) • bgwLaw ν) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [kestenLaw_of_not_isProbabilityMeasure hν, bgwLaw_of_not_isProbabilityMeasure hν]
  by_cases hm : offspringMean ν = 0
  · have hj0 : ν (Set.Ici j) = 0 := measure_mono_null
      (fun k hk ↦ (Nat.lt_of_lt_of_le hj hk).ne') (offspringMean_eq_zero_iff.1 hm)
    simp [kestenLaw_eq_zero_iff.2 (.inl hm), setLIntegral_measure_zero _ _ hj0]
  by_cases hm' : offspringMean ν = ∞
  · simp [kestenLaw_eq_zero_iff.2 (.inr hm'), hm']
  refine ext_of_truncate fun h t ↦ ?_
  have ht : MeasurableSet {T : LocallyFiniteTree | T.truncate h = t} :=
    measurableSet_setOf_truncate_eq h t
  set B := {T : LocallyFiniteTree | T.truncate h = t}
  -- The event is read off the truncation at height `h + 1`.
  have hset : {T : LocallyFiniteTree | j ≤ T.rootDegree ∧ T.child j ∈ B} =
      truncate (h + 1) ⁻¹' {s | j ≤ s.toLocallyFinite.rootDegree ∧
        s.toLocallyFinite.child j ∈ B} := by
    ext T
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, truncate_succ,
      PlaneTree.rootDegree_toLocallyFinite, PlaneTree.children_node, List.length_ofFn]
    refine and_congr_right fun hi ↦ ?_
    rw [PlaneTree.child_toLocallyFinite_node _ (by simpa using hi)]
    simp [B]
  have hsucc := setLIntegral_generationSize_succ_bgwLaw ν hj h t
  rw [(isGaltonWatson_generationSize ν).lintegral_eq_pow h] at hsucc
  have hK : kestenLaw ν B = (∫⁻ T in B, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν) *
      (offspringMean ν ^ h)⁻¹ := by
    rw [← lintegral_mul_const _ (by fun_prop)]
    simpa only [div_eq_mul_inv, Set.preimage, Set.mem_singleton_iff] using
      kestenLaw_preimage_truncate hm hm' h {t}
  have hL : kestenLaw ν {T : LocallyFiniteTree | j ≤ T.rootDegree ∧ T.child j ∈ B} =
      (∫⁻ T in {T | j ≤ T.rootDegree ∧ T.child j ∈ B},
        (T.generationSize (h + 1) : ℝ≥0∞) ∂bgwLaw ν) * (offspringMean ν ^ (h + 1))⁻¹ := by
    rw [hset, ← lintegral_mul_const _ (by fun_prop), kestenLaw_preimage_truncate hm hm']
    simp only [div_eq_mul_inv]
  rw [map_restrict_apply_of_standardBorelSpace _ (by fun_prop)
    (measurable_rootDegree measurableSet_Ici)]
  simp only [Set.inter_def, Set.mem_preimage, Set.mem_Ici, _root_.smul_apply, _root_.add_apply,
    smul_eq_mul]
  rw [hL, hsucc, hK, pow_succ, ENNReal.mul_inv (.inr hm') (.inr hm)]
  set Z := ∫⁻ T in B, (T.generationSize h : ℝ≥0∞) ∂bgwLaw ν
  set c := ∫⁻ k in Set.Ici j, ((k - 1 : ℕ) : ℝ≥0∞) ∂ν
  set M := offspringMean ν ^ h
  calc (ν (Set.Ici j) * Z + c * (M * bgwLaw ν B)) * (M⁻¹ * (offspringMean ν)⁻¹)
      = (offspringMean ν)⁻¹ * (ν (Set.Ici j) * (Z * M⁻¹) + c * bgwLaw ν B * (M * M⁻¹)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel (pow_ne_zero _ hm) (ENNReal.pow_ne_top hm'), mul_one]

/-- **The subtree at one child of the root of Kesten's tree.** For `j ≥ 1`, the child `[j]` exists
and its subtree lies in `A` with probability `(ν [j, ∞) P(T* ∈ A) + c P(T ∈ A)) / m`, where `T*` is
Kesten's tree, `T` is the BGW tree, `m` is the offspring mean, and `c = ∑_{k ≥ j} (k - 1) ν {k}`.
The first term is the case where `[j]` is on the spine. The set `A` need not be measurable, because
the space of trees is standard Borel. For `j = 0` the statement can fail: `T.child 0` is always the
one-vertex tree. If `ν` is not a probability measure, or if `m` is `0` or `∞`, both sides are
zero. -/
theorem kestenLaw_setOf_child_mem (ν : Measure ℕ) {j : ℕ} (hj : 1 ≤ j)
    (A : Set LocallyFiniteTree) :
    kestenLaw ν {T : LocallyFiniteTree | j ≤ T.rootDegree ∧ T.child j ∈ A} =
      (ν (Set.Ici j) * kestenLaw ν A + (∫⁻ k in Set.Ici j, (k - 1 : ℕ) ∂ν) * bgwLaw ν A) /
        offspringMean ν := by
  have h := congrArg (· A) (map_restrict_child_kestenLaw ν hj)
  rw [map_restrict_apply_of_standardBorelSpace _ (by fun_prop)
    (measurable_rootDegree measurableSet_Ici)] at h
  simpa only [Set.inter_def, Set.mem_preimage, Set.mem_Ici, _root_.smul_apply, _root_.add_apply,
    smul_eq_mul, ← ENNReal.div_eq_inv_mul] using h

/-- **The leftmost branch of Kesten's tree.** The address `[1, …, 1]` with `n` letters is a vertex
of Kesten's tree with probability `(q ^ n + (m - q) q ^ (n - 1) (1 + m + ⋯ + m ^ (n - 1))) / m ^ n`,
where `m` is the offspring mean and `q = ν {1, 2, …}` is the probability of having a child. In the
critical case this is `q ^ n + n (1 - q) q ^ (n - 1)`. The mean must lie in `(0, ∞)`: otherwise
`kestenLaw ν` is zero, and the right-hand side is `1` for `n = 0`. -/
theorem kestenLaw_setOf_isVertex_replicate_one (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : offspringMean ν ≠ 0) (hm' : offspringMean ν ≠ ∞) (n : ℕ) :
    kestenLaw ν {T : LocallyFiniteTree | T.IsVertex (List.replicate n 1)} =
      (ν {0}ᶜ ^ n + (offspringMean ν - ν {0}ᶜ) * ν {0}ᶜ ^ (n - 1) *
        ∑ i ∈ Finset.range n, offspringMean ν ^ i) / offspringMean ν ^ n := by
  have hpos : (Set.Ici 1 : Set ℕ) = {0}ᶜ := by
    ext k
    simp [Nat.one_le_iff_ne_zero]
  have hexc : ∫⁻ k in {0}ᶜ, (k - 1 : ℕ) ∂ν = offspringMean ν - ν {0}ᶜ := by
    refine ENNReal.eq_sub_of_add_eq (measure_ne_top _ _) ?_
    rw [← setLIntegral_one, ← lintegral_add_right _ measurable_const, offspringMean_def,
      ← lintegral_add_compl (fun k : ℕ ↦ (k : ℝ≥0∞)) (measurableSet_singleton 0),
      lintegral_singleton, Nat.cast_zero, zero_mul, zero_add]
    refine setLIntegral_congr_fun (by measurability) fun k hk ↦ ?_
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk)
  have := isProbabilityMeasure_kestenLaw_iff.2 ⟨hm, hm'⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h := kestenLaw_setOf_child_mem ν le_rfl {T | T.IsVertex (List.replicate n 1)}
    simp only [Set.mem_ofPred_eq] at h
    simp only [List.replicate_succ, isVertex_cons, le_refl, true_and]
    rw [h, ih, bgwLaw_setOf_isVertex ν (by simp), List.map_replicate, List.prod_replicate, hpos,
      hexc]
    set M := offspringMean ν
    set q := ν {0}ᶜ
    set S := ∑ i ∈ Finset.range n, M ^ i with hS
    have hq : q * q ^ (n - 1) * S = q ^ n * S := by
      cases n with
      | zero => simp [hS]
      | succ n => rw [Nat.add_sub_cancel, pow_succ']
    simp only [div_eq_mul_inv, Finset.sum_range_succ, ← hS, Nat.add_sub_cancel]
    rw [pow_succ M, ENNReal.mul_inv (.inr hm') (.inr hm)]
    calc (q * ((q ^ n + (M - q) * q ^ (n - 1) * S) * (M ^ n)⁻¹) + (M - q) * q ^ n) * M⁻¹
        = (q ^ (n + 1) * (M ^ n)⁻¹ + (M - q) * (q * q ^ (n - 1) * S) * (M ^ n)⁻¹ +
            (M - q) * q ^ n * 1) * M⁻¹ := by ring
      _ = (q ^ (n + 1) + (M - q) * q ^ n * (S + M ^ n)) * ((M ^ n)⁻¹ * M⁻¹) := by
        rw [hq, ← ENNReal.mul_inv_cancel (pow_ne_zero n hm) (ENNReal.pow_ne_top hm')]
        ring

end MeasureTheory.Measure

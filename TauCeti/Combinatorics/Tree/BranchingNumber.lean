/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.MaxFlowMinCut

/-!
# Branching number of locally finite trees

The *branching number* `T.branchingNumber` of a locally finite plane tree `T` is the supremum of
all `t ∈ [0, ∞]` for which the cutset sums `∑_{x ∈ C} t⁻¹ ^ |x|` have a positive infimum over all
cutsets `C` of `T`. By max-flow min-cut to infinity
(`TauCeti.LocallyFiniteTree.isGreatest_strength`), it equals the supremum of the `t : ℝ≥0`
admitting a flow of positive strength bounded by `(t ^ |x|)⁻¹` at every non-root vertex.

## Main definitions

* `TauCeti.LocallyFiniteTree.branchingNumber`: the branching number `br T ∈ [0, ∞]`.

## Main statements

* `TauCeti.LocallyFiniteTree.one_le_branchingNumber`: every infinite locally finite tree has
  branching number at least `1`.
* `TauCeti.LocallyFiniteTree.branchingNumber_eq_zero_iff`: `T.branchingNumber = 0` if and only
  if `T` is finite.
* `TauCeti.LocallyFiniteTree.branchingNumber_eq_sSup_flow`: the flow characterization of the
  branching number (Lyons–Peres (3.4)).
* `TauCeti.LocallyFiniteTree.exists_isFlow_of_lt_branchingNumber`: every `0 < t < br T` admits a
  positive-strength flow bounded by `(t ^ |x|)⁻¹`.
* `TauCeti.LocallyFiniteTree.IsFlow.le_branchingNumber`: a positive-strength flow bounded by
  `(t ^ |x|)⁻¹` witnesses `t ≤ br T`.
* `TauCeti.LocallyFiniteTree.iInf_isCutset_tsum_pos_of_lt_branchingNumber`,
  `TauCeti.LocallyFiniteTree.iInf_isCutset_tsum_eq_zero_of_branchingNumber_lt`: the infimum of the
  cutset sums is positive for `t < br T` and `0` for `br T < t`.
* `TauCeti.LocallyFiniteTree.branchingNumber_eq_one_of_existsUnique_isRay`: a tree with exactly one
  ray has branching number `1`.
* `TauCeti.LocallyFiniteTree.branchingNumber_eq_iSup_child`: the branching number is the largest
  of the branching numbers of the subtrees at the children of the root.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §1.2, Example 1.3 and (3.4).
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree)

/-- The branching number `br T ∈ [0, ∞]` of a locally finite tree `T`: the supremum of the
`t ∈ [0, ∞]` for which the cutset sums `∑_{x ∈ C} t⁻¹ ^ |x|` have a positive infimum. -/
noncomputable def branchingNumber : ℝ≥0∞ :=
  sSup {t : ℝ≥0∞ |
    0 < ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C), ∑' x : C, t⁻¹ ^ (x : List ℕ).length}

variable {T}

/-- Definitional characterization of `branchingNumber`. -/
theorem branchingNumber_def :
    T.branchingNumber = sSup {t : ℝ≥0∞ |
      0 < ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C), ∑' x : C, t⁻¹ ^ (x : List ℕ).length} := (rfl)

/-- Every infinite locally finite tree has branching number at least `1`. -/
theorem one_le_branchingNumber (hT : ¬T.IsFinite) : 1 ≤ T.branchingNumber := by
  obtain ⟨r, hr⟩ := (exists_isRay_iff T).2 hT
  refine le_sSup ?_
  simp only [Set.mem_ofPred_eq, inv_one, one_pow, ENNReal.tsum_set_const, mul_one]
  refine lt_of_lt_of_le zero_lt_one (le_iInf₂ fun C hC ↦ ?_)
  obtain ⟨n, hn⟩ := hC.exists_apply_mem hr
  exact_mod_cast Set.one_le_encard_iff_nonempty.2 ⟨_, hn⟩

/-- The branching number of a locally finite tree is `0` if and only if the tree is finite. -/
@[simp]
theorem branchingNumber_eq_zero_iff : T.branchingNumber = 0 ↔ T.IsFinite := by
  constructor
  · intro h0
    by_contra hinf
    exact absurd (h0 ▸ one_le_branchingNumber hinf) (by simp)
  · intro hfin
    have hcut : T.IsCutset ∅ := (isCutset_empty_iff T).2 hfin
    rw [branchingNumber_def]
    refine le_antisymm (sSup_le fun t ht ↦ ?_) zero_le
    have hle : (⨅ (C : Set (List ℕ)) (_ : T.IsCutset C),
        ∑' x : C, t⁻¹ ^ (x : List ℕ).length) ≤ 0 :=
      (iInf₂_le ∅ hcut).trans_eq (by simp)
    exact absurd (lt_of_lt_of_le (Set.mem_ofPred_eq.mp ht) hle) (lt_irrefl _)

/-- **Flow characterization of the branching number** (Lyons–Peres (3.4)): `T.branchingNumber` is
the supremum of the `t : ℝ≥0` admitting a flow of positive strength bounded by `(t ^ |x|)⁻¹` at
every non-root vertex `x`. -/
theorem branchingNumber_eq_sSup_flow :
    T.branchingNumber = sSup ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t | ∃ θ, T.IsFlow θ ∧
      0 < T.strength θ ∧ ∀ x, T.IsVertex x → x ≠ [] → θ x ≤ (t ^ x.length)⁻¹}) := by
  rw [branchingNumber_def]
  refine le_antisymm (sSup_le fun t ht ↦ ?_) (sSup_le ?_)
  · -- Cutset infimum positivity yields a positive-strength flow via max-flow min-cut
    rcases eq_or_ne t 0 with rfl | ht0
    · exact zero_le
    · have htop : t ≠ ⊤ := by
        rintro rfl
        have hcut : T.IsCutset {x | T.IsVertex x ∧ x.length = 1} :=
          T.isCutset_setOf_isVertex_length one_ne_zero
        have hle : (⨅ (C : Set (List ℕ)) (_ : T.IsCutset C),
            ∑' x : C, (⊤ : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length) ≤ 0 := by
          refine (iInf₂_le _ hcut).trans_eq ?_
          simp only [ENNReal.inv_top, zero_pow_eq, tsum_eq_zero_iff]
          intro x
          simp [x.property.2]
        exact absurd (lt_of_lt_of_le (Set.mem_ofPred_eq.mp ht) hle) (lt_irrefl _)
      lift t to ℝ≥0 using htop
      have hgt := T.isGreatest_strength (fun x ↦ (t ^ x.length)⁻¹)
      have hEq : (⨅ (C : Set (List ℕ)) (_ : T.IsCutset C),
          ∑' x : C, (((t ^ (x : List ℕ).length)⁻¹ : ℝ≥0) : ℝ≥0∞)) =
          ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C),
            ∑' x : C, (t : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length := by
        refine iInf_congr fun C ↦ iInf_congr fun _ ↦ tsum_congr fun x ↦ ?_
        rw [ENNReal.coe_inv (pow_ne_zero _ (ENNReal.coe_ne_zero.1 ht0)), ENNReal.coe_pow,
          ENNReal.inv_pow]
      obtain ⟨θ, ⟨hθ, hle⟩, hstr⟩ := hgt.1
      dsimp only at hstr
      have hpos : 0 < T.strength θ := by
        rw [← ENNReal.coe_pos, hstr, hEq]
        exact Set.mem_ofPred_eq.mp ht
      exact le_sSup ⟨t, ⟨θ, hθ, hpos, hle⟩, rfl⟩
  · -- Weak duality turns a positive-strength flow into a positive cutset infimum
    rintro _ ⟨t, ⟨θ, hθ, hpos, hle⟩, rfl⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      have h0 : T.strength θ = 0 := by
        rw [strength_eq]
        refine Finset.sum_eq_zero fun j hj ↦ nonpos_iff_eq_zero.1 ?_
        have hjv : T.IsVertex [j] := isVertex_singleton.2 (Finset.mem_Icc.1 hj)
        simpa using hle [j] hjv (List.cons_ne_nil _ _)
      exact hpos.ne' h0
    refine le_sSup (Set.mem_ofPred_eq.mpr ?_)
    refine lt_of_lt_of_le (ENNReal.coe_pos.2 hpos) (le_iInf₂ fun C hC ↦ ?_)
    have hweak := hθ.strength_le_tsum hle hC
    refine hweak.trans_eq (tsum_congr fun x ↦ ?_)
    rw [ENNReal.coe_inv (pow_ne_zero _ ht0), ENNReal.coe_pow, ENNReal.inv_pow]

/-- If `0 < t < T.branchingNumber`, then `T` admits a flow of positive strength bounded by
`(t ^ |x|)⁻¹` at every non-root vertex `x`. -/
theorem exists_isFlow_of_lt_branchingNumber {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) < T.branchingNumber) :
    ∃ θ, T.IsFlow θ ∧ 0 < T.strength θ ∧
      ∀ x, T.IsVertex x → x ≠ [] → θ x ≤ (t ^ x.length)⁻¹ := by
  rw [branchingNumber_eq_sSup_flow] at ht
  obtain ⟨_, ⟨s, ⟨θ, hθ, hpos, hle⟩, rfl⟩, hts⟩ := lt_sSup_iff.1 ht
  have hts' : t ≤ s := (ENNReal.coe_lt_coe.1 hts).le
  exact ⟨θ, hθ, hpos, fun x hx hx0 ↦
    (hle x hx hx0).trans (inv_anti₀ (pow_pos ht0 _) (pow_le_pow_left₀ ht0.le hts' _))⟩

/-- If `T` admits a flow of positive strength bounded by `(t ^ |x|)⁻¹` at every non-root vertex
`x`, then `t ≤ T.branchingNumber`. -/
theorem IsFlow.le_branchingNumber {θ : List ℕ → ℝ≥0} {t : ℝ≥0}
    (hθ : T.IsFlow θ) (hpos : 0 < T.strength θ)
    (hle : ∀ x, T.IsVertex x → x ≠ [] → θ x ≤ (t ^ x.length)⁻¹) :
    (t : ℝ≥0∞) ≤ T.branchingNumber := by
  rw [branchingNumber_eq_sSup_flow]
  exact le_sSup ⟨t, ⟨θ, hθ, hpos, hle⟩, rfl⟩

/-- Below the branching number the cutset sums have a positive infimum. -/
theorem iInf_isCutset_tsum_pos_of_lt_branchingNumber {t : ℝ≥0∞} (ht : t < T.branchingNumber) :
    0 < ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C), ∑' x : C, t⁻¹ ^ (x : List ℕ).length := by
  rw [branchingNumber_def] at ht
  obtain ⟨s, hs, hts⟩ := lt_sSup_iff.1 ht
  refine (Set.mem_ofPred_eq.mp hs).trans_le (iInf₂_mono fun C _ ↦ tsum_le_tsum fun x ↦ ?_)
  gcongr

/-- Above the branching number the cutset sums have infimum `0`. -/
theorem iInf_isCutset_tsum_eq_zero_of_branchingNumber_lt {t : ℝ≥0∞} (ht : T.branchingNumber < t) :
    ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C), ∑' x : C, t⁻¹ ^ (x : List ℕ).length = 0 := by
  by_contra h
  rw [branchingNumber_def] at ht
  exact ht.not_ge (le_sSup (pos_iff_ne_zero.2 h))

/-! ### Trees with at most one ray -/

/-- A tree with at most one ray has branching number at most `1`. -/
theorem branchingNumber_le_one_of_subsingleton_isRay (h : {r | T.IsRay r}.Subsingleton) :
    T.branchingNumber ≤ 1 := by
  by_cases hfin : T.IsFinite
  · simp [branchingNumber_eq_zero_iff.2 hfin]
  obtain ⟨r, hr⟩ := (exists_isRay_iff T).2 hfin
  by_contra! hlt
  obtain ⟨t, ht1, ht⟩ := exists_between hlt
  have hzero := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.2 ht1)
  refine (iInf_isCutset_tsum_pos_of_lt_branchingNumber ht).not_ge
    (ge_of_tendsto (hzero.comp (Filter.tendsto_add_atTop_nat 1)) (.of_forall fun n ↦ ?_))
  -- Each non-root vertex of the ray is a cutset on its own.
  have hcut : T.IsCutset {r (n + 1)} := by
    refine isCutset_iff.2 ⟨?_, fun r' hr' ↦ ⟨n + 1, congrFun (h hr' hr) _⟩⟩
    rintro x rfl
    exact ⟨hr.isVertex _, List.ne_nil_of_length_eq_add_one (hr.length_apply _)⟩
  refine (iInf₂_le _ hcut).trans_eq ?_
  rw [tsum_singleton (r (n + 1)) fun x ↦ t⁻¹ ^ x.length, hr.length_apply, Function.comp_apply]

/-- A tree with exactly one ray has branching number `1`. -/
theorem branchingNumber_eq_one_of_existsUnique_isRay (h : ∃! r, T.IsRay r) :
    T.branchingNumber = 1 :=
  (branchingNumber_le_one_of_subsingleton_isRay (subsingleton_setOf_isRay_iff.2 (.inr h))).antisymm
    (one_le_branchingNumber ((exists_isRay_iff T).1 h.exists))

/-! ### The subtrees at the children of the root -/

variable (T) in
/-- The branching number of the subtree at `[j]` is at most that of the tree. -/
theorem branchingNumber_child_le (j : ℕ) : (T.child j).branchingNumber ≤ T.branchingNumber := by
  refine ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_
  rw [branchingNumber_def (T := T)]
  refine le_sSup (Set.mem_ofPred_eq.mpr ?_)
  have ht0 : (t : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top
  have hpos := iInf_isCutset_tsum_pos_of_lt_branchingNumber ht
  refine (lt_min (pos_iff_ne_zero.2 ht0) (ENNReal.mul_pos ht0 hpos.ne')).trans_le
    (le_iInf₂ fun C hC ↦ ?_)
  -- Either `[j]` itself lies in `C`, or `C` restricts to a cutset of the subtree at `[j]`.
  by_cases hj : [j] ∈ C
  · refine (min_le_left _ _).trans ?_
    simpa using le_tsum (fun x : C ↦ (t : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length) ⟨_, hj⟩
  · refine (min_le_right _ _).trans ?_
    calc
      _ ≤ (t : ℝ≥0∞)⁻¹ * ∑' u : {u | j :: u ∈ C}, (t : ℝ≥0∞)⁻¹ ^ (u : List ℕ).length := by
        gcongr
        exact iInf₂_le _ (hC.child hj)
      _ = ∑' u : {u | j :: u ∈ C}, (t : ℝ≥0∞)⁻¹ ^ (j :: (u : List ℕ)).length := by
        simp only [← ENNReal.tsum_mul_left, List.length_cons, pow_succ']
      _ ≤ _ := tsum_comp_le_tsum_of_injective (f := fun u : {u | j :: u ∈ C} ↦
          (⟨j :: u, u.property⟩ : C)) (fun u v h ↦ Subtype.ext (List.cons_injective
            (congrArg Subtype.val h))) fun x : C ↦ (t : ℝ≥0∞)⁻¹ ^ (x : List ℕ).length

variable (T) in
/-- **The branching number and the subtrees at the root** (Lyons–Peres, Example 1.3). The branching
number of a tree is the largest of the branching numbers of the subtrees at the children of the
root; it is `0` when the root has no child. -/
theorem branchingNumber_eq_iSup_child :
    T.branchingNumber = ⨆ j ∈ Finset.Icc 1 T.rootDegree, (T.child j).branchingNumber := by
  refine le_antisymm (ENNReal.le_of_forall_nnreal_lt fun t ht ↦ ?_)
    (iSup₂_le fun j _ ↦ T.branchingNumber_child_le j)
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  -- A flow of positive strength sends a positive amount into some child `[j]`.
  obtain ⟨θ, hθ, hpos, hle⟩ := exists_isFlow_of_lt_branchingNumber (pos_iff_ne_zero.2 ht0) ht
  rw [strength_eq] at hpos
  obtain ⟨j, hj, hjpos⟩ := Finset.sum_pos_iff.1 hpos
  have hjT : T.IsVertex [j] := isVertex_singleton.2 (Finset.mem_Icc.1 hj)
  -- Its restriction to the subtree at `[j]`, multiplied by `t`, satisfies the bound there.
  refine le_iSup₂_of_le j hj (((hθ.child j).const_mul t).le_branchingNumber ?_ fun u hu _ ↦ ?_)
  · rw [strength_const_mul, hθ.strength_child hjT]
    positivity
  · have hju : T.IsVertex (j :: u) :=
      isVertex_cons.2 ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2, hu⟩
    calc
      t * θ (j :: u) ≤ t * (t ^ (u.length + 1))⁻¹ := by
        gcongr
        exact hle _ hju (List.cons_ne_nil _ _)
      _ = (t ^ u.length)⁻¹ := by rw [pow_succ', mul_inv, mul_inv_cancel_left₀ ht0]

end TauCeti.LocallyFiniteTree

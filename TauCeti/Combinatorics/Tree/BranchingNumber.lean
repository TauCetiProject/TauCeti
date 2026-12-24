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

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §1.2 and (3.4).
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

end TauCeti.LocallyFiniteTree

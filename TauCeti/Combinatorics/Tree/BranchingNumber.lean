/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.MaxFlowMinCut

/-!
# Branching number and finite-energy flows on locally finite trees

The *branching number* `T.branchingNumber` of a locally finite plane tree `T` is the supremum of
all `t ∈ [0, ∞]` for which the cutset sums `∑_{x ∈ C} t⁻¹ ^ |x|` have a positive infimum over all
cutsets `C` of `T`. By max-flow min-cut to infinity
(`TauCeti.LocallyFiniteTree.isGreatest_strength`), it equals the supremum of the `t : ℝ≥0`
admitting a flow of positive strength bounded by `(t ^ |x|)⁻¹` at every non-root vertex.

We also prove Lyons–Peres Proposition 3.4: a flow `θ` dominated by `w |x| * c x` at every
non-root vertex has energy `∑ θ(x)² / c(x) ≤ (∑ wₙ) * T.strength θ`.

## Main definitions

* `TauCeti.LocallyFiniteTree.branchingNumber`: the branching number `br T ∈ [0, ∞]`.

## Main statements

* `TauCeti.LocallyFiniteTree.one_le_branchingNumber`: every infinite locally finite tree has
  branching number at least `1`.
* `TauCeti.LocallyFiniteTree.branchingNumber_eq_zero_iff`: `T.branchingNumber = 0` if and only
  if `T` is finite.
* `TauCeti.LocallyFiniteTree.branchingNumber_eq_sSup_flow`: the flow characterization of the
  branching number (Lyons–Peres (3.4)).
* `TauCeti.LocallyFiniteTree.IsFlow.tsum_sq_div_le_tsum_mul_strength`: energy bound for a flow
  dominated by a summable profile (Lyons–Peres Proposition 3.4).

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §1.2, (3.4), and Proposition 3.4.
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

/-- Definitional characterization of `branchingNumber`. -/
theorem branchingNumber_def :
    T.branchingNumber = sSup {t : ℝ≥0∞ |
      0 < ⨅ (C : Set (List ℕ)) (_ : T.IsCutset C), ∑' x : C, t⁻¹ ^ (x : List ℕ).length} := (rfl)

/-- Every infinite locally finite tree has branching number at least `1`. -/
theorem one_le_branchingNumber {T : LocallyFiniteTree} (hT : ¬T.IsFinite) :
    1 ≤ T.branchingNumber := by
  obtain ⟨r, hr⟩ := (exists_isRay_iff T).2 hT
  refine le_sSup ?_
  simp only [Set.mem_ofPred_eq, inv_one, one_pow, ENNReal.tsum_set_const, mul_one]
  refine lt_of_lt_of_le zero_lt_one (le_iInf₂ fun C hC ↦ ?_)
  obtain ⟨n, hn⟩ := hC.exists_apply_mem hr
  exact_mod_cast Set.one_le_encard_iff_nonempty.2 ⟨_, hn⟩

/-- The branching number of a locally finite tree is `0` if and only if the tree is finite. -/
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

/-- **Energy bound for a flow dominated by a summable profile** (Lyons–Peres Proposition 3.4,
with explicit constant): if a flow `θ` satisfies `θ x ≤ w x.length * c x` at every non-root
vertex, then `∑ θ(x)² / c(x) ≤ (∑ wₙ) * T.strength θ` in `[0, ∞]`. -/
theorem IsFlow.tsum_sq_div_le_tsum_mul_strength {T : LocallyFiniteTree} {θ : List ℕ → ℝ≥0}
    (hθ : T.IsFlow θ) (c : List ℕ → ℝ≥0) (w : ℕ → ℝ≥0)
    (hle : ∀ x, T.IsVertex x → x ≠ [] → θ x ≤ w x.length * c x) :
    ∑' x : {x : List ℕ // T.IsVertex x ∧ x ≠ []}, ((θ x : ℝ≥0∞) ^ 2 / c x) ≤
      (∑' n, (w n : ℝ≥0∞)) * T.strength θ := by
  classical
  refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_
  calc ∑ x ∈ F, ((θ x.val : ℝ≥0∞) ^ 2 / c x.val)
      ≤ ∑ x ∈ F, (w x.val.length : ℝ≥0∞) * θ x.val := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [pow_two, mul_div_assoc, mul_comm]
        refine mul_le_mul_left ?_ _
        refine ENNReal.div_le_of_le_mul ?_
        exact_mod_cast hle x.val x.property.1 x.property.2
    _ = ∑ n ∈ F.image (fun x ↦ x.val.length),
          ∑ x ∈ F with x.val.length = n, (w x.val.length : ℝ≥0∞) * θ x.val :=
        (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem _ hx) _).symm
    _ ≤ ∑ n ∈ F.image (fun x ↦ x.val.length), (w n : ℝ≥0∞) * T.strength θ := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.1 hn
        have hn0 : x₀.val.length ≠ 0 := (List.length_pos_iff.2 x₀.property.2).ne'
        rw [← hθ.tsum_setOf_isVertex_length_eq_strength hn0, ← ENNReal.tsum_mul_left]
        let G := F.filter fun x ↦ x.val.length = x₀.val.length
        let s : Finset {x : List ℕ // T.IsVertex x ∧ x.length = x₀.val.length} :=
          G.attach.image fun x ↦ ⟨x.val.val, x.val.property.1, by
            have hx := x.property; simp only [G, Finset.mem_filter] at hx; exact hx.2⟩
        have hsum : ∑ x ∈ G, (w x.val.length : ℝ≥0∞) * θ x.val =
            ∑ u ∈ s, (w x₀.val.length : ℝ≥0∞) * θ u.val := by
          rw [Finset.sum_image]
          · rw [← Finset.sum_attach G]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hx := x.property; simp only [G, Finset.mem_filter] at hx; simp only [hx.2]
          · rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ h
            exact Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h))
        rw [hsum]
        exact sum_le_tsum s
    _ = (∑ n ∈ F.image (fun x ↦ x.val.length), (w n : ℝ≥0∞)) * T.strength θ :=
        (Finset.sum_mul ..).symm
    _ ≤ (∑' n, (w n : ℝ≥0∞)) * T.strength θ :=
        mul_le_mul_left (sum_le_tsum _) _

end TauCeti.LocallyFiniteTree

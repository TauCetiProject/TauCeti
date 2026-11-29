/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import TauCeti.NumberTheory.ModularForms.ThetaLift.GridCenters
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-series parameters of the lower theta chain

The step from `Y_j` to `Y_{j+1}` inserts the next negative-centered block. The signs of the
stem count the omitted down centers above an entry; the added blocks are positive. This
identifies the explicitly numbered parameters with the center system and gives the block
rule at the two rank-shifted character weights.

The parameters and correspondence are those of `New.Data.paramY` and
`New.Data.paramsCorrespond_paramY` in `New/UpperBound/Objects/{Parameters,RowChain}.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open Finset TauCeti.DiscreteSeries

namespace TauCeti.OneSidedBound

/-- The doubled parameter of `Y_j` at a place of base weight `κ`. The first summand is the
base row of rank `k - 1 + m`; the second indexes the first `j` blocks of length `t`.
The odd stages lower every doubled entry by one. -/
def lowerChainParameter (k κ g m t j : ℕ) : Fin (k - 1 + m) ⊕ (Fin j × Fin t) → ℤ :=
  Sum.elim (fun i ↦ 2 * targetParameter k κ g i - (j % 2 : ℕ))
    (fun (i, b) ↦ -2 * ((κ : ℤ) + (2 * (i : ℤ) + 3) * g) + (t : ℤ) - 1 -
      2 * (b : ℤ) - (j % 2 : ℕ))

/-- On the base indices use twice the target row, with the stage parity correction. -/
@[simp] theorem lowerChainParameter_inl {k κ g m t j : ℕ} (i : Fin (k - 1 + m)) :
    lowerChainParameter k κ g m t j (.inl i) =
      2 * targetParameter k κ g i - (j % 2 : ℕ) := (rfl)

/-- On an added block use the decreasing doubled block at the corresponding negative center. -/
@[simp] theorem lowerChainParameter_inr {k κ g m t j : ℕ} (i : Fin j) (b : Fin t) :
    lowerChainParameter k κ g m t j (.inr (i, b)) =
      -2 * ((κ : ℤ) + (2 * (i : ℤ) + 3) * g) + (t : ℤ) - 1 -
        2 * (b : ℤ) - (j % 2 : ℕ) := (rfl)

private def downCenters (m j : ℕ) : Finset (Fin m ⊕ Fin m) :=
  (∅ : Finset (Fin m)).disjSum (univ.filter fun i : Fin m ↦ (i : ℕ) < j)

@[simp] private theorem inl_notMem_downCenters {m j : ℕ} (i : Fin m) :
    Sum.inl i ∉ downCenters m j := by simp [downCenters]

@[simp] private theorem inr_mem_downCenters {m j : ℕ} (i : Fin m) :
    Sum.inr i ∈ downCenters m j ↔ (i : ℕ) < j := by simp [downCenters]

private theorem downCenters_eq_map {m j : ℕ} (hj : j ≤ m) :
    downCenters m j = univ.map ((Fin.castLEEmb hj).trans Function.Embedding.inr) := by
  ext a
  rcases a with i | i
  · simp [Function.Embedding.trans_apply]
  · simp only [inr_mem_downCenters, mem_map, mem_univ, Function.Embedding.trans_apply,
      Function.Embedding.inr_apply, Sum.inr.injEq, true_and]
    exact ⟨fun h ↦ ⟨⟨i, h⟩, Fin.ext rfl⟩, fun ⟨a, h⟩ ↦ h ▸ a.isLt⟩

private theorem downCenters_succ {m j : ℕ} (hj : j < m) :
    downCenters m (j + 1) = insert (.inr ⟨j, hj⟩) (downCenters m j) := by
  ext a
  rcases a with i | i
  · simp
  · simp only [inr_mem_downCenters, mem_insert, Sum.inr.injEq, Fin.ext_iff]
    omega

private theorem card_filter_downCenters {m j a : ℕ} (ha : a ≤ m) :
    #{c ∈ (downCenters m j)ᶜ | Sum.elim (fun _ ↦ false) (fun i : Fin m ↦ decide (↑i < a)) c} =
      a - j := by
  have he :
      {c ∈ (downCenters m j)ᶜ | Sum.elim (fun _ ↦ false) (fun i : Fin m ↦ decide (↑i < a)) c} =
        (univ.filter fun i : Fin m ↦ j ≤ (i : ℕ) ∧ (i : ℕ) < a).map Function.Embedding.inr := by
    ext c
    cases c <;> simp [not_lt]
  have he' : (univ.filter fun i : Fin m ↦ j ≤ (i : ℕ) ∧ (i : ℕ) < a).map Fin.valEmbedding =
      Ico j a := by
    ext n
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_Ico, Fin.valEmbedding_apply]
    exact ⟨fun ⟨_, hi, hn⟩ ↦ hn ▸ hi, fun ⟨hj, hn⟩ ↦ ⟨⟨n, hn.trans_le ha⟩, ⟨hj, hn⟩, rfl⟩⟩
  rw [he, card_map, ← card_map (f := Fin.valEmbedding), he', Nat.card_Ico]

private theorem stem_flips_iff {k κ g m t : ℕ} (hg : 0 < g) (hk : k / 2 ≤ κ + 2 * g)
    (i : Fin (k - 1 + m)) (c : Fin m ⊕ Fin m) :
    (thetaGridCenterSystem k κ g m t false).Flips c (2 * targetParameter k κ g i) ↔
      (Sum.elim (fun _ ↦ false) (fun p : Fin m ↦ decide ((p : ℕ) < (i : ℕ) + 1 - k)) c : Bool) := by
  have hg' : (0 : ℤ) < g := by exact_mod_cast hg
  have hk' : ((k / 2 : ℕ) : ℤ) ≤ κ + 2 * (g : ℤ) := by exact_mod_cast hk
  -- The initial consecutive row lies between the two families of centers.
  by_cases hi : (i : ℕ) + 1 < k
  · rw [targetParameter_of_succ_lt _ _ hi]
    rcases c with p | p
    · rw [CenterSystem.flips_iff_of_kind_eq_up _ (thetaGridCenterSystem_kind_inl p),
        thetaGridCenterSystem_center_inl]
      simp only [Sum.elim_inl, Bool.false_eq_true, iff_false]
      have hp : (0 : ℤ) ≤ (p : ℤ) * g := by positivity
      nlinarith only [hp, hk', hg', Nat.cast_nonneg (α := ℤ) (i : ℕ)]
    · rw [CenterSystem.flips_iff_of_kind_eq_down _ (thetaGridCenterSystem_kind_inr p),
        thetaGridCenterSystem_center_inr]
      simp only [Sum.elim_inr, decide_eq_true_eq, Nat.sub_eq_zero_of_le hi.le,
        Nat.not_lt_zero, iff_false]
      have hp : (0 : ℤ) ≤ (p : ℤ) * g := by positivity
      have hi' : (i : ℤ) < (k : ℤ) - 1 := by omega
      have hk₀ : (k : ℤ) ≤ 2 * ((k / 2 : ℕ) : ℤ) + 1 := by omega
      nlinarith only [hp, hk', hg', hi', hk₀]
  -- The shifted row interleaves the negative centers, so the comparison reduces to indices.
  · rw [targetParameter_of_le_succ _ _ (Nat.le_of_not_gt hi)]
    have hs : (1 : ℤ) ≤ (i : ℤ) + 2 - k := by omega
    rcases c with p | p
    · rw [CenterSystem.flips_iff_of_kind_eq_up _ (thetaGridCenterSystem_kind_inl p),
        thetaGridCenterSystem_center_inl]
      simp only [Sum.elim_inl, Bool.false_eq_true, iff_false]
      have hnonneg : 0 ≤ ((i : ℤ) + 2 - k) * (2 * (g : ℤ)) :=
        mul_nonneg (zero_le_one.trans hs) (by positivity)
      have hp : (0 : ℤ) ≤ (p : ℤ) * g := by positivity
      nlinarith only [hnonneg, hp, hg', Nat.cast_nonneg (α := ℤ) κ]
    · rw [CenterSystem.flips_iff_of_kind_eq_down _ (thetaGridCenterSystem_kind_inr p),
        thetaGridCenterSystem_center_inr]
      simp only [Sum.elim_inr, decide_eq_true_eq]
      have hcmp : ((κ : ℤ) + (2 * (p : ℤ) + 3) * g < κ + ((i : ℤ) + 2 - k) * (2 * g)) ↔
          2 * (p : ℤ) + 3 < 2 * ((i : ℤ) + 2 - k) := by
        rw [add_lt_add_iff_left]
        simpa only [mul_assoc, mul_left_comm] using
          (mul_lt_mul_iff_of_pos_right hg' (b := 2 * (p : ℤ) + 3) (c := 2 * ((i : ℤ) + 2 - k)))
      constructor
      · intro h
        have h' := hcmp.mp (by linarith only [h])
        omega
      · intro h
        have h' := hcmp.mpr (by omega)
        linarith only [h']

private theorem block_not_flips {k κ g m t j : ℕ} (ht : t < 2 * g) {i : Fin m}
    (hi : (i : ℕ) < j) (b : Fin t) {c : Fin m ⊕ Fin m} (hc : c ∉ downCenters m j) :
    ¬ (thetaGridCenterSystem k κ g m t false).Flips c
      (-2 * ((κ : ℤ) + (2 * (i : ℤ) + 3) * g) + (t : ℤ) - 1 - 2 * (b : ℤ)) := by
  have ht' : (t : ℤ) < 2 * (g : ℤ) := by exact_mod_cast ht
  rcases c with p | p
  · rw [CenterSystem.flips_iff_of_kind_eq_up _ (thetaGridCenterSystem_kind_inl p),
      thetaGridCenterSystem_center_inl]
    have hi' : (0 : ℤ) ≤ (i : ℤ) * g := by positivity
    have hp' : (0 : ℤ) ≤ (p : ℤ) * g := by positivity
    nlinarith only [ht', hi', hp', Nat.cast_nonneg (α := ℤ) κ,
      Nat.cast_nonneg (α := ℤ) g, Nat.cast_nonneg (α := ℤ) (b : ℕ)]
  · rw [CenterSystem.flips_iff_of_kind_eq_down _ (thetaGridCenterSystem_kind_inr p),
      thetaGridCenterSystem_center_inr]
    have hp : j ≤ (p : ℕ) := Nat.le_of_not_gt ((inr_mem_downCenters p).not.mp hc)
    have hp' : (i : ℤ) + 1 ≤ (p : ℤ) := by omega
    have hmul := mul_le_mul_of_nonneg_right hp' (Nat.cast_nonneg (α := ℤ) g)
    have hb : (b : ℤ) < t := by exact_mod_cast b.isLt
    nlinarith only [ht', hmul, hb, Nat.cast_nonneg (α := ℤ) g]

private theorem isParam_lowerChainParameter {k κ g m t j : ℕ}
    (ht : t < 2 * g) (hr : Odd (k - 1 + m)) (hk : k ≤ k / 2 + κ + 2 * g) (hj : j ≤ m) :
    (thetaGridCenterSystem k κ g m t false).IsParam (downCenters m j) 1
      (Sum.elim (fun i : Fin (k - 1 + m) ↦ (-1 : ℤˣ) ^
        ((i : ℕ) + 1 - k - j)) (fun _ ↦ 1))
      (lowerChainParameter k κ g m t j) := by
  classical
  let K := thetaGridCenterSystem k κ g m t false
  have hstem : #K.stem = k - 1 + m := card_thetaGridCenterSystem_stem (by omega) hk
  have hcard : #(downCenters m j) = j := by simp [downCenters_eq_map hj]
  have hlower : K.lowering (downCenters m j) = j % 2 := by
    rw [K.lowering_eq_mod_two, hstem, hcard, Nat.mul_mod, Nat.odd_iff.mp hr, one_mul, Nat.mod_mod]
  refine ⟨?_, ?_, ?_⟩
  · rw [K.rank_def, hstem, downCenters_eq_map hj, sum_map]
    simp [K, Function.Embedding.trans_apply]
  · rw [hlower]
    ext x
    simp only [mem_image, mem_univ, true_and, CenterSystem.mem_entries,
      mem_thetaGridCenterSystem_stem, Bool.toNat_false, add_zero, Nat.cast_zero]
    constructor
    · rintro ⟨i | ⟨i, b⟩, rfl⟩
      · exact Or.inl ⟨i, by simp⟩
      · let p := Fin.castLE hj i
        refine Or.inr ⟨Sum.inr p, (inr_mem_downCenters p).mpr i.isLt, ?_⟩
        simp only [lowerChainParameter_inr, thetaGridCenterSystem_center_inr,
          thetaGridCenterSystem_length_inr, Bool.toNat_false, Nat.sub_zero, mem_centeredBlock,
          doubledBlock_def, mem_image, mem_range, p, Fin.val_castLE]
        exact ⟨b, b.isLt, by ring⟩
    · rintro (⟨i, rfl⟩ | ⟨c, hc, hx⟩)
      · exact ⟨Sum.inl i, by simp⟩
      · rcases c with i | i
        · exact (inl_notMem_downCenters _ hc).elim
        · have hi := (inr_mem_downCenters i).mp hc
          simp only [thetaGridCenterSystem_center_inr, thetaGridCenterSystem_length_inr,
            Bool.toNat_false, Nat.sub_zero, mem_centeredBlock, doubledBlock_def, mem_image,
            mem_range] at hx
          obtain ⟨b, hb, he⟩ := hx
          refine ⟨Sum.inr (⟨i, hi⟩, ⟨b, hb⟩), ?_⟩
          simp only [lowerChainParameter_inr, sub_add_cancel]
          linarith only [he]
  · intro a
    rw [hlower, one_mul]
    rcases a with i | ⟨i, b⟩
    · simp only [Sum.elim_inl, lowerChainParameter_inl, sub_add_cancel, CenterSystem.sign_def]
      have hpred := stem_flips_iff (κ := κ) (g := g) (t := t) (m := m)
        (by omega) (by omega) i
      rw [filter_congr (fun c _ ↦ hpred c), card_filter_downCenters (by have := i.isLt; omega)]
    · simp only [Sum.elim_inr, lowerChainParameter_inr, sub_add_cancel, CenterSystem.sign_def]
      have hempty : {c ∈ (downCenters m j)ᶜ | (thetaGridCenterSystem k κ g m t false).Flips c
          (-2 * ((κ : ℤ) + (2 * (i : ℤ) + 3) * g) + (t : ℤ) - 1 - 2 * (b : ℤ))} = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun c hc ↦
          block_not_flips ht (i := Fin.castLE hj i) i.isLt b
            (mem_compl.mp (mem_filter.mp hc).1) (mem_filter.mp hc).2
      rw [hempty, card_empty, pow_zero]

/-- Consecutive parameters of the lower theta chain satisfy the discrete-series block rule.
The stem sign at stage `j` is the parity of the number of omitted down centers above that
entry, namely `max(i + 1 - k - j, 0)` for stem index `i`; all added blocks have sign `1`.
For the theta correspondence, take `gap` to be `500` times the cube of the sum of the two ranks. -/
theorem isBlockRule_lowerChainParameter {k κ g m t j gap : ℕ}
    (ht : Odd t) (hr : Odd (k - 1 + m)) (hk : k ≤ k / 2 + κ + 2 * g)
    (hj : j < m) (hgap : gap + t ≤ 2 * g) :
    IsBlockRule gap
      (Sum.elim (fun i : Fin (k - 1 + m) ↦ (-1 : ℤˣ) ^ ((i : ℕ) + 1 - k - j)) (fun _ ↦ 1))
      (Sum.elim (fun i : Fin (k - 1 + m) ↦ (-1 : ℤˣ) ^ ((i : ℕ) + 1 - k - (j + 1))) (fun _ ↦ 1))
      (((k - 1 + m + j * t) / 2 : ℕ) - ((κ : ℤ) + (2 * (j : ℤ) + 3) * g))
      (((k - 1 + m + (j + 1) * t) / 2 : ℕ) - ((κ : ℤ) + (2 * (j : ℤ) + 3) * g))
      (lowerChainParameter k κ g m t j) (lowerChainParameter k κ g m t (j + 1)) := by
  -- For separation, equality of the block length and the doubled half-gap is impossible by parity.
  have htg : t < 2 * g := by have := Nat.odd_iff.mp ht; omega
  have hsep := isSeparated_thetaGridCenterSystem (enlarged := false) ht htg hr hk
  have hp := isParam_lowerChainParameter htg hr hk hj.le
  have hp' := isParam_lowerChainParameter htg hr hk hj
  rw [downCenters_succ hj] at hp'
  have h := hp.isBlockRule_insert hsep (c := .inr ⟨j, hj⟩) (by simp) (by simp)
    (show gap ≤ 2 * g - t by omega) hp'
  simpa [Fintype.card_sum, Fintype.card_prod, sub_eq_add_neg, add_comm] using h

end TauCeti.OneSidedBound

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Disjoint tests for finitely many positive functionals

Suppose each pair of positive functionals admits complementary parts of an order interval
on which the sum of their evaluations is as small as desired. For a finite family this gives
pairwise disjoint vectors on which each functional nearly attains its value at the endpoint.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Proposition 2.33.
* P. van den Bosch, *GrothendieckMarcinkiewicz*, the original finite block proof (Apache-2.0).
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/FiniteBlock.lean>
-/

public section

open Finset Set

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The sum over all indices except one is bounded by the full cardinality times a common
nonnegative upper bound. -/
private theorem sum_erase_le_card_mul [DecidableEq ι] (g : ι → ℝ) (j : ι)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ univ.erase j, g i ≤ r) :
    ∑ i ∈ univ.erase j, g i ≤ (Fintype.card ι : ℝ) * r := by
  have hs := Finset.sum_le_card_nsmul (univ.erase j) g r h
  rw [nsmul_eq_mul] at hs
  have hc : ((univ.erase j).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_erase_le
  exact hs.trans (mul_le_mul_of_nonneg_right hc hr)

private theorem finite_near_norming_vectors (f : ι → E →ₚ[ℝ] ℝ)
    {w : E} (hw : 0 ≤ w) {r : ℝ} (hr : 0 < r)
    (hpair : ∀ i j, i ≠ j → ∃ x ∈ Icc 0 w, f i x + f j (w - x) < r) :
    ∃ z : ι → E, (∀ j, z j ∈ Icc 0 w) ∧ (∀ j, f j w - (Fintype.card ι : ℝ) * r ≤ f j (z j)) ∧
      ∀ i j, i ≠ j → f i (z j) ≤ r := by
  classical
  have hx : ∀ i j : ι, ∃ x ∈ Icc 0 w, (i ≠ j → f i x + f j (w - x) < r) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨w, ⟨hw, le_rfl⟩, fun h ↦ False.elim (h hij)⟩
    · obtain ⟨x, hx, h⟩ := hpair i j hij
      exact ⟨x, hx, fun _ ↦ h⟩
  choose x hxmem hxlt using hx
  let z (j : ι) := (w - ∑ i ∈ univ.erase j, (w - x i j))⁺
  have hdiff (i j : ι) : 0 ≤ w - x i j := sub_nonneg.2 (hxmem i j).2
  refine ⟨z, fun j ↦ ⟨posPart_nonneg _, ?_⟩, ?_, ?_⟩
  · exact sup_le (sub_le_self _ (sum_nonneg fun i _ ↦ hdiff i j)) hw
  · intro j
    have hz : w - z j ≤ ∑ i ∈ univ.erase j, (w - x i j) :=
      sub_le_comm.1 (le_posPart _)
    have h : f j (w - z j) ≤ f j (∑ i ∈ univ.erase j, (w - x i j)) := (f j).monotone hz
    rw [map_sub, map_sum] at h
    have hs := sum_erase_le_card_mul (fun i ↦ f j (w - x i j)) j hr.le fun i hi ↦ by
      have hlt := hxlt i j (mem_erase.1 hi).1
      have hpos := (f i).map_nonneg (hxmem i j).1
      linarith
    linarith
  · intro i j hij
    have hle : w - x i j ≤ ∑ k ∈ univ.erase j, (w - x k j) :=
      single_le_sum (f := fun k ↦ w - x k j) (fun k _ ↦ hdiff k j)
        (mem_erase.2 ⟨hij, mem_univ i⟩)
    have hz : z j ≤ x i j := by
      calc z j ≤ (w - (w - x i j))⁺ := posPart_mono (sub_le_sub_left hle w)
        _ = x i j := by rw [sub_sub_cancel, posPart_of_nonneg (hxmem i j).1]
    have hzle : f i (z j) ≤ f i (x i j) := (f i).monotone hz
    linarith [hzle, hxlt i j hij, (f j).map_nonneg (hdiff i j)]

private theorem trim_finite_near_norming_vectors (f : ι → E →ₚ[ℝ] ℝ)
    {w : E} {r : ℝ} (hr : 0 ≤ r) (z : ι → E) (hz : ∀ j, z j ∈ Icc 0 w)
    (hnorm : ∀ j, f j w - (Fintype.card ι : ℝ) * r ≤ f j (z j))
    (hoff : ∀ i j, i ≠ j → f i (z j) ≤ r) :
    ∃ v : ι → E, (∀ j, v j ∈ Icc 0 w) ∧ Pairwise (fun i j ↦ v i ⊓ v j = 0) ∧
      ∀ j, f j w - 2 * (Fintype.card ι : ℝ) * r ≤ f j (v j) := by
  classical
  let v (j : ι) := (z j - ∑ k ∈ univ.erase j, z k)⁺
  have hz₀ (j : ι) : 0 ≤ z j := (hz j).1
  have hv_le (i j : ι) (hji : j ≠ i) : v i ≤ (z i - z j)⁺ :=
    posPart_mono (sub_le_sub_left
      (single_le_sum (f := z) (fun k _ ↦ hz₀ k) (mem_erase.2 ⟨hji, mem_univ j⟩)) _)
  refine ⟨v, fun j ↦ ⟨posPart_nonneg _, ?_⟩, ?_, ?_⟩
  · exact (posPart_mono (sub_le_self _ (sum_nonneg fun k _ ↦ hz₀ k))).trans
      ((posPart_of_nonneg (hz₀ j)).le.trans (hz j).2)
  · intro i j hij
    have h : (z i - z j)⁺ ⊓ (z j - z i)⁺ = 0 := by
      simpa only [← posPart_neg, neg_sub] using posPart_inf_negPart_eq_zero (z i - z j)
    exact le_antisymm ((inf_le_inf (hv_le i j hij.symm) (hv_le j i hij)).trans_eq h)
      (le_inf (posPart_nonneg _) (posPart_nonneg _))
  · intro j
    have h : f j (z j - ∑ k ∈ univ.erase j, z k) ≤ f j (v j) :=
      (f j).monotone (le_posPart _)
    rw [map_sub, map_sum] at h
    have hs := sum_erase_le_card_mul (fun k ↦ f j (z k)) j hr
      (fun k hk ↦ hoff j k (mem_erase.1 hk).1.symm)
    linarith [hnorm j]

omit [Fintype ι] in
/-- If each pair admits complementary cuts at `w` with arbitrarily small combined evaluation,
the finite family has simultaneous disjoint tests in `[0,w]` with arbitrarily small loss. -/
theorem exists_disjoint_norming_of_forall_exists_complement [Finite ι] (f : ι → E →ₚ[ℝ] ℝ)
    {w : E} (hw : 0 ≤ w) {η : ℝ} (hη : 0 < η)
    (hpair : ∀ i j, i ≠ j → ∀ r : ℝ, 0 < r → ∃ x ∈ Icc 0 w, f i x + f j (w - x) < r) :
    ∃ v : ι → E, (∀ j, v j ∈ Icc 0 w) ∧ Pairwise (fun i j ↦ v i ⊓ v j = 0) ∧
      ∀ j, f j w - η ≤ f j (v j) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let r := η / (2 * ((Fintype.card ι : ℝ) + 1))
  have hr : 0 < r := by positivity
  obtain ⟨z, hz, hnorm, hoff⟩ :=
    finite_near_norming_vectors f hw hr (fun i j hij ↦ hpair i j hij r hr)
  obtain ⟨v, hv, hdis, hbound⟩ := trim_finite_near_norming_vectors f hr.le z hz hnorm hoff
  refine ⟨v, hv, hdis, fun j ↦ ?_⟩
  have h : 2 * (Fintype.card ι : ℝ) * r ≤ η := by
    dsimp [r]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith [hbound j]

end TauCeti

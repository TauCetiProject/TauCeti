/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Group.Convolution.Energy
import TauCeti.MeasureTheory.Group.Opposite
import TauCeti.MeasureTheory.Measure.AEMeasurable

/-!
# Ruzsa's triangle inequality and covering lemma for measures

Let `G` be a group with an invariant measure `μ`. This file proves the two basic inequalities of
Ruzsa's calculus for sets of a group, with cardinalities replaced by measures. Product sets `X * Y`
of arbitrary sets are measured by the outer measure `μ`, and need not be measurable.

* **Ruzsa's triangle inequality.** For arbitrary sets `X`, `Y` and `Z`, if `μ` is right invariant,
  `μ (X * Z⁻¹) * μ Y ≤ μ (X * Y⁻¹) * μ (Y * Z⁻¹)`
  (`MeasureTheory.Measure.ruzsa_triangle_inequality_mulInv_mulInv_mulInv`), and if `μ` is left
  invariant, `μ (X⁻¹ * Z) * μ Y ≤ μ (X⁻¹ * Y) * μ (Y⁻¹ * Z)`
  (`MeasureTheory.Measure.ruzsa_triangle_inequality_invMul_invMul_invMul`). Each `w = x⁻¹ * z`
  has the representations `w = (x⁻¹ * y) * (y⁻¹ * z)`, one for each `y ∈ Y`, so the measure of
  representations of `w` as a product of an element of `X⁻¹ * Y` and one of `Y⁻¹ * Z` is at least
  `μ Y`; integrating over `w` gives the inequality
  (`MeasureTheory.lintegral_measure_inter_smul_inv`).
* **Ruzsa's covering lemma.** If `μ` is left invariant and `B` is null-measurable with `μ B ≠ 0`
  and `μ (A * B) ≠ ∞`, then `A` is covered by the translates `f • (B / B)` for a finite `F ⊆ A` with
  `#F * μ B ≤ μ (A * B)` (`MeasureTheory.Measure.exists_finset_subset_mul_div`). In particular, if
  `μ (A * B) ≤ K * μ B` with `K ≠ ∞` and `μ B ≠ ∞`, then `#F ≤ K`
  (`MeasureTheory.Measure.ruzsa_covering_mul`). Take `F ⊆ A` maximal with pairwise disjoint
  translates `f • B`: these lie in `A * B`, so `#F * μ B ≤ μ (A * B)`
  (`MeasureTheory.Measure.card_mul_measure_le_measure_mul_of_pairwiseDisjoint`), and every
  `a ∈ A` has `a • B` meeting some `f • B`.

The counterparts for finite sets and cardinalities are Mathlib's
`Finset.ruzsa_triangle_inequality_mulInv_mulInv_mulInv` and `Finset.ruzsa_covering_mul`; the
covering argument here adapts the maximal-family proof of the latter.

## References

* T. Tao, *Product set estimates for non-commutative groups*, Combinatorica 28 (2008), 547–594,
  Lemmas 3.2 and 3.6.
-/

public section

open Set
open scoped ENNReal Finset Pointwise

namespace MeasureTheory.Measure

variable {G : Type*} {mG : MeasurableSpace G} [Group G]

section Triangle

variable [MeasurableMul₂ G] [MeasurableInv G]

/-- **Ruzsa's triangle inequality** for a left-invariant measure: for arbitrary sets `X`, `Y`, `Z`
of a group, `μ (X⁻¹ * Z) * μ Y ≤ μ (X⁻¹ * Y) * μ (Y⁻¹ * Z)`. -/
@[to_additive /-- **Ruzsa's triangle inequality** for a left-invariant measure: for arbitrary sets
`X`, `Y`, `Z` of an additive group, `μ (-X + Z) * μ Y ≤ μ (-X + Y) * μ (-Y + Z)`. -/]
theorem ruzsa_triangle_inequality_invMul_invMul_invMul (μ : Measure G) [SFinite μ]
    [μ.IsMulLeftInvariant] (X Y Z : Set G) :
    μ (X⁻¹ * Z) * μ Y ≤ μ (X⁻¹ * Y) * μ (Y⁻¹ * Z) := by
  set P := toMeasurable μ (X⁻¹ * Y)
  set Q := toMeasurable μ (Y⁻¹ * Z)
  have hP : MeasurableSet P := measurableSet_toMeasurable μ _
  have hQ : MeasurableSet Q := measurableSet_toMeasurable μ _
  -- Every `w = x⁻¹ * z` has the representations `(x⁻¹ * y) * (y⁻¹ * z)` with `y ∈ Y`.
  have hrepr : X⁻¹ * Z ⊆ {w | μ Y ≤ μ (P ∩ w • Q⁻¹)} := by
    rintro _ ⟨x, hx, z, hz, rfl⟩
    refine (measure_smul μ x Y).symm.trans_le (measure_mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨subset_toMeasurable μ _ (mul_mem_mul hx hy), ?_⟩
    rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_inv]
    refine subset_toMeasurable μ _ ⟨y⁻¹, inv_mem_inv.2 hy, z, hz, ?_⟩
    simp [mul_assoc]
  calc μ (X⁻¹ * Z) * μ Y = μ Y * μ (X⁻¹ * Z) := mul_comm _ _
    _ ≤ μ Y * μ {w | μ Y ≤ μ (P ∩ w • Q⁻¹)} := by gcongr
    _ ≤ ∫⁻ w, μ (P ∩ w • Q⁻¹) ∂μ :=
      mul_meas_ge_le_lintegral (measurable_measure_inter_smul_inv hP hQ) _
    _ = μ (X⁻¹ * Y) * μ (Y⁻¹ * Z) := by
      rw [lintegral_measure_inter_smul_inv hP hQ, measure_toMeasurable, measure_toMeasurable]

/-- **Ruzsa's triangle inequality** for a right-invariant measure: for arbitrary sets `X`, `Y`, `Z`
of a group, `μ (X * Z⁻¹) * μ Y ≤ μ (X * Y⁻¹) * μ (Y * Z⁻¹)`. -/
@[to_additive /-- **Ruzsa's triangle inequality** for a right-invariant measure: for arbitrary
sets `X`, `Y`, `Z` of an additive group, `μ (X + -Z) * μ Y ≤ μ (X + -Y) * μ (Y + -Z)`. -/]
theorem ruzsa_triangle_inequality_mulInv_mulInv_mulInv (μ : Measure G) [SFinite μ]
    [μ.IsMulRightInvariant] (X Y Z : Set G) :
    μ (X * Z⁻¹) * μ Y ≤ μ (X * Y⁻¹) * μ (Y * Z⁻¹) := by
  have hop (E : Set G) : μ.map MulOpposite.op (MulOpposite.op '' E) = μ E :=
    measurableEmbedding_mul_op.map_apply_image μ E
  have h := ruzsa_triangle_inequality_invMul_invMul_invMul (μ.map MulOpposite.op)
    (MulOpposite.op '' Z) (MulOpposite.op '' Y) (MulOpposite.op '' X)
  rw [← image_op_inv, ← image_op_inv, ← image_op_mul, ← image_op_mul, ← image_op_mul, hop, hop,
    hop, hop] at h
  rwa [mul_comm (μ (Y * Z⁻¹))] at h

end Triangle

section Covering

variable [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant] {A B : Set G}

/-- A finite family of pairwise disjoint left translates `f • B` of a null-measurable set `B`, by
elements `f ∈ A`, has total measure `#F * μ B` at most `μ (A * B)`. -/
@[to_additive card_mul_measure_le_measure_add_of_pairwiseDisjoint
/-- A finite family of pairwise disjoint translates `f +ᵥ B` of a null-measurable set `B`, by
elements `f ∈ A`, has total measure `#F * μ B` at most `μ (A + B)`. -/]
theorem card_mul_measure_le_measure_mul_of_pairwiseDisjoint (hB : NullMeasurableSet B μ)
    {F : Finset G} (hFA : (F : Set G) ⊆ A) (hF : (F : Set G).PairwiseDisjoint (· • B)) :
    #F * μ B ≤ μ (A * B) := by
  calc (#F : ℝ≥0∞) * μ B = ∑ f ∈ F, μ (f • B) := by simp [measure_smul]
    _ = μ (⋃ f ∈ F, f • B) := (measure_biUnion_finset₀ hF.aedisjoint fun f _ ↦ hB.smul f).symm
    _ ≤ μ (A * B) := measure_mono <| iUnion₂_subset fun f hf ↦ smul_set_subset_mul (hFA hf)

/-- **Ruzsa's covering lemma** for a left-invariant measure: if `B` is null-measurable with
`μ B ≠ 0` and `μ (A * B) ≠ ∞`, then `A` is covered by `F * (B / B)` for a finite `F ⊆ A` with
`#F * μ B ≤ μ (A * B)`. -/
@[to_additive /-- **Ruzsa's covering lemma** for a left-invariant measure: if `B` is null-measurable
with `μ B ≠ 0` and `μ (A + B) ≠ ∞`, then `A` is covered by `F + (B - B)` for a finite `F ⊆ A` with
`#F * μ B ≤ μ (A + B)`. -/]
theorem exists_finset_subset_mul_div (hB : NullMeasurableSet B μ) (hB₀ : μ B ≠ 0)
    (hAB : μ (A * B) ≠ ∞) :
    ∃ F : Finset G, (F : Set G) ⊆ A ∧ #F * μ B ≤ μ (A * B) ∧ A ⊆ F * (B / B) := by
  classical
  set S := {F : Finset G | (F : Set G) ⊆ A ∧ (F : Set G).PairwiseDisjoint (· • B)}
  -- The cardinalities of the families in `S` are bounded, since `#F * μ B ≤ μ (A * B) < ∞`.
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top hAB hB₀)
  have hbdd : BddAbove (Finset.card '' S) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨F, ⟨hFA, hF⟩, rfl⟩
    have h := card_mul_measure_le_measure_mul_of_pairwiseDisjoint (μ := μ) hB hFA hF
    rw [← ENNReal.le_div_iff_mul_le (.inl hB₀) (.inr hAB)] at h
    exact_mod_cast (h.trans_lt hn).le
  have hne : (Finset.card '' S).Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  -- Take a family `F ∈ S` of maximal cardinality.
  obtain ⟨F, ⟨hFA, hF⟩, hFcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨F, hFA, card_mul_measure_le_measure_mul_of_pairwiseDisjoint hB hFA hF, fun a ha ↦ ?_⟩
  by_cases haF : a ∈ F
  · simpa using mul_mem_mul (Finset.mem_coe.2 haF) (nonempty_of_measure_ne_zero hB₀).one_mem_div
  -- Otherwise `a • B` meets some `f • B` with `f ∈ F`, by maximality of `F`.
  by_cases! H : ∀ f ∈ F, Disjoint (a • B) (f • B)
  · have hins : insert a F ∈ S := by
      refine ⟨by simpa [insert_subset_iff] using ⟨ha, hFA⟩, ?_⟩
      rw [Finset.coe_insert]
      exact hF.insert fun f hf _ ↦ H f hf
    have := le_csSup hbdd ⟨_, hins, rfl⟩
    rw [← hFcard, Finset.card_insert_of_notMem haF] at this
    omega
  obtain ⟨f, hf, hdisj⟩ := H
  obtain ⟨_, ⟨b, hb, rfl⟩, ⟨c, hc, hbc⟩⟩ := not_disjoint_iff.1 hdisj
  refine ⟨f, hf, c / b, div_mem_div hc hb, ?_⟩
  simp only [smul_eq_mul] at hbc
  dsimp only
  rw [mul_div_assoc', hbc, mul_div_cancel_right]

/-- **Ruzsa's covering lemma** for a left-invariant measure: if `B` is null-measurable with
`0 < μ B < ∞` and `μ (A * B) ≤ K * μ B` with `K ≠ ∞`, then `A` is covered by `F * (B / B)` for a
finite `F ⊆ A` with `#F ≤ K`. -/
@[to_additive /-- **Ruzsa's covering lemma** for a left-invariant measure: if `B` is null-measurable
with `0 < μ B < ∞` and `μ (A + B) ≤ K * μ B` with `K ≠ ∞`, then `A` is covered by `F + (B - B)`
for a finite `F ⊆ A` with `#F ≤ K`. -/]
theorem ruzsa_covering_mul (hB : NullMeasurableSet B μ) (hB₀ : μ B ≠ 0)
    (hB₁ : μ B ≠ ∞) {K : ℝ≥0∞} (hK : K ≠ ∞) (hAB : μ (A * B) ≤ K * μ B) :
    ∃ F : Finset G, (F : Set G) ⊆ A ∧ (#F : ℝ≥0∞) ≤ K ∧ A ⊆ F * (B / B) := by
  obtain ⟨F, hFA, hF, hAF⟩ :=
    exists_finset_subset_mul_div hB hB₀ (ne_top_of_le_ne_top (ENNReal.mul_ne_top hK hB₁) hAB)
  exact ⟨F, hFA, (ENNReal.mul_le_mul_iff_left hB₀ hB₁).1 (hF.trans hAB), hAF⟩

end Covering

end MeasureTheory.Measure

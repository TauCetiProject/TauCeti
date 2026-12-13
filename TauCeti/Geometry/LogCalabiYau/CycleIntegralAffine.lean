/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.LogCalabiYau.CycleCornerBlowup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral affine isomorphisms of corner blow-ups, refinements, and checks

This module defines integral affine isomorphisms away from the origin (`IsIntegralAffineEquiv`) on
`CycleConePoint`, proves that single corner blow-ups and arbitrary chains of corner blow-ups
(`CornerBlowupChain`) induce integral affine isomorphisms away from the origin for `n ≥ 3`
(`cornerBlowupEquiv_integralAffine`, `cornerBlowupHomeomorph_isIntegralAffineEquiv`,
`CornerBlowupChain.isIntegralAffineEquiv`), and proves independence of refinement for `n = 1, 2`
(`CornerBlowupChain.refinement_isIntegralAffineEquiv`). It finishes with sanity checks on `ℙ²`,
Hirzebruch surfaces `F_N`, interior/corner blow-ups of `ℙ²`, and the nodal cubic in `ℙ²`.

## References

* M. Gross, P. Hacking, and S. Keel, *Mirror symmetry for log Calabi–Yau surfaces I*,
  Publ. Math. IHÉS 122 (2015), §1.2, (1.1), Lemma 1.6, Example 1.7, and Lemma 1.8.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauCeti.LogCalabiYau

section IntegralAffine

private lemma chart_transition_between_openStars {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R]
    (hn : 3 ≤ n) (d : ZMod n → ℤ) (i₁ i₂ : ZMod n)
    {p : CycleConePoint n R} (hp1 : p ∈ CycleConePoint.openStar i₁)
    (hp2 : p ∈ CycleConePoint.openStar i₂) :
    ∃ g : SL(2, ℤ), ∀ q ∈ CycleConePoint.openStar i₁ ∩ CycleConePoint.openStar i₂,
      chart d i₂ q = ((g : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d i₁ q := by
  by_cases h0 : i₂ = i₁
  · subst h0; exact ⟨1, fun q _ => by simp⟩
  · by_cases h1 : i₂ = i₁ + 1
    · subst h1; exact ⟨transitionMatrix (d i₁),
        fun q hq => (transitionMatrix_mulVec_chart_of_mem_inter hn d i₁ hq).symm⟩
    · by_cases h2 : i₂ = i₁ - 1
      · subst h2; exact ⟨stepMatrix (d (i₁ - 1)),
          fun q hq => (stepMatrix_mulVec_chart_of_mem_inter hn d i₁ hq).symm⟩
      · exact absurd ⟨hp1, hp2⟩
          (Set.eq_empty_iff_forall_notMem.mp (CycleConePoint.openStar_inter_eq_empty h0 h1 h2) p)

section AffineMaps

variable {R : Type*} [CommRing R] [LinearOrder R] [TopologicalSpace R]

/-- A homeomorphism of cycle cone complexes is an integral affine isomorphism away from the
origin if it preserves the origin and every nonzero point has an open neighborhood on which
open-star charts differ by a single matrix in `SL(2, ℤ)`. -/
def IsIntegralAffineEquiv {n₁ n₂ : ℕ} (d₁ : ZMod n₁ → ℤ) (d₂ : ZMod n₂ → ℤ)
    (e : CycleConePoint n₁ R ≃ₜ CycleConePoint n₂ R) : Prop :=
  e .origin = .origin ∧ ∀ p : CycleConePoint n₁ R, p ≠ .origin →
    ∃ (U : Set (CycleConePoint n₁ R)) (i₁ : ZMod n₁) (i₂ : ZMod n₂) (g : SL(2, ℤ)),
      IsOpen U ∧ p ∈ U ∧ U ⊆ CycleConePoint.openStar i₁ ∧
        e '' U ⊆ CycleConePoint.openStar i₂ ∧
        ∀ q ∈ U, chart d₂ i₂ (e q) =
          ((g : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d₁ i₁ q

theorem IsIntegralAffineEquiv.refl [OrderClosedTopology R] {n : ℕ} (hn : 3 ≤ n)
    (d : ZMod n → ℤ) : IsIntegralAffineEquiv (R := R) d d (Homeomorph.refl _) := by
  refine ⟨rfl, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := CycleConePoint.mem_openStar_of_ne_origin hp
  exact ⟨CycleConePoint.openStar i, i, i, 1, CycleConePoint.isOpen_openStar hn i, hi,
    Set.Subset.rfl, by simp, fun q _ => by simp⟩

theorem IsIntegralAffineEquiv.symm {n₁ n₂ : ℕ} {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ}
    {e : CycleConePoint n₁ R ≃ₜ CycleConePoint n₂ R}
    (h : IsIntegralAffineEquiv d₁ d₂ e) : IsIntegralAffineEquiv d₂ d₁ e.symm := by
  refine ⟨e.symm_apply_eq.mpr h.1.symm, fun q hq => ?_⟩
  have hne : e.symm q ≠ .origin := fun heq => hq (by rw [← e.apply_symm_apply q, heq, h.1])
  obtain ⟨U, i₁, i₂, g, hU, hpU, hU1, hU2, hch⟩ := h.2 (e.symm q) hne
  refine ⟨e '' U, i₂, i₁, g⁻¹, e.isOpenMap U hU, ⟨e.symm q, hpU, by simp⟩, hU2,
    by simpa [Set.image_image] using hU1, fun r hr => ?_⟩
  rcases hr with ⟨u, hu, rfl⟩
  simp only [Homeomorph.symm_apply_apply, hch u hu, Matrix.mulVec_mulVec,
    ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

theorem IsIntegralAffineEquiv.trans {n₁ n₂ n₃ : ℕ} (hn₂ : 3 ≤ n₂)
    {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} {d₃ : ZMod n₃ → ℤ}
    {e₁ : CycleConePoint n₁ R ≃ₜ CycleConePoint n₂ R}
    {e₂ : CycleConePoint n₂ R ≃ₜ CycleConePoint n₃ R}
    (h₁ : IsIntegralAffineEquiv d₁ d₂ e₁) (h₂ : IsIntegralAffineEquiv d₂ d₃ e₂) :
    IsIntegralAffineEquiv d₁ d₃ (e₁.trans e₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun p hp => ?_⟩
  have hp1 : e₁ p ≠ .origin := fun heq => hp (e₁.injective (heq.trans h₁.1.symm))
  obtain ⟨U, i₁, i₂, g₁, hU, hpU, hU1, hU2, hch1⟩ := h₁.2 p hp
  obtain ⟨V, j₂, i₃, g₂, hV, hpV, hV2, hV3, hch2⟩ := h₂.2 (e₁ p) hp1
  obtain ⟨gtr, htr⟩ := chart_transition_between_openStars hn₂ d₂ i₂ j₂
    (hU2 ⟨p, hpU, rfl⟩) (hV2 hpV)
  refine ⟨U ∩ e₁ ⁻¹' V, i₁, i₃, g₂ * gtr * g₁, hU.inter (hV.preimage e₁.continuous),
    ⟨hpU, hpV⟩, Set.inter_subset_left.trans hU1, ?_, fun q hq => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact hV3 ⟨e₁ q, hq.2, rfl⟩
  · have hqU2 : e₁ q ∈ CycleConePoint.openStar i₂ := hU2 ⟨q, hq.1, rfl⟩
    simp only [Homeomorph.trans_apply]
    rw [hch2 (e₁ q) hq.2, htr (e₁ q) ⟨hqU2, hV2 hq.2⟩, hch1 q hq.1,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, ← map_mul, mul_assoc]

end AffineMaps

section CornerBlowupAffine

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma cornerBlowupEquiv_integralAffine_succ (hn : 3 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    {p : CycleConePoint (n + 1) R}
    (hp : p ∈ CycleConePoint.openStar ((k.val : ZMod (n + 1)) + 1)) :
    cornerBlowupEquiv k p ∈ CycleConePoint.openStar ((k.val : ZMod n) + 1) ∧
      chart d ((k.val : ZMod n) + 1) (cornerBlowupEquiv k p) =
        ((ModularGroup.T : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
          chart (cornerBlowup d k) ((k.val : ZMod (n + 1)) + 1) p := by
  have : NeZero n := ⟨by omega⟩
  have hk0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
  have hk1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
    rw [show (k.val : ZMod (n + 1)) + 1 = ((k.val + 1 : ℕ) : ZMod (n + 1)) by norm_cast,
      ZMod.val_natCast_of_lt (by omega)]
  rw [CycleConePoint.mem_openStar_iff] at hp
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · have he : cornerBlowupEquiv k (.ray ((k.val : ZMod (n + 1)) + 1) r) =
        .interior (((k.val : ZMod n) + 1) - 1) r r := by simp [add_sub_cancel_right]
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inr (Or.inl ⟨r, r, by simp⟩)), ?_⟩
    rw [he, chart_ray_self (by omega), chart_interior_pred]
    ext t; fin_cases t <;> simp [ModularGroup.T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp only [add_sub_cancel_right]
    have he : cornerBlowupEquiv k (.interior (k.val : ZMod (n + 1)) a b) =
        .interior (((k.val : ZMod n) + 1) - 1)
          ⟨a.val + b.val, add_pos a.property b.property⟩ b := by simp [add_sub_cancel_right]
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inr (Or.inl ⟨_, b, he⟩)), ?_⟩
    rw [he, chart_interior_pred, show chart (cornerBlowup d k) ((k.val : ZMod (n + 1)) + 1)
        (.interior (k.val : ZMod (n + 1)) a b) = ![a.val, b.val] from by
      simpa [add_sub_cancel_right] using
        chart_interior_pred (cornerBlowup d k) ((k.val : ZMod (n + 1)) + 1) a b]
    ext t; fin_cases t <;> simp [ModularGroup.T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have he : cornerBlowupEquiv k (.interior ((k.val : ZMod (n + 1)) + 1) a b) =
        .interior (((k.val : ZMod n) + 1) - 1)
          a ⟨a.val + b.val, add_pos a.property b.property⟩ := by simp [add_sub_cancel_right, hk1]
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inr (Or.inl ⟨a, _, he⟩)), ?_⟩
    rw [he, chart_interior_pred, chart_interior_self (by omega),
      cornerBlowup_apply_add_one (by omega)]
    ext t; fin_cases t <;> simp [ModularGroup.T, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end CornerBlowupAffine

private lemma cornerShiftDown_pred_self {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    ((k.val : ZMod (n + 1)) - 1).val ≠ k.val ∧
      ((k.val : ZMod (n + 1)) - 1).val ≠ k.val + 1 ∧
      cornerShiftDown k ((k.val : ZMod (n + 1)) - 1) = (k.val : ZMod n) - 1 := by
  have : NeZero n := ⟨by omega⟩
  rcases eq_or_ne k.val 0 with hkzero | hkpos
  · have hpred_zero : (k.val : ZMod (n + 1)) - 1 = (n : ZMod (n + 1)) := by
      rw [hkzero, Nat.cast_zero, zero_sub]
      exact (eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_succ, ZMod.natCast_self])).symm
    have hval : ((k.val : ZMod (n + 1)) - 1).val = n := by
      rw [hpred_zero, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨by omega, by omega, ?_⟩
    rw [hpred_zero, cornerShiftDown, ZMod.val_natCast_of_lt (by omega)]
    split_ifs
    · omega
    · simp [hkzero, Nat.cast_sub (by omega : 1 ≤ n)]
  · have hsub : (k.val : ZMod (n + 1)) - 1 = ((k.val - 1 : ℕ) : ZMod (n + 1)) := by
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hkpos), Nat.cast_one]
    have hval : ((k.val : ZMod (n + 1)) - 1).val = k.val - 1 := by
      rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨by omega, by omega, ?_⟩
    rw [hsub, cornerShiftDown, ZMod.val_natCast_of_lt (by omega)]
    split_ifs <;> [rw [Nat.cast_sub (Nat.pos_of_ne_zero hkpos), Nat.cast_one]; omega]

private lemma cornerBlowupEquiv_integralAffine_self {n : ℕ} {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (hn : 3 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    {p : CycleConePoint (n + 1) R}
    (hp : p ∈ CycleConePoint.openStar (k.val : ZMod (n + 1))) :
    cornerBlowupEquiv k p ∈ CycleConePoint.openStar (k.val : ZMod n) ∧
      chart d (k.val : ZMod n) (cornerBlowupEquiv k p) =
        (((1 : SL(2, ℤ)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
          chart (cornerBlowup d k) (k.val : ZMod (n + 1)) p := by
  have : NeZero n := ⟨by omega⟩
  have hk0 : (k.val : ZMod (n + 1)).val = k.val := ZMod.val_natCast_of_lt (by omega)
  rw [CycleConePoint.mem_openStar_iff] at hp
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · have hsd : cornerShiftDown k (k.val : ZMod (n + 1)) = (k.val : ZMod n) := by
      simp [cornerShiftDown, hk0]
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inl ⟨r, by simp [hk0, hsd]⟩), ?_⟩
    rw [cornerBlowupEquiv_ray_of_ne k (by omega), hsd, chart_ray_self hn,
      chart_ray_self (by omega)]
    simp
  · obtain ⟨hpred_ne0, hpred_ne1, hsd⟩ := cornerShiftDown_pred_self hn k
    have he : cornerBlowupEquiv k (.interior ((k.val : ZMod (n + 1)) - 1) a b) =
        .interior ((k.val : ZMod n) - 1) a b := by
      simp [hpred_ne0, hpred_ne1, hsd]
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inr (Or.inl ⟨a, b, he⟩)), ?_⟩
    rw [he, chart_interior_pred, chart_interior_pred]; simp
  · have he : cornerBlowupEquiv k (.interior (k.val : ZMod (n + 1)) a b) =
        .interior (k.val : ZMod n) ⟨a.val + b.val, add_pos a.property b.property⟩ b :=
      cornerBlowupEquiv_interior_self k hk0 a b
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inr (Or.inr ⟨_, b, he⟩)), ?_⟩
    rw [he, chart_interior_self hn, chart_interior_self (by omega),
      cornerBlowup_apply_self (by omega)]
    ext t; fin_cases t
    · simp
    · simp; ring

private lemma cornerShiftDown_add_two {n : ℕ} (hn : 3 ≤ n) (k : Fin n) :
    ((k.val : ZMod (n + 1)) + 2).val ≠ k.val + 1 ∧
      ((k.val : ZMod (n + 1)) + 2).val ≠ k.val ∧
      cornerShiftDown k ((k.val : ZMod (n + 1)) + 2) = (k.val : ZMod n) + 1 := by
  have : NeZero n := ⟨by omega⟩
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt k.isLt) with hk | hk
  · have h2 : ((k.val : ZMod (n + 1)) + 2).val = k.val + 2 := by
      rw [show (k.val : ZMod (n + 1)) + 2 = ((k.val + 2 : ℕ) : ZMod (n + 1)) by norm_cast,
        ZMod.val_natCast_of_lt (by omega)]
    refine ⟨by omega, by omega, ?_⟩
    dsimp only [cornerShiftDown]; rw [h2]; split_ifs <;>
      [omega; rw [show k.val + 2 - 1 = k.val + 1 by omega, Nat.cast_add, Nat.cast_one]]
  · have heq : (k.val : ZMod (n + 1)) + 2 = 0 := by
      rw [hk, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast
      rw [show (n : ZMod (n + 1)) - 1 + 2 = ((n + 1 : ℕ) : ZMod (n + 1)) by push_cast; ring,
        ZMod.natCast_self]
    have hk0 : (k.val : ZMod n) + 1 = 0 := by
      rw [hk, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel, ZMod.natCast_self]
    refine ⟨by rw [heq, ZMod.val_zero]; omega, by rw [heq, ZMod.val_zero]; omega, ?_⟩
    rw [heq, hk0]; simp [cornerShiftDown]

section CornerBlowupAffine2

variable {n : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma cornerBlowupEquiv_integralAffine_add_two (hn : 3 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    {p : CycleConePoint (n + 1) R}
    (hp : p ∈ CycleConePoint.openStar ((k.val : ZMod (n + 1)) + 2)) :
    cornerBlowupEquiv k p ∈ CycleConePoint.openStar ((k.val : ZMod n) + 1) ∧
      chart d ((k.val : ZMod n) + 1) (cornerBlowupEquiv k p) =
        ((cornerLowerMatrix : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
          chart (cornerBlowup d k) ((k.val : ZMod (n + 1)) + 2) p := by
  have : NeZero n := ⟨by omega⟩
  have hk1 : ((k.val : ZMod (n + 1)) + 1).val = k.val + 1 := by
    rw [show (k.val : ZMod (n + 1)) + 1 = ((k.val + 1 : ℕ) : ZMod (n + 1)) by norm_cast,
      ZMod.val_natCast_of_lt (by omega)]
  obtain ⟨hne1, hne0, hsd⟩ := cornerShiftDown_add_two hn k
  rw [CycleConePoint.mem_openStar_iff] at hp
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · have he : cornerBlowupEquiv k (.ray ((k.val : ZMod (n + 1)) + 2) r) =
        .ray ((k.val : ZMod n) + 1) r := by rw [cornerBlowupEquiv_ray_of_ne k hne1, hsd]
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inl ⟨r, he⟩), ?_⟩
    rw [he, chart_ray_self hn, chart_ray_self (by omega)]
    ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have he : cornerBlowupEquiv k (.interior (((k.val : ZMod (n + 1)) + 2) - 1) a b) =
        .interior (((k.val : ZMod n) + 1) - 1)
          a ⟨a.val + b.val, add_pos a.property b.property⟩ := by
      rw [show ((k.val : ZMod (n + 1)) + 2) - 1 = (k.val : ZMod (n + 1)) + 1 by ring]
      simpa [add_sub_cancel_right] using cornerBlowupEquiv_interior_succ k hk1 a b
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inr (Or.inl ⟨a, _, he⟩)), ?_⟩
    rw [he, chart_interior_pred, chart_interior_pred]
    ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have he : cornerBlowupEquiv k (.interior ((k.val : ZMod (n + 1)) + 2) a b) =
        .interior ((k.val : ZMod n) + 1) a b := by simp [hne0, hne1, hsd]
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inr (Or.inr ⟨a, b, he⟩)), ?_⟩
    rw [he, chart_interior_self hn, chart_interior_self (by omega),
      cornerBlowup_apply_add_two (by omega)]
    ext t; fin_cases t <;> [simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two];
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)]

private lemma cornerBlowupEquiv_integralAffine_other (hn : 3 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    {j : ZMod (n + 1)} (hj0 : j ≠ (k.val : ZMod (n + 1)))
    (hj1 : j ≠ (k.val : ZMod (n + 1)) + 1) (hj2 : j ≠ (k.val : ZMod (n + 1)) + 2)
    {p : CycleConePoint (n + 1) R} (hp : p ∈ CycleConePoint.openStar j) :
    cornerBlowupEquiv k p ∈ CycleConePoint.openStar (cornerShiftDown k j) ∧
      chart d (cornerShiftDown k j) (cornerBlowupEquiv k p) =
        (((1 : SL(2, ℤ)) : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ
          chart (cornerBlowup d k) j p := by
  have : NeZero n := ⟨by omega⟩
  have hkj : j.val ≠ k.val := fun h => hj0 (by rw [← ZMod.natCast_zmod_val j, h])
  have hkj1 : j.val ≠ k.val + 1 := fun h => hj1 (by
    rw [← ZMod.natCast_zmod_val j, h, Nat.cast_add, Nat.cast_one])
  have hjpred0 : (j - 1).val ≠ k.val := fun h => hj1 <| eq_add_of_sub_eq <| by
    rw [← ZMod.natCast_zmod_val (j - 1), h]
  have hjpred1 : (j - 1).val ≠ k.val + 1 := fun h => hj2 <| by
    have h1 : j - 1 = (k.val : ZMod (n + 1)) + 1 := by
      rw [← ZMod.natCast_zmod_val (j - 1), h]; norm_cast
    rw [eq_add_of_sub_eq h1, add_assoc]; norm_num
  have hsd_pred : cornerShiftDown k (j - 1) = cornerShiftDown k j - 1 := by
    have heq := cornerBlowupEquiv_coneMk_of_ne (R := R) k hjpred0 hjpred1 le_rfl (zero_le_one' R)
    rw [CycleConePoint.coneMk_zero_pos _ one_pos, CycleConePoint.coneMk_zero_pos _ one_pos,
      sub_add_cancel, cornerBlowupEquiv_ray_of_ne k hkj1] at heq
    exact eq_sub_of_add_eq (CycleConePoint.ray.inj heq).1.symm
  have hcb : cornerBlowup d k j = d (cornerShiftDown k j) :=
    cornerBlowup_of_ne (by omega) d k hkj1 hj0 hj2
  rw [CycleConePoint.mem_openStar_iff] at hp
  rcases hp with ⟨r, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · have he : cornerBlowupEquiv k (.ray j r) = .ray (cornerShiftDown k j) r :=
      cornerBlowupEquiv_ray_of_ne k hkj1 r
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inl ⟨r, he⟩), ?_⟩
    rw [he, chart_ray_self hn, chart_ray_self (by omega)]; simp
  · have he : cornerBlowupEquiv k (.interior (j - 1) a b) =
        .interior (cornerShiftDown k j - 1) a b := by simp [hjpred0, hjpred1, hsd_pred]
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inr (Or.inl ⟨a, b, he⟩)), ?_⟩
    rw [he, chart_interior_pred, chart_interior_pred]; simp
  · have he : cornerBlowupEquiv k (.interior j a b) =
        .interior (cornerShiftDown k j) a b := by simp [hkj, hkj1]
    refine ⟨CycleConePoint.mem_openStar_iff.mpr (Or.inr (Or.inr ⟨a, b, he⟩)), ?_⟩
    rw [he, chart_interior_self hn, chart_interior_self (by omega), hcb]; simp

/-- On each open star `openStar j` of the subdivided complex (`n ≥ 3`), `cornerBlowupEquiv k`
maps into an open star `openStar i` of the original complex and compares charts via an explicit
`SL(2, ℤ)` matrix (`1`, `ModularGroup.T`, or `cornerLowerMatrix`). -/
theorem cornerBlowupEquiv_integralAffine (hn : 3 ≤ n) (d : ZMod n → ℤ) (k : Fin n)
    (j : ZMod (n + 1)) :
    ∃ (i : ZMod n) (g : SL(2, ℤ)),
      ∀ {p : CycleConePoint (n + 1) R}, p ∈ CycleConePoint.openStar j →
        cornerBlowupEquiv k p ∈ CycleConePoint.openStar i ∧
          chart d i (cornerBlowupEquiv k p) =
            ((g : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart (cornerBlowup d k) j p := by
  by_cases hj1 : j = (k.val : ZMod (n + 1)) + 1
  · subst hj1
    exact ⟨_, ModularGroup.T, fun {p} hp => cornerBlowupEquiv_integralAffine_succ hn d k hp⟩
  · by_cases hj0 : j = (k.val : ZMod (n + 1))
    · subst hj0; exact ⟨_, 1, fun {p} hp => cornerBlowupEquiv_integralAffine_self hn d k hp⟩
    · by_cases hj2 : j = (k.val : ZMod (n + 1)) + 2
      · subst hj2
        exact ⟨_, cornerLowerMatrix,
          fun {p} hp => cornerBlowupEquiv_integralAffine_add_two hn d k hp⟩
      · exact ⟨_, 1, fun {p} hp => cornerBlowupEquiv_integralAffine_other hn d k hj0 hj1 hj2 hp⟩

/-- For `n ≥ 3`, `cornerBlowupHomeomorph k` is an integral affine isomorphism away from the
origin. -/
theorem cornerBlowupHomeomorph_isIntegralAffineEquiv [TopologicalSpace R] [OrderClosedTopology R]
    [IsTopologicalRing R] (hn : 3 ≤ n) (d : ZMod n → ℤ) (k : Fin n) :
    IsIntegralAffineEquiv (R := R) (cornerBlowup d k) d (cornerBlowupHomeomorph k) := by
  refine ⟨by simp, fun p hp => ?_⟩
  obtain ⟨j, hj⟩ := CycleConePoint.mem_openStar_of_ne_origin hp
  obtain ⟨i, g, hch⟩ := cornerBlowupEquiv_integralAffine (R := R) hn d k j
  refine ⟨CycleConePoint.openStar j, j, i, g, CycleConePoint.isOpen_openStar (by omega) j,
    hj, Set.Subset.rfl, ?_, fun q hq => by rw [cornerBlowupHomeomorph_apply]; exact (hch hq).2⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [cornerBlowupHomeomorph_apply]
  exact (hch hq).1

end CornerBlowupAffine2

/-- A finite sequence of corner blow-ups starting from `(n, d)`. -/
inductive CornerBlowupChain : ∀ {n : ℕ}, (ZMod n → ℤ) → ∀ {n' : ℕ}, (ZMod n' → ℤ) → Type
  | refl {n : ℕ} (d : ZMod n → ℤ) : CornerBlowupChain d d
  | step {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ} :
      CornerBlowupChain d d' → (k : Fin n') → CornerBlowupChain d (cornerBlowup d' k)

namespace CornerBlowupChain

theorem le_length {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') : n ≤ n' := by
  induction c with
  | refl => exact le_rfl
  | step _ _ ih => omega

/-- The composite subdivision bijection induced by a chain of corner blow-ups. -/
noncomputable def equiv {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    CycleConePoint n' R ≃ CycleConePoint n R :=
  match c with
  | .refl _ => Equiv.refl _
  | .step c' k => (cornerBlowupEquiv k).trans (equiv c')

section Hom

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]

/-- The composite subdivision homeomorphism induced by a chain of corner blow-ups. -/
noncomputable def homeomorph {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') : CycleConePoint n' R ≃ₜ CycleConePoint n R :=
  match c with
  | .refl _ => Homeomorph.refl _
  | .step c' k => (cornerBlowupHomeomorph k).trans (homeomorph c')

/-- Concatenation of two chains of corner blow-ups. -/
def trans {n₁ : ℕ} {d₁ : ZMod n₁ → ℤ} {n₂ : ℕ} {d₂ : ZMod n₂ → ℤ} {n₃ : ℕ} {d₃ : ZMod n₃ → ℤ}
    (c₁ : CornerBlowupChain d₁ d₂) (c₂ : CornerBlowupChain d₂ d₃) : CornerBlowupChain d₁ d₃ :=
  match c₂ with
  | .refl _ => c₁
  | .step c₂' k => .step (trans c₁ c₂') k

theorem homeomorph_trans {n₁ : ℕ} {d₁ : ZMod n₁ → ℤ} {n₂ : ℕ} {d₂ : ZMod n₂ → ℤ}
    {n₃ : ℕ} {d₃ : ZMod n₃ → ℤ} (c₁ : CornerBlowupChain d₁ d₂) (c₂ : CornerBlowupChain d₂ d₃) :
    (c₁.trans c₂).homeomorph (R := R) = c₂.homeomorph.trans c₁.homeomorph := by
  induction c₂ with
  | refl => rfl
  | step _ _ ih => ext p; simp [trans, homeomorph, ih]

/-- An arbitrary sequence of corner blow-ups preserves monodromy up to conjugacy in `SL(2, ℤ)`. -/
theorem isConj_monodromy {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') : IsConj (monodromy d') (monodromy d) := by
  induction c with
  | refl => exact IsConj.refl _
  | step _ k ih => exact (isConj_monodromy_cornerBlowup _ k).trans ih

/-- For `n ≥ 3`, the composite homeomorphism of a chain of corner blow-ups is an integral affine
isomorphism away from the origin. -/
theorem isIntegralAffineEquiv {n : ℕ} (hn : 3 ≤ n) {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') : IsIntegralAffineEquiv (R := R) d' d c.homeomorph := by
  induction c with
  | refl => exact IsIntegralAffineEquiv.refl hn _
  | @step _ d' c' k ih =>
    have hm : 3 ≤ _ := le_trans hn c'.le_length
    exact (cornerBlowupHomeomorph_isIntegralAffineEquiv hm d' k).trans hm ih

/-- For `n ≥ 3`, every open star of the subdivided complex maps into an open star of the original
complex via a single `SL(2, ℤ)` matrix along `c.homeomorph`. -/
theorem homeomorph_integralAffine {n : ℕ} (hn : 3 ≤ n) {d : ZMod n → ℤ} {n' : ℕ}
    {d' : ZMod n' → ℤ} (c : CornerBlowupChain d d') (j : ZMod n') :
    ∃ (i : ZMod n) (g : SL(2, ℤ)),
      ∀ {p : CycleConePoint n' R}, p ∈ CycleConePoint.openStar j →
        c.homeomorph p ∈ CycleConePoint.openStar i ∧
          chart d i (c.homeomorph p) =
            ((g : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) *ᵥ chart d' j p := by
  induction c with
  | refl => exact ⟨j, 1, fun hp => ⟨hp, by simp [homeomorph]⟩⟩
  | @step _ d' c' k ih =>
    have hm : 3 ≤ _ := le_trans hn c'.le_length
    obtain ⟨i₁, g₁, h1⟩ := cornerBlowupEquiv_integralAffine (R := R) hm d' k j
    obtain ⟨i, g₂, h2⟩ := ih i₁
    refine ⟨i, g₂ * g₁, fun {p} hp => ?_⟩
    obtain ⟨hp1, hch1⟩ := h1 hp
    obtain ⟨hp2, hch2⟩ := h2 hp1
    rw [← cornerBlowupHomeomorph_apply k p] at hp2
    refine ⟨hp2, ?_⟩
    simp only [homeomorph, Homeomorph.trans_apply, cornerBlowupHomeomorph_apply]
    rw [hch2, hch1, map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

end Hom

/-- Factor a non-trivial corner blow-up chain at its first step. -/
theorem exists_first_step {n : ℕ} {d : ZMod n → ℤ} {n' : ℕ} {d' : ZMod n' → ℤ}
    (c : CornerBlowupChain d d') (hlt : n < n') :
    ∃ (k : Fin n) (c' : CornerBlowupChain (cornerBlowup d k) d'),
      ∀ {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
        [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R],
        c.homeomorph (R := R) = c'.homeomorph.trans (cornerBlowupHomeomorph k) := by
  induction c with
  | refl => exact absurd hlt (lt_irrefl _)
  | @step m dₘ c₀ k ih =>
    rcases Nat.lt_or_eq_of_le c₀.le_length with hm_lt | hmeq
    · obtain ⟨k₀, c₀', hc₀'⟩ := ih hm_lt
      refine ⟨k₀, .step c₀' k, fun {R} _ _ _ _ _ _ => ?_⟩
      have hc := hc₀' (R := R)
      ext p; simp [homeomorph, hc]
    · cases c₀ with
      | refl => exact ⟨k, .refl _, fun {R} _ _ _ _ _ _ => by ext p; simp [homeomorph]⟩
      | step c₀₀ _ => exact absurd hmeq (by have := c₀₀.le_length; omega)

private lemma cornerBlowup_two_comm_seq (d : ZMod 2 → ℤ) :
    cornerBlowup (cornerBlowup d 0) 2 = cornerBlowup (cornerBlowup d 1) 0 := by
  ext j
  have hj4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hj4 j with rfl | rfl | rfl | rfl
  · have hL : cornerBlowup (cornerBlowup d 0) 2 0 = d 0 - 1 - 1 := by
      rw [show (0 : ZMod 4) = ((2 : Fin 3).val : ZMod 4) + 2 by decide, cornerBlowup_apply_add_two
        (by decide), show ((2 : Fin 3).val : ZMod 3) + 1 = ((0 : Fin 2).val : ZMod 3) by decide,
        cornerBlowup_apply_self (by decide)]; simp
    have hR : cornerBlowup (cornerBlowup d 1) 0 0 = d 0 - 1 - 1 := by
      rw [show (0 : ZMod 4) = ((0 : Fin 3).val : ZMod 4) by decide, cornerBlowup_apply_self
        (by decide), show ((0 : Fin 3).val : ZMod 3) = ((1 : Fin 2).val : ZMod 3) + 2 by decide,
        cornerBlowup_apply_add_two (by decide)]; simp [show (1 : ZMod 2) + 1 = 0 by decide]
    exact hL.trans hR.symm
  · have hL : cornerBlowup (cornerBlowup d 0) 2 1 = -1 := by
      rw [cornerBlowup_of_ne (by decide) _ _ (by decide) (by decide) (by decide),
        show cornerShiftDown (2 : Fin 3) 1 = ((0 : Fin 2).val : ZMod 3) + 1 by decide,
        cornerBlowup_apply_add_one (by decide)]
    have hR : cornerBlowup (cornerBlowup d 1) 0 1 = -1 := by
      rw [show (1 : ZMod 4) = ((0 : Fin 3).val : ZMod 4) + 1 by decide,
        cornerBlowup_apply_add_one (by decide)]
    exact hL.trans hR.symm
  · have hL : cornerBlowup (cornerBlowup d 0) 2 2 = d 1 - 1 - 1 := by
      rw [show (2 : ZMod 4) = ((2 : Fin 3).val : ZMod 4) by decide, cornerBlowup_apply_self
        (by decide), show ((2 : Fin 3).val : ZMod 3) = ((0 : Fin 2).val : ZMod 3) + 2 by decide,
        cornerBlowup_apply_add_two (by decide)]; simp
    have hR : cornerBlowup (cornerBlowup d 1) 0 2 = d 1 - 1 - 1 := by
      rw [show (2 : ZMod 4) = ((0 : Fin 3).val : ZMod 4) + 2 by decide, cornerBlowup_apply_add_two
        (by decide), show ((0 : Fin 3).val : ZMod 3) + 1 = ((1 : Fin 2).val : ZMod 3) by decide,
        cornerBlowup_apply_self (by decide)]; simp
    exact hL.trans hR.symm
  · have hL : cornerBlowup (cornerBlowup d 0) 2 3 = -1 := by
      rw [show (3 : ZMod 4) = ((2 : Fin 3).val : ZMod 4) + 1 by decide,
        cornerBlowup_apply_add_one (by decide)]
    have hR : cornerBlowup (cornerBlowup d 1) 0 3 = -1 := by
      rw [cornerBlowup_of_ne (by decide) _ _ (by decide) (by decide) (by decide),
        show cornerShiftDown (0 : Fin 3) 3 = ((1 : Fin 2).val : ZMod 3) + 1 by decide,
        cornerBlowup_apply_add_one (by decide)]
    exact hL.trans hR.symm

section HomRefinement

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [TopologicalSpace R] [OrderClosedTopology R] [IsTopologicalRing R]

private lemma cornerBlowup_two_comm_homeomorph :
    (cornerBlowupHomeomorph (R := R) (2 : Fin 3)).trans (cornerBlowupHomeomorph (0 : Fin 2)) =
      (cornerBlowupHomeomorph (R := R) (0 : Fin 3)).trans (cornerBlowupHomeomorph (1 : Fin 2)) := by
  ext p; have hj4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  cases p with
  | origin => simp
  | ray j r =>
    rcases hj4 j with rfl | rfl | rfl | rfl
    · simp +decide [-ZMod.natCast_val, Homeomorph.trans_apply, cornerShiftDown]
    · have hL : cornerBlowupEquiv (0 : Fin 2) (cornerBlowupEquiv (2 : Fin 3) (.ray 1 r)) =
          .interior 0 r r := by
        rw [cornerBlowupEquiv_ray_of_ne _ (by decide),
          show cornerShiftDown (2 : Fin 3) 1 = ((0 : Fin 2).val : ZMod 3) + 1 by decide,
          cornerBlowupEquiv_ray_succ]; simp
      have hR : cornerBlowupEquiv (1 : Fin 2) (cornerBlowupEquiv (0 : Fin 3) (.ray 1 r)) =
          .interior 0 r r := by
        rw [show (1 : ZMod 4) = ((0 : Fin 3).val : ZMod 4) + 1 by decide,
          cornerBlowupEquiv_ray_succ, cornerBlowupEquiv_interior_of_ne _ (by decide) (by decide),
          show cornerShiftDown (1 : Fin 2) ((0 : Fin 3).val : ZMod 3) = 0 by decide]
      simpa only [Homeomorph.trans_apply, cornerBlowupHomeomorph_apply] using hL.trans hR.symm
    · simp +decide [-ZMod.natCast_val, Homeomorph.trans_apply, cornerShiftDown]
    · have hL : cornerBlowupEquiv (0 : Fin 2) (cornerBlowupEquiv (2 : Fin 3) (.ray 3 r)) =
          .interior 1 r r := by
        rw [show (3 : ZMod 4) = ((2 : Fin 3).val : ZMod 4) + 1 by decide,
          cornerBlowupEquiv_ray_succ, cornerBlowupEquiv_interior_of_ne _ (by decide) (by decide),
          show cornerShiftDown (0 : Fin 2) ((2 : Fin 3).val : ZMod 3) = 1 by decide]
      have hR : cornerBlowupEquiv (1 : Fin 2) (cornerBlowupEquiv (0 : Fin 3) (.ray 3 r)) =
          .interior 1 r r := by
        rw [cornerBlowupEquiv_ray_of_ne _ (by decide),
          show cornerShiftDown (0 : Fin 3) 3 = ((1 : Fin 2).val : ZMod 3) + 1 by decide,
          cornerBlowupEquiv_ray_succ]; simp
      simpa only [Homeomorph.trans_apply, cornerBlowupHomeomorph_apply] using hL.trans hR.symm
  | interior j a b =>
    rcases hj4 j with rfl | rfl | rfl | rfl <;>
      simp +decide [-ZMod.natCast_val, Homeomorph.trans_apply, cornerShiftDown]

private lemma refinement_two_comm_isIntegralAffineEquiv (d : ZMod 2 → ℤ) :
    IsIntegralAffineEquiv (R := R) (cornerBlowup d 0) (cornerBlowup d 1)
      ((cornerBlowupHomeomorph (0 : Fin 2)).trans (cornerBlowupHomeomorph (1 : Fin 2)).symm) := by
  have hd := cornerBlowup_two_comm_seq d
  have hhom := cornerBlowup_two_comm_homeomorph (R := R)
  let h1 := cornerBlowupHomeomorph_isIntegralAffineEquiv (R := R) (by decide : 3 ≤ 3)
    (cornerBlowup d 0) (2 : Fin 3)
  let h2 := cornerBlowupHomeomorph_isIntegralAffineEquiv (R := R) (by decide : 3 ≤ 3)
    (cornerBlowup d 1) (0 : Fin 3)
  have hhe : (cornerBlowupHomeomorph (R := R) (0 : Fin 2)).trans
      (cornerBlowupHomeomorph (1 : Fin 2)).symm =
      (cornerBlowupHomeomorph (2 : Fin 3)).symm.trans (cornerBlowupHomeomorph (0 : Fin 3)) := by
    ext p
    have hq := congrArg (fun f => f ((cornerBlowupHomeomorph (R := R) (2 : Fin 3)).symm p)) hhom
    exact (cornerBlowupHomeomorph (1 : Fin 2)).symm_apply_eq.mpr
      (by simpa [Homeomorph.trans_apply] using hq)
  rw [hhe]
  have h2' : IsIntegralAffineEquiv (R := R) (cornerBlowup (cornerBlowup d 0) 2)
      (cornerBlowup d 1) (cornerBlowupHomeomorph (0 : Fin 3)) := by rw [hd]; exact h2
  exact h1.symm.trans (by decide : 3 ≤ 4) h2'

private lemma refinement_two_isIntegralAffineEquiv (d : ZMod 2 → ℤ) {n₁ n₂ : ℕ}
    {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (c₁ : CornerBlowupChain d d₁) (c₂ : CornerBlowupChain d d₂) :
    IsIntegralAffineEquiv (R := R) d₁ d₂ (c₁.homeomorph.trans c₂.homeomorph.symm) := by
  obtain ⟨k₁, c₁', hc₁'⟩ := c₁.exists_first_step (by omega)
  obtain ⟨k₂, c₂', hc₂'⟩ := c₂.exists_first_step (by omega)
  have h1 := hc₁' (R := R); have h2 := hc₂' (R := R)
  rw [show (c₁.homeomorph (R := R)).trans c₂.homeomorph.symm =
      (c₁'.homeomorph.trans ((cornerBlowupHomeomorph k₁).trans
        (cornerBlowupHomeomorph k₂).symm)).trans c₂'.homeomorph.symm by rw [h1, h2]; ext p; simp]
  have ha := c₁'.isIntegralAffineEquiv (R := R) (by decide : 3 ≤ 3)
  have hc := (c₂'.isIntegralAffineEquiv (R := R) (by decide : 3 ≤ 3)).symm
  have hb : IsIntegralAffineEquiv (R := R) (cornerBlowup d k₁) (cornerBlowup d k₂)
      ((cornerBlowupHomeomorph k₁).trans (cornerBlowupHomeomorph k₂).symm) := by
    have hk : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases hk k₁ with rfl | rfl <;> rcases hk k₂ with rfl | rfl
    · convert IsIntegralAffineEquiv.refl (R := R) (by decide : 3 ≤ 3) _; ext p; simp
    · exact refinement_two_comm_isIntegralAffineEquiv d
    · exact (refinement_two_comm_isIntegralAffineEquiv (R := R) d).symm
    · convert IsIntegralAffineEquiv.refl (R := R) (by decide : 3 ≤ 3) _; ext p; simp
  exact (ha.trans (by decide : 3 ≤ 3) hb).trans (by decide : 3 ≤ 3) hc

/-- Independence of refinement for `n = 1, 2, 3, ...`: any two corner-blowup refinements of a
cycle `(n, d)` (`1 ≤ n`) to cycles of length `≥ 3` have canonically isomorphic integral affine
structures away from the origin. -/
theorem refinement_isIntegralAffineEquiv {n : ℕ} (hn : 1 ≤ n) {d : ZMod n → ℤ} {n₁ n₂ : ℕ}
    {d₁ : ZMod n₁ → ℤ} {d₂ : ZMod n₂ → ℤ} (hn₁ : 3 ≤ n₁) (hn₂ : 3 ≤ n₂)
    (c₁ : CornerBlowupChain d d₁) (c₂ : CornerBlowupChain d d₂) :
    IsIntegralAffineEquiv (R := R) d₁ d₂ (c₁.homeomorph.trans c₂.homeomorph.symm) := by
  rcases le_or_gt 3 n with hn3 | hnlt3
  · exact (c₁.isIntegralAffineEquiv hn3).trans hn3 (c₂.isIntegralAffineEquiv hn3).symm
  · rcases (by omega : n = 2 ∨ n = 1) with rfl | rfl
    · exact refinement_two_isIntegralAffineEquiv d hn₁ hn₂ c₁ c₂
    · obtain ⟨k₁, c₁', hc₁'⟩ := c₁.exists_first_step (by omega)
      obtain ⟨k₂, c₂', hc₂'⟩ := c₂.exists_first_step (by omega)
      have hk1 : k₁ = 0 := Subsingleton.elim k₁ 0
      have hk2 : k₂ = 0 := Subsingleton.elim k₂ 0
      subst hk1 hk2
      rw [show (c₁.homeomorph (R := R)).trans c₂.homeomorph.symm =
          c₁'.homeomorph.trans c₂'.homeomorph.symm by
        rw [hc₁' (R := R), hc₂' (R := R)]; ext p; simp]
      exact refinement_two_isIntegralAffineEquiv (cornerBlowup d 0) hn₁ hn₂ c₁' c₂'

end HomRefinement

/-- Canonical refinement of a cycle of length `n ≥ 1` to length `max n 3`. -/
def canonicalRefinement : ∀ {n : ℕ}, 1 ≤ n → (d : ZMod n → ℤ) →
    Σ (n' : ℕ) (d' : ZMod n' → ℤ), {_c : CornerBlowupChain d d' // 3 ≤ n'}
  | 0, hn, _ => absurd hn (by omega)
  | 1, _, d => ⟨3, cornerBlowup (cornerBlowup d 0) 0,
      ⟨.step (.step (.refl d) 0) 0, by decide⟩⟩
  | 2, _, d => ⟨3, cornerBlowup d 0, ⟨.step (.refl d) 0, by decide⟩⟩
  | n + 3, _, d => ⟨n + 3, d, ⟨.refl d, by omega⟩⟩

end CornerBlowupChain

end IntegralAffine

section Checks

/-- Primitive ray generators of the fan of `ℙ²`. -/
def projectivePlaneRays : ZMod 3 → Fin 2 → ℤ :=
  fun i => (![![1, 0], ![0, 1], ![-1, -1]] : Fin 3 → Fin 2 → ℤ) i

/-- The fan of `ℙ²` is a complete regular two-dimensional fan, giving a global homeomorphism
`CycleConePoint 3 R ≃ₜ (Fin 2 → R)` via `toricMapHomeomorph`. -/
theorem isCompleteRegularFan_projectivePlane {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    IsCompleteRegularFan R projectivePlaneRays (fun _ => 1) where
  three_le := le_rfl
  det_eq_one i := by fin_cases i <;> decide
  wall i := by fin_cases i <;> decide
  cover v := by
    have hdet : ∀ k : ZMod 3, projectivePlaneRays k 0 * projectivePlaneRays (k + 1) 1 -
        projectivePlaneRays k 1 * projectivePlaneRays (k + 1) 0 = 1 :=
      fun k => by fin_cases k <;> decide
    have h3 : (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) + 1 = 0 := by decide
    rcases le_total 0 (v 0) with hx | hx <;> rcases le_total 0 (v 1) with hy | hy
    · exact ⟨0, (mem_toricCone_iff _ hdet 0 v).mpr
        ⟨by simpa [projectivePlaneRays] using hx, by simpa [projectivePlaneRays] using hy⟩⟩
    · exact ⟨2, (mem_toricCone_iff _ hdet 2 v).mpr ⟨by simp [projectivePlaneRays, h3.2]; linarith,
        by simp [projectivePlaneRays]; linarith⟩⟩
    · exact ⟨1, (mem_toricCone_iff _ hdet 1 v).mpr ⟨by simp [projectivePlaneRays, h3.1]; linarith,
        by simp [projectivePlaneRays]; linarith⟩⟩
    · rcases le_total (v 0) (v 1) with hxy | hxy
      · exact ⟨1, (mem_toricCone_iff _ hdet 1 v).mpr ⟨by simp [projectivePlaneRays, h3.1]; linarith,
          by simp [projectivePlaneRays]; linarith⟩⟩
      · exact ⟨2, (mem_toricCone_iff _ hdet 2 v).mpr ⟨by simp [projectivePlaneRays, h3.2]; linarith,
          by simp [projectivePlaneRays]; linarith⟩⟩
  inter_subset i j hij := by
    have hdet : ∀ k : ZMod 3,
        projectivePlaneRays k 0 * projectivePlaneRays (k + 1) 1 -
          projectivePlaneRays k 1 * projectivePlaneRays (k + 1) 0 = 1 :=
      fun k => by fin_cases k <;> decide
    have h3 : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl <;>
      first | exact absurd rfl hij |
        exact toricCone_inter_succ_subset_toricRay projectivePlaneRays hdet _ |
        exact Set.inter_comm _ _ ▸ toricCone_inter_succ_subset_toricRay projectivePlaneRays hdet _

/-- The triangle `ℙ²` has trivial monodromy, deduced from its toric fan via
`monodromy_eq_one_of_toric`. -/
theorem monodromy_projectivePlane :
    monodromy (fun i : ZMod 3 => (![1, 1, 1] : Fin 3 → ℤ) i) = 1 := by
  have heq : (fun i : ZMod 3 => (![1, 1, 1] : Fin 3 → ℤ) i) = fun _ => 1 := by
    ext i; fin_cases i <;> rfl
  rw [heq]
  exact monodromy_eq_one_of_toric (fun _ => 1) projectivePlaneRays
    (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)

/-- Primitive ray generators of the fan of the Hirzebruch surface `F_N`. -/
def hirzebruchRays (N : ℤ) : ZMod 4 → Fin 2 → ℤ :=
  fun i => (![![0, 1], ![-1, N], ![0, -1], ![1, 0]] : Fin 4 → Fin 2 → ℤ) i

private lemma hirzebruchRays_det (N : ℤ) (i : ZMod 4) :
    hirzebruchRays N i 0 * hirzebruchRays N (i + 1) 1 -
      hirzebruchRays N i 1 * hirzebruchRays N (i + 1) 0 = 1 := by
  have h4a : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧
      (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 := by decide
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases h4 i with rfl | rfl | rfl | rfl <;> simp [hirzebruchRays, h4a]

private lemma hirzebruchRays_wall (N : ℤ) (i : ZMod 4) :
    hirzebruchRays N (i - 1) + hirzebruchRays N (i + 1) =
      - (![-N, 0, N, 0] : Fin 4 → ℤ) i • hirzebruchRays N i := by
  have h4a : (0 : ZMod 4) + 1 = 1 ∧ (1 : ZMod 4) + 1 = 2 ∧
      (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 := by decide
  have h4s : (0 : ZMod 4) - 1 = 3 ∧ (1 : ZMod 4) - 1 = 0 ∧
      (2 : ZMod 4) - 1 = 1 ∧ (3 : ZMod 4) - 1 = 2 := by decide
  have h4 : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases h4 i with rfl | rfl | rfl | rfl <;>
    (ext t; fin_cases t <;> simp [hirzebruchRays, h4a, h4s])

private lemma hirzebruchRays_inter_opp {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (N : ℤ) (a b : ZMod 4) (ha : a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 3) :
    toricCone (R := R) (hirzebruchRays N) a ∩
      toricCone (R := R) (hirzebruchRays N) b ⊆ {0} := by
  have h4a : (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 := by decide
  rintro v ⟨hv1, hv2⟩
  rw [mem_toricCone_iff _ (hirzebruchRays_det N) a v] at hv1
  rw [mem_toricCone_iff _ (hirzebruchRays_det N) b v] at hv2
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : 0 ≤ v 0 * ↑N + v 1 ∧ v 0 ≤ 0 := by simpa [hirzebruchRays, h4a] using hv1
    have h2 : v 1 ≤ 0 ∧ 0 ≤ v 0 := by simpa [hirzebruchRays, h4a] using hv2
    have hv0 : v 0 = 0 := le_antisymm h1.2 h2.2
    rw [hv0, zero_mul, zero_add] at h1
    ext t; fin_cases t <;> simp [hv0, le_antisymm h2.1 h1.1]
  · have h1 : v 0 ≤ 0 ∧ ↑N * v 0 ≤ -v 1 := by simpa [hirzebruchRays, h4a] using hv1
    have h2 : 0 ≤ v 0 ∧ 0 ≤ v 1 := by simpa [hirzebruchRays, h4a] using hv2
    have hv0 : v 0 = 0 := le_antisymm h1.1 h2.1
    rw [hv0, mul_zero] at h1
    ext t; fin_cases t <;> simp [hv0, le_antisymm (by linarith [h1.2]) h2.2]

/-- The fan of `F_N` is a complete regular two-dimensional fan for every `N : ℤ`, giving a
global homeomorphism `CycleConePoint 4 R ≃ₜ (Fin 2 → R)` via `toricMapHomeomorph`. -/
theorem isCompleteRegularFan_hirzebruch {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (N : ℤ) :
    IsCompleteRegularFan R (hirzebruchRays N)
      (fun i : ZMod 4 => (![-N, 0, N, 0] : Fin 4 → ℤ) i) where
  three_le := by decide
  det_eq_one := hirzebruchRays_det N
  wall := hirzebruchRays_wall N
  cover v := by
    have h4a : (1 : ZMod 4) + 1 = 2 ∧ (2 : ZMod 4) + 1 = 3 ∧ (3 : ZMod 4) + 1 = 0 := by decide
    have hdet := hirzebruchRays_det N
    rcases le_total (v 0) 0 with hx | hx
    · rcases le_total 0 (v 1 + (N : R) * v 0) with hN | hN
      · exact ⟨0, (mem_toricCone_iff _ hdet 0 v).mpr
          ⟨by simp [hirzebruchRays]; linarith, by simp [hirzebruchRays]; linarith⟩⟩
      · exact ⟨1, (mem_toricCone_iff _ hdet 1 v).mpr
          ⟨by simp [hirzebruchRays, h4a.1]; linarith, by simp [hirzebruchRays]; linarith⟩⟩
    · rcases le_total (v 1) 0 with hy | hy
      · exact ⟨2, (mem_toricCone_iff _ hdet 2 v).mpr
          ⟨by simp [hirzebruchRays, h4a.2.1]; linarith, by simp [hirzebruchRays]; linarith⟩⟩
      · exact ⟨3, (mem_toricCone_iff _ hdet 3 v).mpr
          ⟨by simp [hirzebruchRays, h4a.2.2]; linarith, by simp [hirzebruchRays]; linarith⟩⟩
  inter_subset i j hij := by
    have h4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl <;> first
      | exact absurd rfl hij
      | exact toricCone_inter_succ_subset_toricRay (hirzebruchRays N) (hirzebruchRays_det N) _
      | exact Set.inter_comm _ _ ▸
          toricCone_inter_succ_subset_toricRay (hirzebruchRays N) (hirzebruchRays_det N) _
      | exact hirzebruchRays_inter_opp N _ _ (Or.inl ⟨rfl, rfl⟩)
      | exact hirzebruchRays_inter_opp N _ _ (Or.inr ⟨rfl, rfl⟩)
      | exact Set.inter_comm _ _ ▸ hirzebruchRays_inter_opp N _ _ (Or.inl ⟨rfl, rfl⟩)
      | exact Set.inter_comm _ _ ▸ hirzebruchRays_inter_opp N _ _ (Or.inr ⟨rfl, rfl⟩)

/-- The Hirzebruch surface `F_N` has trivial monodromy for every `N`, deduced from its toric
fan via `monodromy_eq_one_of_toric`. -/
theorem monodromy_hirzebruch (N : ℤ) :
    monodromy (fun i : ZMod 4 => (![-N, 0, N, 0] : Fin 4 → ℤ) i) = 1 :=
  monodromy_eq_one_of_toric _ (hirzebruchRays N) (hirzebruchRays_det N) (hirzebruchRays_wall N)

/-- Blowing up `ℙ²` at one smooth boundary point gives `d = ![0, 1, 1]`, whose monodromy is the
nontrivial shear `shearMatrix`. -/
theorem monodromy_projectivePlane_interiorBlowup :
    monodromy (fun i : ZMod 3 => (![0, 1, 1] : Fin 3 → ℤ) i) = shearMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [monodromy_def, devMatrix_succ, devMatrix_zero, Matrix.mul_apply, Fin.sum_univ_two]

/-- Corner blow-up of the `ℙ²` triangle still has trivial monodromy. -/
theorem monodromy_cornerBlowup_projectivePlane :
    monodromy (cornerBlowup (fun i : ZMod 3 => (![1, 1, 1] : Fin 3 → ℤ) i) 0) = 1 := by
  rw [monodromy_cornerBlowup_of_lt (by decide) _ (by decide), monodromy_projectivePlane]

/-- For `(ℙ², nodal cubic)` (`n = 1`, `d = ![9]`), the monodromy is `stepMatrix 7`, and the
three corner blow-ups of §6.5 yield `(5, -1)`, `(4, -1, -2)`, and `(3, -1, -3, -1)` with
monodromy conjugate to `stepMatrix 7`. -/
theorem monodromy_nodalCubic :
    let d₀ : ZMod 1 → ℤ := fun _ => 9
    let d₁ := cornerBlowup d₀ 0
    let d₂ := cornerBlowup d₁ 0
    let d₃ := cornerBlowup d₂ 2
    monodromy d₀ = stepMatrix 7 ∧
      (∀ j : ZMod 2, d₁ j = (![5, -1] : Fin 2 → ℤ) j) ∧
      (∀ j : ZMod 3, d₂ j = (![4, -1, -2] : Fin 3 → ℤ) j) ∧
      (∀ j : ZMod 4, d₃ j = (![3, -1, -3, -1] : Fin 4 → ℤ) j) ∧
      IsConj (monodromy d₃) (monodromy d₀) := by
  dsimp only
  refine ⟨?_, fun j => by rcases (by revert j; decide : j = 0 ∨ j = 1) with rfl | rfl <;> decide,
    fun j => by rcases (by revert j; decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      decide,
    fun j => by
      rcases (by revert j; decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        decide, ?_⟩
  · rw [monodromy_def, devMatrix_succ, devMatrix_zero, one_mul, affineWeight_one]; rfl
  · exact (isConj_monodromy_cornerBlowup _ 2).trans
      ((isConj_monodromy_cornerBlowup _ 0).trans (isConj_monodromy_cornerBlowup _ 0))

end Checks

end TauCeti.LogCalabiYau

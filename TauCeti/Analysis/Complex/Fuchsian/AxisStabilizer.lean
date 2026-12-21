/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import Mathlib.GroupTheory.GroupAction.FixedPoints
import TauCeti.Topology.Algebra.Order.Archimedean

/-!
# The stabilizer of a hyperbolic ideal endpoint pair

In a discrete subgroup of `PSL(2, ℝ)` without nonidentity involutions, the stabilizer of the
unordered ideal endpoint pair of a hyperbolic element is infinite cyclic. Orienting the axis
from the repelling to the attracting endpoint selects the generator with the least positive
translation. In coordinates with endpoints `0` and `∞`, an endpoint exchange is an involution,
while the endpoint fixers are dilations whose signed shifts form a discrete subgroup of `ℝ`.

## Main declaration

* `Subgroup.exists_zpowers_eq_stabilizer_fixedBy_of_two_lt_abs_trace` gives the generator, the
  two endpoints and the signed displacement of every power along the oriented axis.

## References

* Yoichi Imayoshi and Masahiko Taniguchi, *An Introduction to Teichmüller Spaces*,
  Chapter 2, §2.4.
* The proof via positive dilations follows the authors of
  [lean-low-dimensional-topology, `StableSets.lean`](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Quotient/StableSets.lean#L644),
  released under the [Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Matrix MulAction TauCeti.UpperHalfPlane
open TauCeti (pslS pslS_inv pslS_mul_self)
open Matrix.SpecialLinearGroup (dilation dilation_add dilation_inv dilation_zero dilation_zpow)
open scoped MatrixGroups OnePoint Pointwise

namespace Subgroup

variable {Γ : Subgroup PSL(2, ℝ)}

/-- The conjugate of a dilation shifts the unit-speed parameter of the corresponding line. -/
private theorem conj_dilation_smul_geodesicLine (p : PSL(2, ℝ)) (s t : ℝ) :
    (p * ↑(dilation s) * p⁻¹) • geodesicLine p t = geodesicLine p (s + t) := by
  rw [smul_geodesicLine, inv_mul_cancel_right, geodesicLine_mul_dilation]

/-- The signed parameters of dilations along `geodesicLine p` that belong to `Γ`. -/
private def dilationPeriods (Γ : Subgroup PSL(2, ℝ)) (p : PSL(2, ℝ)) : AddSubgroup ℝ where
  carrier := {s | MulAut.conj p (↑(dilation s) : PSL(2, ℝ)) ∈ Γ}
  zero_mem' := by simp
  add_mem' hs ht := by
    simpa only [Set.mem_ofPred_eq, dilation_add, QuotientGroup.mk_mul, map_mul]
      using Γ.mul_mem hs ht
  neg_mem' hs := by
    simpa only [Set.mem_ofPred_eq, ← dilation_inv, QuotientGroup.mk_inv, map_inv]
      using Γ.inv_mem hs

private theorem mem_dilationPeriods {p : PSL(2, ℝ)} {s : ℝ} :
    s ∈ dilationPeriods Γ p ↔ p * (↑(dilation s) : PSL(2, ℝ)) * p⁻¹ ∈ Γ :=
  Iff.rfl

private theorem discreteTopology_dilationPeriods [DiscreteTopology Γ] (p : PSL(2, ℝ)) :
    DiscreteTopology (dilationPeriods Γ p) := by
  have hmatrix : Continuous fun s : ℝ ↦ (dilation s : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [Matrix.SpecialLinearGroup.coe_dilation] <;> fun_prop
  have hdilation : Continuous fun s : ℝ ↦ (↑(dilation s) : PSL(2, ℝ)) :=
    QuotientGroup.continuous_mk.comp (continuous_induced_rng.mpr hmatrix)
  refine DiscreteTopology.of_continuous_injective
    (f := fun s : dilationPeriods Γ p ↦
      (⟨p * (↑(dilation s) : PSL(2, ℝ)) * p⁻¹, mem_dilationPeriods.mp s.property⟩ : Γ))
    (continuous_induced_rng.mpr ((continuous_const.mul
      (hdilation.comp continuous_subtypeVal)).mul continuous_const)) ?_
  intro s t h
  apply Subtype.ext
  have hpoint := congrArg (fun a : Γ ↦ (a : PSL(2, ℝ)) • geodesicLine p 0) h
  exact geodesicLine_injective p (by simpa only [conj_dilation_smul_geodesicLine, add_zero]
    using hpoint)

/-- If an element stabilizes the endpoint pair and its square can be one only when the element
is one, it fixes both endpoints and is a dilation along the line. -/
private theorem exists_eq_conj_dilation_of_mem_stabilizer_pair
    {p : PSL(2, ℝ)} {a : Γ} (horder : a ^ 2 = 1 → a = 1)
    (ha : a ∈ stabilizer Γ ({p • ((0 : ℝ) : OnePoint ℝ), p • ∞} : Set (OnePoint ℝ))) :
    ∃ u : ℝ, (a : PSL(2, ℝ)) = p * ↑(dilation u) * p⁻¹ := by
  rw [mem_stabilizer_iff, Subgroup.smul_def, Set.smul_set_insert, Set.smul_set_singleton,
    Set.pair_eq_pair_iff] at ha
  rcases ha with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact exists_eq_conj_dilation_of_smul_eq_self h₀ h₁
  · let b := MulAut.conj p⁻¹ (a : PSL(2, ℝ))
    have hb_smul (x : OnePoint ℝ) : b • x = p⁻¹ • ((a : PSL(2, ℝ)) • p • x) := by
      simp only [b, MulAut.conj_apply, inv_inv, mul_smul]
    have hb₀ : b • ((0 : ℝ) : OnePoint ℝ) = ∞ := by
      rw [hb_smul, h₀, inv_smul_smul]
    have hb₁ : b • (∞ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) := by
      rw [hb_smul, h₁, inv_smul_smul]
    obtain ⟨u, hu⟩ := exists_eq_dilation_of_smul_zero_of_smul_infty (k := b * pslS)
      (by rw [mul_smul, pslS_smul_zero, hb₁]) (by rw [mul_smul, pslS_smul_infty, hb₀])
    have hb : b = ↑(dilation u) * pslS := by
      rw [← hu, mul_assoc, pslS_mul_self, mul_one]
    have hb_sq : b ^ 2 = 1 := by
      rw [hb, pow_two, mul_assoc, ← mul_assoc pslS, pslS_mul_dilation_mul_pslS,
        ← QuotientGroup.mk_mul, ← dilation_add, add_neg_cancel, dilation_zero,
        QuotientGroup.mk_one]
    have ha_sq : a ^ 2 = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_one, ← (MulAut.conj p⁻¹).injective.eq_iff,
        map_pow, map_one]
      exact hb_sq
    have hcontr : ((0 : ℝ) : OnePoint ℝ) = ∞ := (MulAction.injective p) (by
      simpa only [horder ha_sq, Subgroup.coe_one, one_smul] using h₀)
    exact (OnePoint.coe_ne_infty 0 hcontr).elim

/-- A hyperbolic element translates positively on an axis directed from `p • 0` to `p • ∞`. -/
private theorem exists_eq_conj_dilation_pos_of_two_lt_abs_trace {A : SL(2, ℝ)}
    (htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ (p : PSL(2, ℝ)) (s : ℝ), 0 < s ∧
      (A : PSL(2, ℝ)) = p * (↑(dilation s) : PSL(2, ℝ)) * p⁻¹ := by
  obtain ⟨p, s, hs, hA⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace htr
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine ⟨p * pslS, -s, neg_pos.mpr hneg, ?_⟩
    have h := pslS_mul_dilation_mul_pslS (-s)
    rw [neg_neg] at h
    rw [hA, _root_.mul_inv_rev, pslS_inv, ← h]
    group
  · exact ⟨p, s, hpos, hA⟩

/-- The ideal fixed-point set of a nontrivial conjugated dilation is its axis endpoint pair. -/
private theorem fixedBy_conj_dilation (p : PSL(2, ℝ)) {s : ℝ} (hs : s ≠ 0) :
    fixedBy (OnePoint ℝ) (p * ↑(dilation s) * p⁻¹) = {p • ((0 : ℝ) : OnePoint ℝ), p • ∞} := by
  have hfix : fixedBy (OnePoint ℝ) (↑(dilation s) : PSL(2, ℝ)) =
      {((0 : ℝ) : OnePoint ℝ), ∞} := by
    ext x
    rw [mem_fixedBy, Set.mem_insert_iff, Set.mem_singleton_iff, dilation_smul_eq_self_iff hs]
  rw [← smul_fixedBy, hfix, Set.smul_set_insert, Set.smul_set_singleton]

/-- The stabilizer in `Γ` of the unordered ideal fixed-point pair of a hyperbolic element is
generated by an infinite-order translation `γ`. The axis `geodesicLine p` is directed from the
repelling endpoint `p • 0` to the attracting endpoint `p • ∞`, as `A` shifts it by `s > 0`.
The least strictly positive shift is `ℓ`, and the signed shift of `γ ^ n` is `n * ℓ`. -/
theorem exists_zpowers_eq_stabilizer_fixedBy_of_two_lt_abs_trace [DiscreteTopology Γ]
    (hΓ : ∀ a : Γ, a ^ 2 = 1 → a = 1) {A : SL(2, ℝ)}
    (hA : (A : PSL(2, ℝ)) ∈ Γ) (htr : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ (p : PSL(2, ℝ)) (s : ℝ) (γ : Γ) (ℓ : ℝ),
      0 < s ∧
      (∀ t : ℝ, (A : PSL(2, ℝ)) • geodesicLine p t = geodesicLine p (s + t)) ∧
      fixedBy (OnePoint ℝ) (A : PSL(2, ℝ)) = {p • ((0 : ℝ) : OnePoint ℝ), p • ∞} ∧
      zpowers γ = stabilizer Γ (fixedBy (OnePoint ℝ) (A : PSL(2, ℝ))) ∧
      Function.Injective (fun n : ℤ ↦ γ ^ n) ∧
      (∀ (n : ℤ) (t : ℝ), γ ^ n • geodesicLine p t = geodesicLine p (n * ℓ + t)) ∧
      IsLeast {u : ℝ | 0 < u ∧
        ∃ a ∈ stabilizer Γ (fixedBy (OnePoint ℝ) (A : PSL(2, ℝ))),
          ∀ t : ℝ, a • geodesicLine p t = geodesicLine p (u + t)} ℓ := by
  obtain ⟨p, s, hs, hconj⟩ := exists_eq_conj_dilation_pos_of_two_lt_abs_trace htr
  let := discreteTopology_dilationPeriods (Γ := Γ) p
  have hs_mem : s ∈ dilationPeriods Γ p := mem_dilationPeriods.mpr (hconj ▸ hA)
  have hperiods : dilationPeriods Γ p ≠ ⊥ := AddSubgroup.ne_bot_iff_exists_ne_zero.mpr
    ⟨⟨s, hs_mem⟩, fun h ↦ hs.ne' (congrArg Subtype.val h)⟩
  obtain ⟨ℓ, hℓ⟩ := AddSubgroup.exists_isLeast_pos_of_discreteTopology hperiods
  have hmul := AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos hℓ
  let γ : Γ := ⟨p * ↑(dilation ℓ) * p⁻¹, mem_dilationPeriods.mp hℓ.1.1⟩
  have hγpow (n : ℤ) : ((γ ^ n : Γ) : PSL(2, ℝ)) = p * ↑(dilation (n * ℓ)) * p⁻¹ := by
    rw [Subgroup.coe_zpow]
    -- Express the chosen lift using the conjugation automorphism to apply `map_zpow`.
    change (MulAut.conj p (↑(dilation ℓ) : PSL(2, ℝ))) ^ n = MulAut.conj p ↑(dilation (n * ℓ))
    rw [← map_zpow, ← QuotientGroup.mk_zpow, dilation_zpow]
  have hγshift (n : ℤ) (t : ℝ) : γ ^ n • geodesicLine p t = geodesicLine p (n * ℓ + t) := by
    rw [Subgroup.smul_def, hγpow, conj_dilation_smul_geodesicLine]
  have hfix : fixedBy (OnePoint ℝ) (A : PSL(2, ℝ)) =
      {p • ((0 : ℝ) : OnePoint ℝ), p • ∞} := by
    rw [hconj, fixedBy_conj_dilation p hs.ne']
  have hstab : zpowers γ = stabilizer Γ (fixedBy (OnePoint ℝ) (A : PSL(2, ℝ))) := by
    rw [hfix]
    refine le_antisymm (zpowers_le.mpr ?_) ?_
    · rw [mem_stabilizer_iff, Subgroup.smul_def, Set.smul_set_insert, Set.smul_set_singleton]
      simp only [γ, mul_smul, inv_smul_smul, dilation_smul_zero, dilation_smul_infty]
    · intro a ha
      obtain ⟨u, hu⟩ := exists_eq_conj_dilation_of_mem_stabilizer_pair (hΓ a) ha
      have hmem : u ∈ dilationPeriods Γ p := mem_dilationPeriods.mpr (hu ▸ a.property)
      rw [← hmul, AddSubgroup.mem_zmultiples_iff] at hmem
      obtain ⟨n, rfl⟩ := hmem
      exact mem_zpowers_iff.mpr ⟨n, Subtype.ext (by
        simpa only [zsmul_eq_mul, hγpow] using hu.symm)⟩
  refine ⟨p, s, γ, ℓ, hs, ?_, hfix, hstab, ?_, hγshift, ?_⟩
  · intro t
    rw [hconj, conj_dilation_smul_geodesicLine]
  · intro m n hmn
    have hpoint := congrArg (fun a : Γ ↦ a • geodesicLine p 0) hmn
    simp only [hγshift, add_zero] at hpoint
    exact_mod_cast mul_right_cancel₀ hℓ.1.2.ne' (geodesicLine_injective p hpoint)
  · refine ⟨⟨hℓ.1.2, γ, hstab ▸ mem_zpowers γ, ?_⟩, ?_⟩
    · simpa only [zpow_one, Int.cast_one, one_mul] using hγshift 1
    · rintro u ⟨hu, a, ha, hashift⟩
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp (hstab.symm ▸ ha)
      have hnu : (n : ℝ) * ℓ = u := geodesicLine_injective p
        (by simpa only [add_zero] using (hγshift n 0).symm.trans (hashift 0))
      have hmem : u ∈ dilationPeriods Γ p := by
        rw [← hmul, ← hnu, ← zsmul_eq_mul]
        exact AddSubgroup.zsmul_mem_zmultiples _ _
      exact hℓ.2 ⟨hmem, hu⟩

end Subgroup

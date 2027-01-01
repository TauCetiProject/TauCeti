/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Variational.AllenCahn.SurfaceTension
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Guaraco's double-well potentials

`IsGuaracoPotential` formalizes Assumption A. The potential is nonnegative and C³,
with nondegenerate zeros at ±1 and one additional critical point, a local maximum
in (-1, 1). We characterize its critical points and zero set, prove strict positivity
of the surface tension and show that `intervalBasePotential C` qualifies iff `0 < C`.

## References

M. A. M. Guaraco, *Min-max for phase transitions and the existence of embedded
minimal hypersurfaces*, J. Differential Geom. 108 (2018), §3.1, arXiv:1505.06698.
-/

public section

namespace TauCeti.AllenCahn

/-- A nonnegative C³ potential with nondegenerate wells at ±1 and a single
additional critical point, a local maximum between the wells. -/
structure IsGuaracoPotential (W : ℝ → ℝ) : Prop where
  /-- Three continuous derivatives. -/
  contDiff : ContDiff ℝ 3 W
  /-- The energy density is nonnegative. -/
  nonneg : ∀ x, 0 ≤ W x
  /-- The left phase has zero energy. -/
  neg_one : W (-1) = 0
  /-- The right phase has zero energy. -/
  one : W 1 = 0
  /-- The left well is nondegenerate. -/
  iteratedDeriv_two_neg_one_pos : 0 < iteratedDeriv 2 W (-1)
  /-- The right well is nondegenerate. -/
  iteratedDeriv_two_one_pos : 0 < iteratedDeriv 2 W 1
  /-- The only other critical point is an interior maximum. -/
  exists_isLocalMax : ∃ c ∈ Set.Ioo (-1 : ℝ) 1, IsLocalMax W c ∧
    ∀ x, deriv W x = 0 → x = -1 ∨ x = c ∨ x = 1

variable {W : ℝ → ℝ}

/-- The critical points are exactly the two wells and the intervening maximum. -/
theorem IsGuaracoPotential.exists_isLocalMax_forall_deriv_eq_zero_iff (h : IsGuaracoPotential W) :
    ∃ c ∈ Set.Ioo (-1 : ℝ) 1, IsLocalMax W c ∧
      ∀ x, deriv W x = 0 ↔ x = -1 ∨ x = c ∨ x = 1 := by
  obtain ⟨c, hc, hmax, hcrit⟩ := h.exists_isLocalMax
  refine ⟨c, hc, hmax, fun x ↦ ⟨hcrit x, ?_⟩⟩
  rintro (rfl | rfl | rfl)
  · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun z ↦
      h.neg_one ▸ h.nonneg z)
  · exact hmax.deriv_eq_zero
  · exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun z ↦
      h.one ▸ h.nonneg z)

/-- A Guaraco potential vanishes exactly at the wells `-1` and `1`. -/
theorem IsGuaracoPotential.eq_zero_iff (h : IsGuaracoPotential W) {x : ℝ} :
    W x = 0 ↔ x = -1 ∨ x = 1 := by
  obtain ⟨c, hc, hmax, hcrit⟩ := h.exists_isLocalMax
  have zeros (y : ℝ) (hy : W y = 0) : y = -1 ∨ y = c ∨ y = 1 := by
    exact hcrit y (IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun z ↦
      hy ▸ h.nonneg z))
  refine ⟨fun hx ↦ ?_, fun e ↦ e.elim (fun he ↦ he ▸ h.neg_one) (fun he ↦ he ▸ h.one)⟩
  rcases zeros x hx with h | rfl | h
  · exact Or.inl h
  · obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hmax
    obtain ⟨y, hxy, hy⟩ := exists_between (lt_min hab.2 hc.2)
    have hle : W y ≤ W x := hsub ⟨hab.1.trans hxy, (lt_min_iff.mp hy).1⟩
    rcases zeros y (le_antisymm (hle.trans_eq hx) (h.nonneg y)) with he | he | he
    · exact absurd he (hc.1.trans hxy).ne'
    · exact absurd he hxy.ne'
    · exact absurd he (lt_min_iff.mp hy).2.ne
  · exact Or.inr h

/-- The surface tension of a Guaraco potential is strictly positive. -/
theorem IsGuaracoPotential.surfaceTension_pos (h : IsGuaracoPotential W) :
    0 < surfaceTension W := by
  exact AllenCahn.surfaceTension_pos h.contDiff.continuous.continuousOn
    ⟨0, by norm_num, (h.nonneg 0).lt_of_ne (Ne.symm (by simp [h.eq_zero_iff]))⟩

/-- The scaled quartic meets Guaraco's assumptions exactly at positive rates. -/
@[simp]
theorem isGuaracoPotential_intervalBasePotential_iff {C : ℝ} :
    IsGuaracoPotential (intervalBasePotential C) ↔ 0 < C := by
  constructor
  · intro h
    have hp := h.iteratedDeriv_two_one_pos
    norm_num at hp
    linarith
  intro hC
  refine ⟨contDiff_intervalBasePotential C, fun x ↦ ?_, ?_, ?_, ?_, ?_,
    0, by norm_num, ?_, ?_⟩
  · rw [intervalBasePotential_apply]
    positivity
  · norm_num [intervalBasePotential_apply]
  · norm_num [intervalBasePotential_apply]
  · norm_num
    positivity
  · norm_num
    positivity
  · filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)] with x hx
    simp only [intervalBasePotential_apply]
    apply mul_le_mul_of_nonneg_left _ hC.le
    have hx' : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]
  · intro x hx
    simp only [deriv_intervalBasePotential, mul_eq_zero, hC.ne', false_or,
      sub_eq_zero] at hx
    rcases hx with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · grind [sq_eq_one_iff]

end TauCeti.AllenCahn

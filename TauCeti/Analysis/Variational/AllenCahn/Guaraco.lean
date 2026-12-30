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

Assumption A of Guaraco (2018, §3.1) rules out extra zeros even when the interior
maximum is degenerate. In particular the surface tension used to normalize the
Allen–Cahn energy varifold is strictly positive.
-/

public section

namespace TauCeti.AllenCahn

/-- A nonnegative C³ potential with nondegenerate wells at ±1 and a single
additional critical point, a local maximum between the wells. -/
structure IsGuaracoPotential (W : ℝ → ℝ) : Prop where
  /-- Three continuous derivatives. -/
  smooth : ContDiff ℝ 3 W
  /-- The energy density is nonnegative. -/
  nonneg : ∀ x, 0 ≤ W x
  /-- The left phase has zero energy. -/
  neg_one : W (-1) = 0
  /-- The right phase has zero energy. -/
  one : W 1 = 0
  /-- The left well is nondegenerate. -/
  curvature_neg_one : 0 < iteratedDeriv 2 W (-1)
  /-- The right well is nondegenerate. -/
  curvature_one : 0 < iteratedDeriv 2 W 1
  /-- The only other critical point is an interior maximum. -/
  barrier : ∃ c ∈ Set.Ioo (-1 : ℝ) 1, IsLocalMax W c ∧
    ∀ x, deriv W x = 0 → x = -1 ∨ x = c ∨ x = 1

variable {W : ℝ → ℝ}

/-- Only the wells have zero potential. A zero at the barrier would force
an interval of global minima, each of which is critical. -/
theorem IsGuaracoPotential.eq_zero_iff (h : IsGuaracoPotential W) {x : ℝ} :
    W x = 0 ↔ x = -1 ∨ x = 1 := by
  obtain ⟨c, hc, hmax, hcrit⟩ := h.barrier
  have zeros (y : ℝ) (hy : W y = 0) : y = -1 ∨ y = c ∨ y = 1 := by
    have hmin : IsLocalMin W y := Filter.Eventually.of_forall fun z ↦ hy ▸ h.nonneg z
    exact hcrit y hmin.deriv_eq_zero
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

/-- The full transition cost is a valid positive normalization. -/
theorem IsGuaracoPotential.surfaceTension_pos (h : IsGuaracoPotential W) :
    0 < surfaceTension W := by
  rw [surfaceTension_def]
  refine intervalIntegral.integral_pos (f := fun x ↦ Real.sqrt (2 * W x))
    (by norm_num : (-1 : ℝ) < 1)
    (continuous_const.mul h.smooth.continuous).sqrt.continuousOn
    (fun _ _ ↦ Real.sqrt_nonneg _) ⟨0, by norm_num, ?_⟩
  have hpos : 0 < W 0 := (h.nonneg 0).lt_of_ne (Ne.symm (by simp [h.eq_zero_iff]))
  exact Real.sqrt_pos.2 (mul_pos two_pos hpos)

/-- The scaled quartic meets Guaraco's assumptions exactly at positive rates. -/
@[simp]
theorem isGuaracoPotential_intervalBasePotential_iff {C : ℝ} :
    IsGuaracoPotential (intervalBasePotential C) ↔ 0 < C := by
  constructor
  · intro h
    have hp := h.curvature_one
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

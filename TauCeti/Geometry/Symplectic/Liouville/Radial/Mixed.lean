/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Radial.ProductStop
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Mixed directions in a radial product stop

In the product stop of Ganatra–Pardon–Shende (1.5), the two axial pieces are the stops
obtained by emptying one factor. On the remaining piece, the relative logarithmic radius
is unchanged by simultaneous scaling. Together with the two stopped directions it gives
global coordinates, including across the corner of the max norm sphere.
-/

public section

open NormedSpace Set

namespace TauCeti.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem recoverRadius {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : max a b = 1) :
    Real.exp (min (Real.log a - Real.log b) 0) = a := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab] at h
    rw [min_eq_left (sub_nonpos.mpr (Real.log_le_log ha hab)), h, Real.log_one, sub_zero,
      Real.exp_log ha]
  rw [max_eq_left hba] at h
  rw [min_eq_right (sub_nonneg.mpr (Real.log_le_log hb hba)), Real.exp_zero, h]

private theorem scaledDirection {s : Set E} (x : ↥(Metric.sphere 0 1 ∩ s)) (r : ℝ) :
    ‖Real.exp r • x.val‖ = Real.exp r ∧ Real.exp r • x.val ≠ 0 ∧
      normalize (Real.exp r • x.val) = x.val := by
  have hx : ‖x.val‖ = 1 := by simpa using x.property.1
  have hn : ‖Real.exp r • x.val‖ = Real.exp r := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos r).le, hx, mul_one]
  exact ⟨hn, norm_ne_zero_iff.mp (hn.trans_ne (Real.exp_pos r).ne'),
    (normalize_smul_of_pos (Real.exp_pos r) _).trans (normalize_eq_self_of_norm_eq_one hx)⟩

/-- The mixed stratum of the radial product stop is parametrized by the stopped unit
directions and the logarithmic radius of the first factor relative to the second. -/
noncomputable def mixedProductStopHomeomorph (s : Set E) (t : Set F) :
    {p : E × F // p ∈ productStop s t ∧ p.1 ≠ 0 ∧ p.2 ≠ 0} ≃ₜ
      ↥(Metric.sphere 0 1 ∩ s) × ↥(Metric.sphere 0 1 ∩ t) × ℝ where
  toFun p := by
    have hx := (mem_productStop.mp p.property.1).2.1
    have hy := (mem_productStop.mp p.property.1).2.2
    have ha := p.property.2.1
    have hb := p.property.2.2
    exact (⟨normalize p.val.1, by simp [norm_normalize ha],
        (mem_relativeSkeleton.mp hx).resolve_left ha⟩,
      ⟨normalize p.val.2, by simp [norm_normalize hb],
        (mem_relativeSkeleton.mp hy).resolve_left hb⟩,
      Real.log ‖p.val.1‖ - Real.log ‖p.val.2‖)
  invFun q := ⟨(Real.exp (min q.2.2 0) • q.1.val, Real.exp (min (-q.2.2) 0) • q.2.1.val), by
    obtain ⟨hx, ha, hnx⟩ := scaledDirection q.1 (min q.2.2 0)
    obtain ⟨hy, hb, hny⟩ := scaledDirection q.2.1 (min (-q.2.2) 0)
    refine ⟨mem_productStop.mpr ⟨?_,
      mem_relativeSkeleton.mpr (Or.inr (hnx.symm ▸ q.1.property.2)),
      mem_relativeSkeleton.mpr (Or.inr (hny.symm ▸ q.2.1.property.2))⟩, ha, hb⟩
    rw [Prod.norm_def, hx, hy]
    rcases le_total q.2.2 0 with h | h
    · simp [min_eq_left h, min_eq_right (neg_nonneg.mpr h), Real.exp_le_one_iff.mpr h]
    · simp [min_eq_right h, min_eq_left (neg_nonpos.mpr h),
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)]⟩
  left_inv p := by
    have h := (mem_productStop.mp p.property.1).1
    rw [Prod.norm_def] at h
    have ha := norm_pos_iff.mpr p.property.2.1
    have hb := norm_pos_iff.mpr p.property.2.2
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      rw [recoverRadius ha hb h, norm_smul_normalize]
    · dsimp
      rw [neg_sub, recoverRadius hb ha ((max_comm _ _).trans h), norm_smul_normalize]
  right_inv q := by
    obtain ⟨hx, _, hnx⟩ := scaledDirection q.1 (min q.2.2 0)
    obtain ⟨hy, _, hny⟩ := scaledDirection q.2.1 (min (-q.2.2) 0)
    refine Prod.ext (Subtype.ext hnx) (Prod.ext (Subtype.ext hny) ?_)
    dsimp
    rw [hx, hy, Real.log_exp, Real.log_exp]
    grind
  continuous_toFun := by
    have hx := fun p : {p : E × F // p ∈ productStop s t ∧ p.1 ≠ 0 ∧ p.2 ≠ 0} ↦
      norm_ne_zero_iff.mpr p.property.2.1
    have hy := fun p : {p : E × F // p ∈ productStop s t ∧ p.1 ≠ 0 ∧ p.2 ≠ 0} ↦
      norm_ne_zero_iff.mpr p.property.2.2
    dsimp [NormedSpace.normalize]
    fun_prop (disch := first | exact hx | exact hy | exact hx _ | exact hy _)
  continuous_invFun := by
    dsimp
    fun_prop

end TauCeti.Radial

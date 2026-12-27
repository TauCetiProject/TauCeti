/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Radial.ProductStop
import TauCeti.Analysis.SpecialFunctions.Log.Basic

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
    obtain ⟨hx, ha, hnx⟩ :=
      norm_and_normalize_smul_of_norm_eq_one (mem_sphere_zero_iff_norm.mp q.1.property.1)
        (Real.exp_pos (min q.2.2 0))
    obtain ⟨hy, hb, hny⟩ :=
      norm_and_normalize_smul_of_norm_eq_one (mem_sphere_zero_iff_norm.mp q.2.1.property.1)
        (Real.exp_pos (min (-q.2.2) 0))
    refine ⟨mem_productStop.mpr ⟨?_,
      mem_relativeSkeleton.mpr (Or.inr (hnx.symm ▸ q.1.property.2)),
      mem_relativeSkeleton.mpr (Or.inr (hny.symm ▸ q.2.1.property.2))⟩, ha, hb⟩
    rw [Prod.norm_def, hx, hy]
    rw [← Real.exp_monotone.map_max]
    exact congrArg Real.exp (congrArg OrderDual.ofDual
      (posPart_inf_negPart_eq_zero (OrderDual.toDual q.2.2))) |>.trans Real.exp_zero⟩
  left_inv p := by
    have h := (mem_productStop.mp p.property.1).1
    rw [Prod.norm_def] at h
    have ha := norm_pos_iff.mpr p.property.2.1
    have hb := norm_pos_iff.mpr p.property.2.2
    apply Subtype.ext
    apply Prod.ext
    · dsimp
      rw [Real.exp_min_log_sub_log_zero_of_max_eq_one ha hb h,
        norm_smul_normalize]
    · dsimp
      rw [neg_sub, Real.exp_min_log_sub_log_zero_of_max_eq_one hb ha ((max_comm _ _).trans h),
        norm_smul_normalize]
  right_inv q := by
    obtain ⟨hx, _, hnx⟩ :=
      norm_and_normalize_smul_of_norm_eq_one (mem_sphere_zero_iff_norm.mp q.1.property.1)
        (Real.exp_pos (min q.2.2 0))
    obtain ⟨hy, _, hny⟩ :=
      norm_and_normalize_smul_of_norm_eq_one (mem_sphere_zero_iff_norm.mp q.2.1.property.1)
        (Real.exp_pos (min (-q.2.2) 0))
    refine Prod.ext (Subtype.ext hnx) (Prod.ext (Subtype.ext hny) ?_)
    dsimp
    rw [hx, hy, Real.log_exp, Real.log_exp]
    exact posPart_sub_negPart (OrderDual.toDual q.2.2)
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

variable {s : Set E} {t : Set F}


/-- The first stopped direction is the normalized first component. -/
@[simp]
theorem mixedProductStopHomeomorph_fst
    (p : {p : E × F // p ∈ productStop s t ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}) :
    (mixedProductStopHomeomorph s t p).1.val =
      normalize p.val.1 := by rfl

/-- The second stopped direction is the normalized second component. -/
@[simp]
theorem mixedProductStopHomeomorph_snd_fst
    (p : {p : E × F // p ∈ productStop s t ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}) :
    (mixedProductStopHomeomorph s t p).2.1.val =
      normalize p.val.2 := by rfl

/-- The real coordinate is the difference of the logarithmic radii. -/
@[simp]
theorem mixedProductStopHomeomorph_snd_snd
    (p : {p : E × F // p ∈ productStop s t ∧ p.1 ≠ 0 ∧ p.2 ≠ 0}) :
    (mixedProductStopHomeomorph s t p).2.2 =
      Real.log ‖p.val.1‖ - Real.log ‖p.val.2‖ := by rfl

/-- The inverse scales the first direction by the exponential of the truncated coordinate. -/
@[simp]
theorem mixedProductStopHomeomorph_symm_fst
    (q : ↥(Metric.sphere 0 1 ∩ s) × ↥(Metric.sphere 0 1 ∩ t) × ℝ) :
    ((mixedProductStopHomeomorph s t).symm q).val.1 =
      Real.exp (min q.2.2 0) • q.1.val := by rfl

/-- The inverse scales the second direction using the negated coordinate. -/
@[simp]
theorem mixedProductStopHomeomorph_symm_snd
    (q : ↥(Metric.sphere 0 1 ∩ s) × ↥(Metric.sphere 0 1 ∩ t) × ℝ) :
    ((mixedProductStopHomeomorph s t).symm q).val.2 =
      Real.exp (min (-q.2.2) 0) • q.2.1.val := by rfl

end TauCeti.Radial

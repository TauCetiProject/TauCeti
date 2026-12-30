/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Radial.Product.Stop

/-!
# Removing directions from a radial product stop

Changing the first stop from `s` to `u` removes a copy of the entire second relative
skeleton over each discarded unit direction. We use the section where the first
component has norm one. Unlike the mixed stratum, this chart includes the first axis.
-/

public section

open NormedSpace Set

namespace TauCeti.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s u : Set E} {t : Set F}

/-- The second axis is unaffected by changing the first stop. Away from it, the
first direction determines which points of the original stop disappear. -/
theorem mem_productStop_sdiff_left {p : E × F} :
    p ∈ productStop s t \ productStop u t ↔
      ‖p‖ = 1 ∧ p.1 ≠ 0 ∧ normalize p.1 ∈ s \ u ∧ p.2 ∈ relativeSkeleton t := by
  simp only [mem_sdiff, mem_productStop, mem_relativeSkeleton]
  tauto

/-- Rescale the pair of a discarded direction and a skeletal point to the unit sphere. -/
theorem normalize_mem_productStop_sdiff_left {x : E} {y : F}
    (hx : x ∈ Metric.sphere 0 1 ∩ (s \ u)) (hy : y ∈ relativeSkeleton t) :
    normalize (x, y) ∈ productStop s t \ productStop u t := by
  have hx₀ := ne_zero_of_mem_unit_sphere ⟨x, hx.1⟩
  have h : (x, y) ≠ (0 : E × F) := fun e ↦ hx₀ (congrArg Prod.fst e)
  have hr := inv_pos.mpr (norm_pos_iff.mpr h)
  have hfst : (normalize (x, y)).1 = ‖(x, y)‖⁻¹ • x := by
    rw [NormedSpace.normalize, Prod.smul_fst]
  have hsnd : (normalize (x, y)).2 = ‖(x, y)‖⁻¹ • y := by
    rw [NormedSpace.normalize, Prod.smul_snd]
  rw [mem_productStop_sdiff_left, hfst, hsnd]
  refine ⟨norm_normalize h, ?_, ?_, ?_⟩
  · exact smul_ne_zero hr.ne' hx₀
  · rw [normalize_smul_of_pos hr,
      normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hx.1)]
    exact hx.2
  · exact (smul_mem_relativeSkeleton_iff hr y t).mpr hy

/-- The part lost when changing the first stop is a trivial family of second
relative skeleta over the lost unit directions. No nesting of the stops is required. -/
noncomputable def productStopSdiffLeftHomeomorph (s u : Set E) (t : Set F) :
    ↥(Metric.sphere 0 1 ∩ (s \ u)) × ↥(relativeSkeleton t) ≃ₜ
      ↥(productStop s t \ productStop u t) where
  toFun q := ⟨normalize (q.1.val, q.2.val),
    normalize_mem_productStop_sdiff_left q.1.property q.2.property⟩
  invFun p :=
    have h := mem_productStop_sdiff_left.mp p.property
    (⟨normalize p.val.1, mem_sphere_zero_iff_norm.mpr (norm_normalize h.2.1), h.2.2.1⟩,
      ⟨‖p.val.1‖⁻¹ • p.val.2,
        (smul_mem_relativeSkeleton_iff (inv_pos.mpr (norm_pos_iff.mpr h.2.1)) _ _).mpr h.2.2.2⟩)
  left_inv q := by
    have hx : ‖q.1.val‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.property.1
    have h : (q.1.val, q.2.val) ≠ (0 : E × F) := fun e ↦
      ne_zero_of_mem_unit_sphere ⟨_, q.1.property.1⟩ (congrArg Prod.fst e)
    have hr := inv_pos.mpr (norm_pos_iff.mpr h)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [NormedSpace.normalize, Prod.smul_fst]
      exact (normalize_smul_of_pos hr _).trans (normalize_eq_self_of_norm_eq_one hx)
    · simp only [NormedSpace.normalize, Prod.smul_fst, Prod.smul_snd]
      rw [norm_smul, Real.norm_of_nonneg hr.le, hx, mul_one, inv_smul_smul₀ hr.ne']
  right_inv p := by
    have h := mem_productStop_sdiff_left.mp p.property
    apply Subtype.ext
    -- Expose the two components returned by the inverse chart.
    change normalize (normalize p.val.1, ‖p.val.1‖⁻¹ • p.val.2) = p.val
    have hfirst : normalize p.val.1 = ‖p.val.1‖⁻¹ • p.val.1 := by
      rw [NormedSpace.normalize]
    rw [hfirst, ← Prod.smul_def]
    rw [normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr h.2.1)),
      normalize_eq_self_of_norm_eq_one h.1]
  continuous_toFun := by
    exact .subtype_mk (continuous_iff_continuousAt.mpr fun q ↦
      (Continuous.tendsto (by fun_prop) q).normalize fun e ↦
        ne_zero_of_mem_unit_sphere ⟨_, q.1.property.1⟩ (congrArg Prod.fst e)) _
  continuous_invFun := by
    have h (p : ↥(productStop s t \ productStop u t)) :=
      (mem_productStop_sdiff_left.mp p.property).2.1
    refine .prodMk (.subtype_mk (continuous_iff_continuousAt.mpr fun p ↦ ?_) _)
      (.subtype_mk (.smul (.inv₀ (by fun_prop) fun p ↦ norm_ne_zero_iff.mpr (h p))
        (by fun_prop)) _)
    exact (Continuous.tendsto (by fun_prop) p).normalize (h p)

/-- The forward chart normalizes the pair simultaneously. -/
@[simp] theorem coe_productStopSdiffLeftHomeomorph_apply
    (q : ↥(Metric.sphere 0 1 ∩ (s \ u)) × ↥(relativeSkeleton t)) :
    (productStopSdiffLeftHomeomorph s u t q : E × F) = normalize (q.1.val, q.2.val) := (rfl)

/-- The base coordinate is the first direction. -/
@[simp] theorem coe_productStopSdiffLeftHomeomorph_symm_apply_fst
    (p : ↥(productStop s t \ productStop u t)) :
    (((productStopSdiffLeftHomeomorph s u t).symm p).1 : E) = normalize p.val.1 := (rfl)

/-- The fibre coordinate records the second vector relative to the first radius. -/
@[simp] theorem coe_productStopSdiffLeftHomeomorph_symm_apply_snd
    (p : ↥(productStop s t \ productStop u t)) :
    (((productStopSdiffLeftHomeomorph s u t).symm p).2 : F) = ‖p.val.1‖⁻¹ • p.val.2 := (rfl)

end TauCeti.Radial

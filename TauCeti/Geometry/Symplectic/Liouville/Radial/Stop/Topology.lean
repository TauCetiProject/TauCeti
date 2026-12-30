/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Radial.Stop.Basic

/-!
# Closure and compactness for radial stops

Only unit directions contribute to a radial stop. Taking their closure before forming the
cone gives the closure of the relative skeleton. This also computes the closure of a product
stop, including both axial strata, without any compactness assumption on the unit spheres.
-/

public section

open NormedSpace Set

namespace TauCeti.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The relative skeleton is closed exactly when its stopped unit directions are closed. -/
theorem isClosed_relativeSkeleton_iff (s : Set E) :
    IsClosed (relativeSkeleton s) ↔ IsClosed (Metric.sphere 0 1 ∩ s) := by
  constructor
  · intro h
    rw [← sphere_inter_relativeSkeleton s]
    exact Metric.isClosed_sphere.inter h
  · intro h
    rw [← relativeSkeleton_sphere_inter s]
    exact isClosed_relativeSkeleton h

/-- A single stopped unit direction already makes the relative skeleton unbounded. -/
theorem isBounded_relativeSkeleton_iff (s : Set E) :
    Bornology.IsBounded (relativeSkeleton s) ↔ Metric.sphere 0 1 ∩ s = ∅ := by
  constructor
  · intro h
    obtain ⟨R, hR⟩ := h.exists_norm_le
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx, hs⟩
    have hn := mem_sphere_zero_iff_norm.mp hx
    obtain ⟨r, hr⟩ := exists_gt (max R 0)
    have hp := (le_max_right R 0).trans_lt hr
    have hb := hR (r • x) ((smul_mem_relativeSkeleton_iff hp x s).mpr
      ((mem_relativeSkeleton_iff_of_norm_eq_one hn).mpr hs))
    rw [norm_smul, Real.norm_of_nonneg hp.le, hn, mul_one] at hb
    exact hb.not_gt ((le_max_left R 0).trans_lt hr)
  · intro h
    rw [← relativeSkeleton_sphere_inter s, h, relativeSkeleton_empty]
    exact isCompact_singleton.isBounded

/-- Compactness detects the empty stop even in infinite dimension. -/
theorem isCompact_relativeSkeleton_iff (s : Set E) :
    IsCompact (relativeSkeleton s) ↔ Metric.sphere 0 1 ∩ s = ∅ := by
  refine ⟨fun h ↦ (isBounded_relativeSkeleton_iff s).mp h.isBounded, fun h ↦ ?_⟩
  rw [← relativeSkeleton_sphere_inter s, h, relativeSkeleton_empty]
  exact isCompact_singleton

/-- Closing the cone amounts to closing its unit section. -/
theorem closure_relativeSkeleton (s : Set E) :
    closure (relativeSkeleton s) = relativeSkeleton (closure (Metric.sphere 0 1 ∩ s)) := by
  refine Subset.antisymm (closure_minimal ?_ (isClosed_relativeSkeleton isClosed_closure)) ?_
  · exact (relativeSkeleton_sphere_inter s).symm.subset.trans (relativeSkeleton_mono subset_closure)
  intro x hx
  by_cases hz : x = 0
  · exact subset_closure (hz.symm ▸ zero_mem_relativeSkeleton s)
  have h : MapsTo (fun y : E ↦ ‖x‖ • y) (Metric.sphere 0 1 ∩ s) (relativeSkeleton s) := by
    rintro y ⟨hy, hs⟩
    exact (smul_mem_relativeSkeleton_iff (norm_pos_iff.mpr hz) y s).mpr
      ((mem_relativeSkeleton_iff_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hy)).mpr hs)
  have hm := h.closure (continuous_const.smul continuous_id)
    ((mem_relativeSkeleton.mp hx).resolve_left hz)
  simpa only [norm_smul_normalize] using hm

/-- Closing a radial product stop commutes with forming the product of the unit stops. -/
theorem closure_productStop (s : Set E) (t : Set F) :
    closure (productStop s t) =
      productStop (closure (Metric.sphere 0 1 ∩ s)) (closure (Metric.sphere 0 1 ∩ t)) := by
  have h : Metric.sphere 0 1 ∩ productStop s t = productStop s t :=
    inter_eq_self_of_subset_right (by rw [productStop_def]; exact inter_subset_left)
  have hc : closure (productStop s t) ⊆ Metric.sphere 0 1 :=
    closure_minimal (by rw [productStop_def]; exact inter_subset_left) Metric.isClosed_sphere
  rw [productStop_def (closure _) (closure _), ← closure_relativeSkeleton,
    ← closure_relativeSkeleton, ← closure_prod_eq, ← relativeSkeleton_productStop,
    closure_relativeSkeleton, h, sphere_inter_relativeSkeleton, inter_eq_self_of_subset_right hc]

end TauCeti.Radial

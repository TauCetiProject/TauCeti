/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.Radial.ProductStop

/-!
# The three strata of a radial product stop

On the unit section of the diagonal dilation action, either one factor vanishes or both
directions are defined. In the latter case the log ratio of the radii records the remaining
real coordinate. This gives the three terms of Ganatra–Pardon–Shende, *Sectorial descent
for wrapped Fukaya categories*, §1.2, (1.5), including for stops with no unit directions.
-/

public section

open NormedSpace hiding exp
open Set Real

namespace TauCeti.Radial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mixed direction with prescribed log ratio of the second radius to the first. -/
noncomputable def mixedDirection (p : E × F × ℝ) : E × F :=
  NormedSpace.normalize (p.1, exp p.2.2 • p.2.1)

/-- The two directions and the log ratio recover the parameters on the mixed stratum. -/
theorem mixedDirection_coordinates {x : E} {y : F} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (r : ℝ) :
    let p := mixedDirection (x, y, r)
    (NormedSpace.normalize p.1, NormedSpace.normalize p.2, log (‖p.2‖ / ‖p.1‖)) = (x, y, r) := by
  have h : (x, exp r • y) ≠ 0 := fun e ↦
    (norm_ne_zero_iff.mp (by simp [hx]) : x ≠ 0) (congrArg Prod.fst e)
  have ha := inv_pos.mpr (norm_pos_iff.mpr h)
  change (NormedSpace.normalize (‖(x, exp r • y)‖⁻¹ • x),
    NormedSpace.normalize (‖(x, exp r • y)‖⁻¹ • exp r • y), _) = _
  rw [normalize_smul_of_pos ha, normalize_smul_of_pos ha, normalize_smul_of_pos (exp_pos r),
    normalize_eq_self_of_norm_eq_one hx, normalize_eq_self_of_norm_eq_one hy]
  simp only [mixedDirection, NormedSpace.normalize, Prod.smul_fst, Prod.smul_snd,
    norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (exp_pos r).le,
    hx, hy, mul_one, mul_div_cancel_left₀ _ ha.ne', log_exp]

/-- Normalizing each nonzero component and recording its relative scale loses no
information on the unit section. -/
theorem mixedDirection_normalize {x : E} {y : F} (h : ‖(x, y)‖ = 1) :
    mixedDirection (NormedSpace.normalize x, NormedSpace.normalize y, log (‖y‖ / ‖x‖)) =
      (x, y) := by
  have hp := normalize_eq_self_of_norm_eq_one h
  by_cases hx : x = 0
  · subst x
    have hy : ‖y‖ = 1 := by simpa [Prod.norm_def, max_eq_right (norm_nonneg y)] using h
    simpa [mixedDirection, normalize_eq_self_of_norm_eq_one hy] using hp
  by_cases hy : y = 0
  · subst y
    have hu : ‖x‖ = 1 := by simpa [Prod.norm_def, max_eq_left (norm_nonneg x)] using h
    simpa [mixedDirection, normalize_eq_self_of_norm_eq_one hu] using hp
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  have he : exp (log (‖y‖ / ‖x‖)) • NormedSpace.normalize y = ‖x‖⁻¹ • y := by
    rw [exp_log (div_pos hy' hx'), div_eq_inv_mul, mul_smul, norm_smul_normalize]
  change NormedSpace.normalize (NormedSpace.normalize x, exp _ • NormedSpace.normalize y) = _
  rw [he]
  exact (normalize_smul_of_pos (inv_pos.mpr hx') (x, y)).trans hp

/-- A radial product stop consists of two axial stops and the mixed directions
parametrized by the two stopped unit directions and a real number. -/
theorem productStop_eq_union (s : Set E) (t : Set F) :
    productStop s t =
      (Metric.sphere 0 1 ∩ s) ×ˢ {0} ∪ {0} ×ˢ (Metric.sphere 0 1 ∩ t) ∪
        mixedDirection '' ((Metric.sphere 0 1 ∩ s) ×ˢ (Metric.sphere 0 1 ∩ t) ×ˢ univ) := by
  rw [← productStop_empty_right, ← productStop_empty_left]
  refine Subset.antisymm ?_ (union_subset (union_subset
    (productStop_mono Subset.rfl (empty_subset _))
    (productStop_mono (empty_subset _) Subset.rfl)) ?_)
  · rintro ⟨x, y⟩ hp
    obtain ⟨h, hs, ht⟩ := mem_productStop.mp hp
    by_cases hx : x = 0
    · exact .inl (.inr (mem_productStop.mpr ⟨h, mem_relativeSkeleton.mpr (.inl hx), ht⟩))
    by_cases hy : y = 0
    · exact .inl (.inl (mem_productStop.mpr ⟨h, hs, mem_relativeSkeleton.mpr (.inl hy)⟩))
    refine .inr ⟨_, ?_, mixedDirection_normalize h⟩
    exact ⟨⟨by simp [norm_normalize hx], (mem_relativeSkeleton.mp hs).resolve_left hx⟩,
      ⟨by simp [norm_normalize hy], (mem_relativeSkeleton.mp ht).resolve_left hy⟩, trivial⟩
  · rintro _ ⟨⟨x, y, r⟩, ⟨⟨hx, hs⟩, ⟨hy, ht⟩, -⟩, rfl⟩
    simp only [Metric.mem_sphere, dist_zero_right] at hx hy
    have hn : (x, exp r • y) ≠ 0 := fun e ↦
      (norm_ne_zero_iff.mp (by simp [hx]) : x ≠ 0) (congrArg Prod.fst e)
    have hm : (x, exp r • y) ∈ relativeSkeleton (productStop s t) := by
      rw [relativeSkeleton_productStop, mem_prod, smul_mem_relativeSkeleton_iff (exp_pos r),
        mem_relativeSkeleton_iff_of_norm_eq_one hx, mem_relativeSkeleton_iff_of_norm_eq_one hy]
      exact ⟨hs, ht⟩
    exact (mem_relativeSkeleton.mp hm).resolve_left hn

end TauCeti.Radial

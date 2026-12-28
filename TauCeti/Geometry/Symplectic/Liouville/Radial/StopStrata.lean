/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Normalize.Prod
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
    refine .inr ⟨_, ?_, (mixedDirection_normalize x y).trans
      (normalize_eq_self_of_norm_eq_one h)⟩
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
    rw [mixedDirection_def]
    exact (mem_relativeSkeleton.mp hm).resolve_left hn

end TauCeti.Radial

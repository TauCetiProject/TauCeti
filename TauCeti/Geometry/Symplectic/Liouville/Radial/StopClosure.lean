/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Symplectic.Liouville.Radial.StopStrata

/-!
# Axial limits of mixed radial directions

In the three-stratum description of a product stop, sending the logarithmic radius ratio
to either end of the real line forgets one direction. This determines exactly when the
mixed stratum is dense, even for sets of directions that are not closed.
-/

public section

open Filter Set Topology
open NormedSpace hiding exp

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At the negative end only the first direction survives. -/
theorem tendsto_prodDirection_atBot {x : E} (hx : x ≠ 0) (y : F) :
    Tendsto (fun r ↦ prodDirection (x, y, r)) atBot (𝓝 (NormedSpace.normalize x, 0)) := by
  have h : Tendsto (fun r ↦ (x, Real.exp r • y)) atBot (𝓝 (x, (0 : F))) := by
    simpa using (tendsto_const_nhds (x := x)).prodMk_nhds
      (Real.tendsto_exp_atBot.smul (tendsto_const_nhds (x := y)))
  simpa [prodDirection_def, NormedSpace.normalize, Prod.norm_def] using
    h.normalize (fun e ↦ hx (congrArg Prod.fst e))

/-- At the positive end rescale both factors before taking the limit. -/
theorem tendsto_prodDirection_atTop (x : E) {y : F} (hy : y ≠ 0) :
    Tendsto (fun r ↦ prodDirection (x, y, r)) atTop (𝓝 (0, NormedSpace.normalize y)) := by
  have h : Tendsto (fun r ↦ (Real.exp (-r) • x, y)) atTop (𝓝 ((0 : E), y)) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.smul
      (tendsto_const_nhds (x := x))).prodMk_nhds (tendsto_const_nhds (x := y))
  have he (r : ℝ) : prodDirection (x, y, r) = NormedSpace.normalize (Real.exp (-r) • x, y) := by
    rw [prodDirection_def, ← normalize_smul_of_pos (Real.exp_pos (-r)) (x, Real.exp r • y),
      Prod.smul_mk, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  simpa [he, NormedSpace.normalize, Prod.norm_def] using
    h.normalize (fun e ↦ hy (congrArg Prod.snd e))

namespace Radial

/-- Both axial strata are limits of mixed directions precisely when the two sets of
unit directions are either both inhabited or both empty. -/
theorem closure_image_prodDirection_eq_iff (s : Set E) (t : Set F) :
    closure (prodDirection '' ((Metric.sphere 0 1 ∩ s) ×ˢ (Metric.sphere 0 1 ∩ t) ×ˢ univ)) =
      closure (productStop s t) ↔
      ((Metric.sphere 0 1 ∩ s).Nonempty ↔ (Metric.sphere 0 1 ∩ t).Nonempty) := by
  rw [productStop_eq_union]
  constructor
  · intro h
    have hn := iff_of_eq (congrArg Set.Nonempty h)
    simp only [closure_nonempty_iff, image_nonempty, prod_nonempty_iff, union_nonempty,
      singleton_nonempty, univ_nonempty] at hn
    tauto
  · intro h
    refine Subset.antisymm (closure_mono subset_union_right)
      (closure_minimal (union_subset (union_subset ?_ ?_) subset_closure) isClosed_closure)
    · rintro ⟨x, z⟩ ⟨hx, (rfl : z = 0)⟩
      obtain ⟨y, hy⟩ := h.mp ⟨x, hx⟩
      have hn : ‖x‖ = 1 := by simpa using hx.1
      have hl := tendsto_prodDirection_atBot (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) y
      rw [normalize_eq_self_of_norm_eq_one hn] at hl
      exact mem_closure_of_tendsto hl (.of_forall fun r ↦ ⟨(x, y, r), ⟨hx, hy, trivial⟩, rfl⟩)
    · rintro ⟨z, y⟩ ⟨(rfl : z = 0), hy⟩
      obtain ⟨x, hx⟩ := h.mpr ⟨y, hy⟩
      have hn : ‖y‖ = 1 := by simpa using hy.1
      have hl := tendsto_prodDirection_atTop x (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
      rw [normalize_eq_self_of_norm_eq_one hn] at hl
      exact mem_closure_of_tendsto hl (.of_forall fun r ↦ ⟨(x, y, r), ⟨hx, hy, trivial⟩, rfl⟩)

end Radial
end TauCeti

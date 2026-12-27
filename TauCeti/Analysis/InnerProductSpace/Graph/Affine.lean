/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import TauCeti.LinearAlgebra.AffineSpace.AffineMap
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# Strict epigraphs of finite families of affine inequalities

A common increasing direction expresses finitely many strict affine constraints
as the region above a Lipschitz graph.
-/

public section

open scoped NNReal InnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}

/-- A nonempty finite family of strict affine inequalities with a common increasing
direction defines a strict epigraph over the perpendicular hyperplane. -/
theorem exists_lipschitz_strict_epigraph_of_affineMap {s : Finset ι} (hs : s.Nonempty)
    (f : ι → F →ᴬ[ℝ] ℝ) {ν : F}
    (hf : ∀ i ∈ s, 0 < (f i).contLinear ν) :
    ∃ (γ : F → ℝ) (G : ℝ≥0), LipschitzWith G γ ∧
      (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧
      ∀ z, (∀ i ∈ s, 0 < f i z) ↔ γ z < ⟪z, ν⟫_ℝ := by
  have hν : ν ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    intro h
    simpa [h] using hf i hi
  let g (i : ι) : F →ᴬ[ℝ] ℝ :=
    (innerSL ℝ ν).toContinuousAffineMap - (‖ν‖ ^ 2 / (f i).contLinear ν) • f i
  have hg (i : ι) (z : F) : g i z =
      ⟪z, ν⟫_ℝ - (‖ν‖ ^ 2 / (f i).contLinear ν) * f i z := by
    simp [g, real_inner_comm ν z]
  have hC (i : ι) : LipschitzWith ‖(g i).contLinear‖₊ (g i) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, ← vsub_eq_sub, ← (g i).contLinear_apply_vsub, vsub_eq_sub,
        dist_eq_norm x y]
      exact (g i).contLinear.le_opNorm (x - y)
  let C (i : ι) := ‖(g i).contLinear‖₊
  refine ⟨fun z ↦ s.sup' hs (fun i ↦ g i z), s.sup C,
    lipschitzWith_finset_sup'_apply hs (fun i _ ↦ hC i), ?_, ?_⟩
  · intro z t
    apply Finset.sup'_congr hs rfl
    intro i hi
    have hlin : (f i).contLinear ν ≠ 0 := (hf i hi).ne'
    have hmap : f i (z + t • ν) = t * (f i).contLinear ν + f i z :=
      ((f i).toAffineMap.map_add_smul z t ν).trans (add_comm _ _)
    simp only [hg, hmap, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  · intro z
    rw [Finset.sup'_lt_iff hs]
    refine forall₂_congr fun i hi ↦ ?_
    rw [hg, sub_lt_self_iff, mul_pos_iff_of_pos_left (div_pos (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hν)) (hf i hi))]

end TauCeti

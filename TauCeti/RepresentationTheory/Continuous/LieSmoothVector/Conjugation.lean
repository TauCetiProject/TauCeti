/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector

/-!
# Norm-smooth conjugation preserves smooth vectors

Smoothness of the actual conjugation family in the operator norm makes a
bounded operator preserve smooth vectors. The original representation need
not be continuous in the operator norm.
-/

public section

open Manifold
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {π : ContRepresentation ℝ G V}

/-- A norm-smooth conjugation orbit makes a bounded operator preserve smooth vectors. -/
theorem IsLieSmoothVector.map_of_contMDiff_conjugation {v : V}
    (hv : IsLieSmoothVector I π v) (B : V →L[ℝ] V)
    (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ fun g => π g * B * π g⁻¹) :
    IsLieSmoothVector I π (B v) := by
  rw [isLieSmoothVector_iff] at hv ⊢
  convert hB.clm_apply hv using 1
  funext g
  have hinv : π g⁻¹ (π g v) = v := by
    change (π g⁻¹ * π g) v = v
    rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  simp only [mul_apply_eq_comp, hinv]

end ContRepresentation

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Analysis.Normed.Algebra.Star

/-!
# Partial isometries in C⋆-rings

Every partial isometry in a C⋆-ring has norm at most `1` (`TauCeti.IsPartialIsometry.norm_le_one`),
and compressing an element within `η ≤ 1` of a partial isometry between star projections `p` and
`q` gives defects at most `3 * η` (`IsStarProjection.norm_compress_sub_le`). For quantitative polar
perturbation, see `TauCeti.Analysis.CStarAlgebra.PartialIsometry.Perturbation`.
-/

public section

namespace TauCeti

/-- Every partial isometry in a C⋆-ring has norm at most `1`. -/
theorem IsPartialIsometry.norm_le_one {E : Type*} [NonUnitalNormedRing E] [StarRing E]
    [CStarRing E] {v : E} (hv : IsPartialIsometry v) : ‖v‖ ≤ 1 := by
  have hle : ‖star v * v‖ ≤ 1 := hv.isStarProjection_star_mul_self.norm_le _
  rw [CStarRing.norm_star_mul_self] at hle
  nlinarith [norm_nonneg v]

end TauCeti

namespace IsStarProjection

/-- **Compressing an approximate partial isometry.** Let `p` be a star projection, `v⋆v = p` (so
`v` is a partial isometry), `vv⋆ = q` and `‖y - v‖ ≤ η ≤ 1`. Then the compression `q y p`
has `‖(q y p)⋆ (q y p) - p‖ ≤ 3 η` and `‖(q y p) (q y p)⋆ - q‖ ≤ 3 η`. -/
theorem norm_compress_sub_le {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
    {p q v y : A} (hp : IsStarProjection p) (hv₁ : star v * v = p) (hv₂ : v * star v = q)
    {η : ℝ} (hy : ‖y - v‖ ≤ η) (hη : η ≤ 1) :
    ‖star (q * y * p) * (q * y * p) - p‖ ≤ 3 * η ∧
      ‖q * y * p * star (q * y * p) - q‖ ≤ 3 * η := by
  have hv := TauCeti.IsPartialIsometry.of_star_mul_self_eq hp hv₁
  have hv₃ : v * star v * v = v := hv.mul_star_mul_self
  have hq : IsStarProjection q := hv₂ ▸ hv.isStarProjection_mul_star_self
  have hv1 : ‖v‖ ≤ 1 := hv.norm_le_one
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hy
  have hqv : q * v = v := by rw [← hv₂, hv₃]
  have hvp : v * p = v := by rw [← hv₁, ← mul_assoc, hv₃]
  set w := q * y * p
  have hwv : ‖w - v‖ ≤ η := by
    have he : q * (y - v) * p = w - v := by rw [mul_sub, sub_mul, hqv, hvp]
    rw [← he]
    exact (TauCeti.norm_mul_mul_le_of_norm_le_one (hq.norm_le q) (hp.norm_le p) (y - v)).trans hy
  have hw1 : ‖w‖ ≤ 1 + η := (norm_le_norm_add_norm_sub' w v).trans (add_le_add hv1 hwv)
  have hprod : ‖w - v‖ * ‖w‖ ≤ η * (1 + η) := mul_le_mul hwv hw1 (norm_nonneg _) hη0
  refine ⟨?_, ?_⟩
  · have h1 := TauCeti.norm_star_mul_sub_star_mul_le w w v v
    rw [hv₁] at h1
    nlinarith [norm_nonneg (w - v)]
  · have h2 := TauCeti.norm_mul_star_sub_mul_star_le w w v v
    rw [hv₂] at h2
    nlinarith [norm_nonneg (w - v)]

end IsStarProjection

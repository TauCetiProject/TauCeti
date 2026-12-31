/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Box
import TauCeti.Analysis.Convex.Gauge.Lipschitz
import TauCeti.Analysis.InnerProductSpace.Cube

/-!
# Radial parametrization by the open unit cube

The inscribed and circumscribed balls of the standard orthonormal cube give explicit
Lipschitz bounds for radial rescaling from `TauCeti.PDE.boxDomain 0 1` to a bounded
nonempty open set with a ball of star centres.
-/

public section

open Metric Set TauCeti.PDE
open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-- A nonempty open patch with a ball of star centres of positive radius `r` and outer radius
`R` is an ambient bi-Lipschitz image of the unit cube. The cube contains the open ball of
radius `1/2` about its centre and fits inside the closed ball of radius `√(card ι)/2`. -/
theorem IsOpen.exists_homeomorph_image_boxDomain_zero_one
    {Ω : Set (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι}
    {r R : ℝ≥0} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hr : 0 < r)
    (hstar : ∀ z ∈ ball p r, StarConvex ℝ z Ω) (hb : Ω ⊆ closedBall p R) :
    ∃ e : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι,
      e '' (boxDomain (0 : ι → ℝ) 1 : Set _) = Ω ∧ LipschitzWith (2 * R * (2 + R * r⁻¹)) e ∧
      LipschitzWith (r⁻¹ * (NNReal.sqrt (Fintype.card ι) / 2) *
        (2 + NNReal.sqrt (Fintype.card ι))) e.symm := by
  let c : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 : ℝ) / 2
  let Q := boxDomain (0 : ι → ℝ) 1
  let B := EuclideanSpace.basisFun ι ℝ
  have hcube : (Q : Set _) = B.cube c (1 / 2) := by
    ext x
    simp only [Q, SetLike.mem_coe, mem_boxDomain, B.mem_cube]
    norm_num [B, EuclideanSpace.basisFun_inner, c, mem_Ioo, abs_lt]
    exact forall_congr' fun i ↦ by constructor <;> intro h <;> constructor <;> linarith
  have hs : ∀ z ∈ ball c ((1 / 2 : ℝ≥0) : ℝ), StarConvex ℝ z (Q : Set _) := by
    rw [hcube]
    push_cast
    exact fun z hz ↦ (B.convex_cube _ _).starConvex (B.ball_subset_cube _ _ hz)
  have hQ : (Q : Set _) ⊆ closedBall c ((NNReal.sqrt (Fintype.card ι) / 2 : ℝ≥0) : ℝ) := by
    rw [hcube]
    simpa [div_eq_mul_inv] using B.cube_subset_closedBall c (1 / 2)
  obtain ⟨e, -, he, hf, hg⟩ := Q.isOpen.exists_homeomorph_image_eq_of_forall_starConvex
    hΩ (nonempty_boxDomain (by simp)) hne (by norm_num : (0 : ℝ≥0) < 1 / 2) hr hs hstar hQ hb
  exact ⟨e, he, by simpa using hf, by simpa using hg⟩

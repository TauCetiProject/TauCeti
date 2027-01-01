/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Retraction.NearestPoint
import Mathlib.Analysis.Convex.TotallyBounded
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Examples of smooth retractive embeddings

A smooth retractive embedding may have a retraction other than the nearest-point one. The parabola
`t ↦ (t, t²)` in the Euclidean plane has the first coordinate as a retraction, defined on the whole
plane. The derivative of the resulting projection at `(t, t²)` is `v ↦ v₀ (1, 2t)`. It fixes the
tangent vector `(1, 2t)`, but for `t ≠ 0` it is not the orthogonal projection onto the tangent line,
and the first coordinate is not a nearest-point retraction.

The domain of a smooth retractive embedding need not be compact either. The unit sphere of an
infinite-dimensional inner product space is a smooth retract of its punctured space, and it is not
compact, by Riesz's theorem. The unit sphere of `ℓ²` is an instance.

## Main results

* `TauCeti.parabolaRetractiveEmbedding`: the parabola with the first coordinate as retraction.
* `TauCeti.fderiv_projection_parabolaRetractiveEmbedding_apply`: the derivative of its projection.
* `TauCeti.fderiv_projection_parabolaRetractiveEmbedding_ne_starProjection`,
  `TauCeti.not_isNearestPoint_parabolaRetractiveEmbedding`: it is not the orthogonal projection onto
  the tangent line for `t ≠ 0`, and the retraction is not a nearest-point retraction.
* `TauCeti.not_compactSpace_unitSphere_l2`: the unit sphere of `ℓ²` is not compact.
-/

public section

noncomputable section

open Function Manifold Metric Module Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The parabola -/

/-- The parabola `t ↦ (t, t²)` in the Euclidean plane, with the first coordinate as retraction of
the whole plane. -/
def parabolaRetractiveEmbedding (n : ℕ∞ω) :
    SmoothRetractiveEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) n ℝ
      (EuclideanSpace ℝ (Fin 2)) :=
  .ofContMDiffOn (fun t ↦ !₂[t, t ^ 2])
    (contDiff_euclidean.2 fun i ↦ by
      fin_cases i
      · simpa using contDiff_fun_id
      · simpa using contDiff_id.pow 2).contMDiff
    ⊤ (subset_univ _) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.contMDiffOn fun t ↦ by simp

@[simp]
theorem parabolaRetractiveEmbedding_apply (n : ℕ∞ω) (t : ℝ) :
    parabolaRetractiveEmbedding n t = !₂[t, t ^ 2] :=
  congrFun SmoothRetractiveEmbedding.coe_ofContMDiffOn t

@[simp]
theorem nhd_parabolaRetractiveEmbedding (n : ℕ∞ω) : (parabolaRetractiveEmbedding n).nhd = ⊤ :=
  SmoothRetractiveEmbedding.nhd_ofContMDiffOn

@[simp]
theorem retract_parabolaRetractiveEmbedding (n : ℕ∞ω) (z : (parabolaRetractiveEmbedding n).nhd) :
    (parabolaRetractiveEmbedding n).retract z = (z : EuclideanSpace ℝ (Fin 2)) 0 :=
  SmoothRetractiveEmbedding.retract_ofContMDiffOn z

@[simp]
theorem projection_parabolaRetractiveEmbedding (n : ℕ∞ω) (z : EuclideanSpace ℝ (Fin 2)) :
    (parabolaRetractiveEmbedding n).projection z = !₂[z 0, z 0 ^ 2] :=
  SmoothRetractiveEmbedding.projection_ofContMDiffOn (Opens.mem_top z)

/-- The derivative at `(t, t²)` of the projection `z ↦ (z₀, z₀²)` onto the parabola is
`v ↦ v₀ (1, 2t)`. -/
theorem fderiv_projection_parabolaRetractiveEmbedding_apply (n : ℕ∞ω) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (parabolaRetractiveEmbedding n).projection (parabolaRetractiveEmbedding n t) v =
      v 0 • !₂[1, 2 * t] := by
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ∀ z, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p z := fun z ↦ p.hasFDerivAt
  have h : HasFDerivAt (parabolaRetractiveEmbedding n).projection
      (p.smulRight (!₂[1, 2 * t] : EuclideanSpace ℝ (Fin 2)))
      (parabolaRetractiveEmbedding n t) := by
    rw [funext (projection_parabolaRetractiveEmbedding n), ← hasFDerivWithinAt_univ,
      hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine (hp _).congr_fderiv ?_
      ext v
      simp [p]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine ((hp _).pow 2).congr_fderiv ?_
      ext v
      simp [p]
      ring
  rw [h.fderiv]
  simp [p]

/-- For `t ≠ 0` the derivative at `(t, t²)` of the projection `z ↦ (z₀, z₀²)` onto the parabola is
not the orthogonal projection onto the tangent line. -/
theorem fderiv_projection_parabolaRetractiveEmbedding_ne_starProjection (n : ℕ∞ω) {t : ℝ}
    (ht : t ≠ 0) :
    fderiv ℝ (parabolaRetractiveEmbedding n).projection (parabolaRetractiveEmbedding n t) ≠
      (ℝ ∙ (!₂[1, 2 * t] : EuclideanSpace ℝ (Fin 2))).starProjection := by
  intro h
  -- The projection kills `(0, 1)`, which is not orthogonal to the tangent line.
  have h1 := fderiv_projection_parabolaRetractiveEmbedding_apply n t !₂[0, 1]
  rw [h] at h1
  have h2 := (Submodule.starProjection_apply_eq_zero_iff _).1 (h1.trans (by simp))
  have h3 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 h2
  exact ht (by simpa [PiLp.inner_apply, Fin.sum_univ_two] using h3)

/-- The first coordinate is not a nearest-point retraction onto the parabola: it sends `(0, 5)` to
the origin, but `(2, 4)` is closer. -/
theorem not_isNearestPoint_parabolaRetractiveEmbedding (n : ℕ∞ω) :
    ¬ (parabolaRetractiveEmbedding n).IsNearestPoint := by
  intro h
  have h1 := SmoothRetractiveEmbedding.isNearestPoint_iff.1 h !₂[0, 5] (by simp) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  norm_num [Fin.sum_univ_two] at h2

/-! ### A noncompact sphere -/

/-- The unit sphere of `ℓ²` is not compact. -/
theorem not_compactSpace_unitSphere_l2 :
    ¬ CompactSpace (sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := fun h ↦ by
  have hfin : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := lp.not_finite
  have : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) := not_subsingleton_iff_nontrivial.1 fun _ ↦
    hfin inferInstance
  -- The closed unit ball is the convex hull of the sphere, so it would be compact as well.
  have hball := (isCompact_iff_compactSpace.2 h).totallyBounded.convexHull
  rw [convexHull_sphere_eq_closedBall] at hball
  exact hfin (.of_isCompact_closedBall₀ ℝ one_pos (hball.isCompact_of_isClosed isClosed_closedBall))

end TauCeti

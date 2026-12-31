/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Retraction.Sphere

/-!
# Examples of smooth retractive embeddings

A smooth retractive embedding may have a retraction other than the nearest-point one. The parabola
`t ↦ (t, t²)` in the Euclidean plane has the first coordinate as a retraction, defined on the whole
plane. The derivative of the resulting projection at `(t, t²)` is `v ↦ v₀ (1, 2t)`. It fixes the
tangent vector `(1, 2t)`, but for `t ≠ 0` it is not the orthogonal projection onto the tangent line,
and the first coordinate is not a nearest-point retraction.

The domain of a smooth retractive embedding need not be compact either. A nonempty Banach manifold
modelled on an infinite-dimensional space is not locally compact, so the unit sphere of an
infinite-dimensional inner product space, which is a smooth retract of its punctured space, is not
compact. The unit sphere of `ℓ²` is an instance.

## Main results

* `TauCeti.parabolaRetractiveEmbedding`: the parabola with the first coordinate as retraction.
* `TauCeti.fderiv_projection_parabolaRetractiveEmbedding_apply`: the derivative of its projection.
* `TauCeti.fderiv_projection_parabolaRetractiveEmbedding_ne_starProjection`,
  `TauCeti.not_isNearestPoint_parabolaRetractiveEmbedding`: it is not the orthogonal projection onto
  the tangent line for `t ≠ 0`, and the retraction is not a nearest-point retraction.
* `TauCeti.not_compactSpace_unitSphere`: the unit sphere of an infinite-dimensional inner product
  space is not compact.
* `TauCeti.not_compactSpace_unitSphere_l2`: the unit sphere of `ℓ²` is not compact.
-/

public section

noncomputable section

open Function Manifold Metric Module Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold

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
      · exact contDiff_id
      · exact contDiff_id.pow 2).contMDiff
    ⊤ (subset_univ _) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contMDiff.contMDiffOn fun _ ↦ rfl

@[simp]
theorem parabolaRetractiveEmbedding_apply (n : ℕ∞ω) (t : ℝ) :
    parabolaRetractiveEmbedding n t = !₂[t, t ^ 2] :=
  congrFun SmoothRetractiveEmbedding.coe_ofContMDiffOn t

@[simp]
theorem nhd_parabolaRetractiveEmbedding (n : ℕ∞ω) : (parabolaRetractiveEmbedding n).nhd = ⊤ :=
  SmoothRetractiveEmbedding.nhd_ofContMDiffOn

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
    · refine (hp _).congr_fderiv ?_
      ext v
      simp [p]
    · refine ((hp _).pow 2).congr_fderiv ?_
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

/-! ### Noncompact spheres -/

/-- The unit sphere of an infinite-dimensional real inner product space is not compact, being a
nonempty manifold modelled on an infinite-dimensional space. -/
theorem not_compactSpace_unitSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : ¬ FiniteDimensional ℝ E) : ¬ CompactSpace (sphere (0 : E) 1) := by
  intro hc
  have : Nontrivial E := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    exact hE inferInstance
  obtain ⟨v₀⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have : Nonempty (sphere (0 : E) 1) := ⟨v₀⟩
  have hfin : FiniteDimensional ℝ (ℝ ∙ (v₀ : E))ᗮ :=
    .of_locallyCompact_manifold (M := sphere (0 : E) 1) 𝓘(ℝ, (ℝ ∙ (v₀ : E))ᗮ)
  have hsup := Submodule.finite_sup (ℝ ∙ (v₀ : E)) (ℝ ∙ (v₀ : E))ᗮ
  rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection] at hsup
  exact hE (Module.finite_def.2 (Module.Finite.iff_fg.1 hsup))

/-- The unit sphere of `ℓ²` is not compact. -/
theorem not_compactSpace_unitSphere_l2 :
    ¬ CompactSpace (sphere (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  refine not_compactSpace_unitSphere fun h ↦ ?_
  have hb : Orthonormal ℝ fun i : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (1 : ℝ) := by
    classical
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    rw [lp.inner_single_left]
    simp [Pi.single_apply]
  have := hb.linearIndependent.finite
  exact not_finite ℕ

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Ayush Khaitan
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Embedding a space onto the hyperplane orthogonal to a vector

Let `E` be an inner product space of dimension `n + 1` and `v` a nonzero vector of `E`. Its
orthogonal hyperplane `(𝕜 ∙ v)ᗮ` has dimension `n`, so every space `W` of dimension `n` maps
isomorphically onto it. Composing with the inclusion and the orthogonal projection gives a
continuous linear map `L : W → E` with values orthogonal to `v` and a left inverse `P` of `L`
that kills `v`.

In dimension at least two, `(𝕜 ∙ v)ᗮ` contains a nonzero vector.

The orthogonal projection onto `(𝕜 ∙ v)ᗮ` takes values orthogonal to `v`, and for a unit vector
`e` every `z` is `⟪e, z⟫ e` plus its projection onto `(𝕜 ∙ e)ᗮ`.

In a real inner product space of dimension two, `(ℝ ∙ v)ᗮ` is a line, so its unit vectors are a
unit vector `w` orthogonal to `v` and its negative `-w`.

## Main results

* `LinearMap.range_eq_orthogonal_span_singleton_of_finrank_add_one`: the range of an injective
  codimension-one map is the hyperplane orthogonal to any nonzero normal vector.
* `TauCeti.exists_leftInverse_inner_eq_zero_of_finrank_eq`: maps `L : W → E` with values
  orthogonal to `v` and `P : E → W` with `P ∘ L = id` and `P v = 0`.
* `TauCeti.exists_ne_zero_mem_orthogonal_singleton`: a nonzero vector orthogonal to `v` when
  `2 ≤ finrank 𝕜 E`.
* `TauCeti.inner_starProjection_orthogonal_singleton_eq_zero`,
  `TauCeti.inner_starProjection_orthogonal_singleton_smul_eq_zero`: the projection onto
  `(𝕜 ∙ v)ᗮ`, or onto `(𝕜 ∙ c v)ᗮ` for `c ≠ 0`, is orthogonal to `v`.
* `TauCeti.inner_smul_add_starProjection_eq`: `⟪e, z⟫ e + P z = z` for a unit vector `e` and the
  projection `P` onto `(𝕜 ∙ e)ᗮ`.
* `TauCeti.orthogonal_span_singleton_inter_sphere_eq_pair`: in a real inner product space of
  dimension two, the unit vectors orthogonal to `v ≠ 0` are `w` and `-w`.
-/

public section

open Module
open scoped InnerProductSpace

/-- The range of an injective linear map of codimension one is the orthogonal complement of any
nonzero normal vector.
Adapted from Ayush Khaitan's Frankel endpoint construction in ColdingMinicozziTheory.
https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/8da69b450845 -/
theorem LinearMap.range_eq_orthogonal_span_singleton_of_finrank_add_one {𝕜 V W : Type*} [RCLike 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (L : V →ₗ[𝕜] W) (hL : Function.Injective L) (hdim : finrank 𝕜 V + 1 = finrank 𝕜 W)
    {ν : W} (hν : ν ≠ 0) (horth : ∀ v, ⟪L v, ν⟫_𝕜 = 0) :
    LinearMap.range L = (𝕜 ∙ ν)ᗮ := by
  have : FiniteDimensional 𝕜 W := .of_finrank_pos (by omega)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (horth v)
  · rw [LinearMap.finrank_range_of_inj hL]
    have h := Submodule.finrank_add_finrank_orthogonal (𝕜 ∙ ν)
    rw [finrank_span_singleton hν] at h
    omega

namespace TauCeti

variable {𝕜 W E : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [FiniteDimensional 𝕜 W] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If `E` has dimension `n + 1` and `W` has dimension `n`, then for every nonzero `v : E` there
are a continuous linear map `L : W → E` with values orthogonal to `v` and a left inverse
`P : E → W` of `L` with `P v = 0`: `L` is an isomorphism of `W` onto `(𝕜 ∙ v)ᗮ` followed by the
inclusion, and `P` is its inverse after the orthogonal projection. -/
theorem exists_leftInverse_inner_eq_zero_of_finrank_eq {n : ℕ} [Fact (finrank 𝕜 E = n + 1)]
    (hW : finrank 𝕜 W = n) {v : E} (hv : v ≠ 0) :
    ∃ (L : W →L[𝕜] E) (P : E →L[𝕜] W),
      (∀ w, P (L w) = w) ∧ P v = 0 ∧ ∀ w, ⟪L w, v⟫_𝕜 = 0 := by
  have : FiniteDimensional 𝕜 E := .of_fact_finrank_eq_succ n
  set K := (𝕜 ∙ v)ᗮ
  let A : W ≃L[𝕜] K := ContinuousLinearEquiv.ofFinrankEq
    (hW.trans (Submodule.finrank_orthogonal_span_singleton hv).symm)
  refine ⟨K.subtypeL ∘L (A : W →L[𝕜] K), (A.symm : K →L[𝕜] W) ∘L K.orthogonalProjectionOnto,
    fun w ↦ ?_, ?_, fun w ↦ ?_⟩
  · simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  · simp [K, Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]
  · exact Submodule.inner_left_of_mem_orthogonal (Submodule.mem_span_singleton_self v)
      (A w).property

/-- In dimension at least two, every vector `v` has a nonzero orthogonal vector. -/
theorem exists_ne_zero_mem_orthogonal_singleton (hE : 2 ≤ finrank 𝕜 E) (v : E) :
    ∃ w ∈ (𝕜 ∙ v)ᗮ, w ≠ 0 := by
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (by omega)
  refine Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ ?_
  have := Submodule.finrank_add_finrank_orthogonal (𝕜 ∙ v)
  rw [h, finrank_bot] at this
  have : finrank 𝕜 (𝕜 ∙ v) ≤ 1 := (finrank_span_le_card ({v} : Set E)).trans (by simp)
  omega

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

variable (𝕜)

/-- The orthogonal projection onto `(𝕜 ∙ v)ᗮ` is orthogonal to `v`. -/
theorem inner_starProjection_orthogonal_singleton_eq_zero (v z : E) :
    ⟪(𝕜 ∙ v)ᗮ.starProjection z, v⟫_𝕜 = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.1 (Submodule.starProjection_apply_mem _ z)

/-- For `c ≠ 0`, the orthogonal projection onto `(𝕜 ∙ c v)ᗮ` is orthogonal to `v`. -/
theorem inner_starProjection_orthogonal_singleton_smul_eq_zero {c : 𝕜} (hc : c ≠ 0) (v z : E) :
    ⟪(𝕜 ∙ (c • v))ᗮ.starProjection z, v⟫_𝕜 = 0 := by
  have h := inner_starProjection_orthogonal_singleton_eq_zero 𝕜 (c • v) z
  rw [inner_smul_right, mul_eq_zero] at h
  exact h.resolve_left hc

/-- For a unit vector `e`, every `z` is `⟪e, z⟫ e` plus its projection onto `(𝕜 ∙ e)ᗮ`. -/
theorem inner_smul_add_starProjection_eq {e : E} (he : ‖e‖ = 1) (z : E) :
    ⟪e, z⟫_𝕜 • e + (𝕜 ∙ e)ᗮ.starProjection z = z := by
  rw [← Submodule.starProjection_unit_singleton 𝕜 he,
    Submodule.starProjection_add_starProjection_orthogonal]

end Projection

section TwoDim

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a real inner product space of dimension two, the unit vectors orthogonal to a nonzero
vector `v` are `w` and `-w`, for any unit vector `w` orthogonal to `v`. -/
theorem orthogonal_span_singleton_inter_sphere_eq_pair [Fact (finrank ℝ E = 2)] {v w : E}
    (hv : v ≠ 0) (hw : ‖w‖ = 1) (hvw : ⟪v, w⟫_ℝ = 0) :
    ((ℝ ∙ v)ᗮ ∩ sphere (0 : E) 1 : Set E) = {w, -w} := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ one_ne_zero)
  ext u
  rw [mem_inter_iff, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
    mem_sphere_zero_iff_norm, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hvu, hu⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
      (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hv hw0 hvu hvw)
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs] at hu
    rcases (abs_eq zero_le_one).1 hu with rfl | rfl
    · exact .inl (one_smul ℝ w)
    · exact .inr (neg_one_smul ℝ w)
  · rintro (rfl | rfl)
    · exact ⟨hvw, hw⟩
    · exact ⟨by rw [inner_neg_right, hvw, neg_zero], by rw [norm_neg, hw]⟩

end TwoDim

end TauCeti

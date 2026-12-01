/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal projection onto a line and its orthogonal hyperplane

Let `E` be an inner product space of dimension `n + 1` and `v` a nonzero vector of `E`. Its
orthogonal hyperplane `(𝕜 ∙ v)ᗮ` has dimension `n`, so every space `W` of dimension `n` maps
isomorphically onto it. Composing with the inclusion and the orthogonal projection gives a
continuous linear map `L : W → E` with values orthogonal to `v` and a left inverse `P` of `L`
that kills `v`.

In dimension at least two, `(𝕜 ∙ v)ᗮ` contains a nonzero vector.

The orthogonal projection onto `(𝕜 ∙ v)ᗮ` takes values orthogonal to `v`, and for a unit vector
`e` every `z` is `⟪e, z⟫ e` plus its projection onto `(𝕜 ∙ e)ᗮ`.

For the projection `P` onto the line `𝕜 ∙ φ`, the identity
`‖φ‖² ⟪P Ξ, P Ξ'⟫ = ⟪Ξ, φ⟫ ⟪φ, Ξ'⟫` factors the projected pairing. If the projected pairing is
nonzero, dividing gives a formula for `‖φ‖²`.

## Main results

* `TauCeti.exists_leftInverse_inner_eq_zero_of_finrank_eq`: maps `L : W → E` with values
  orthogonal to `v` and `P : E → W` with `P ∘ L = id` and `P v = 0`.
* `TauCeti.exists_ne_zero_mem_orthogonal_singleton`: a nonzero vector orthogonal to `v` when
  `2 ≤ finrank 𝕜 E`.
* `TauCeti.inner_starProjection_orthogonal_singleton_eq_zero`,
  `TauCeti.inner_starProjection_orthogonal_singleton_smul_eq_zero`: the projection onto
  `(𝕜 ∙ v)ᗮ`, or onto `(𝕜 ∙ c v)ᗮ` for `c ≠ 0`, is orthogonal to `v`.
* `TauCeti.inner_smul_add_starProjection_eq`: `⟪e, z⟫ e + P z = z` for a unit vector `e` and the
  projection `P` onto `(𝕜 ∙ e)ᗮ`.
* `TauCeti.norm_sq_mul_inner_starProjection_singleton`: the factorization for the line projection.
* `TauCeti.inner_mul_inner_div_inner_starProjection_singleton`: the squared norm as a quotient
  of pairings.
-/

public section

open Module
open scoped InnerProductSpace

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

/-- Pairing two vectors projected onto the line spanned by `φ`, then scaling by the
squared norm of `φ`, factors as the product of their pairings with `φ`. -/
theorem norm_sq_mul_inner_starProjection_singleton (φ Ξ Ξ' : E) :
    (‖φ‖ : 𝕜) ^ 2 * ⟪(𝕜 ∙ φ).starProjection Ξ, (𝕜 ∙ φ).starProjection Ξ'⟫_𝕜 =
      ⟪Ξ, φ⟫_𝕜 * ⟪φ, Ξ'⟫_𝕜 := by
  rw [← inner_smul_right, ← RCLike.ofReal_pow, Submodule.smul_starProjection_singleton,
    inner_smul_right, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self φ), mul_comm]

/-- The squared norm of the spanning vector is the product of the two original pairings
divided by the nonzero projected pairing. -/
theorem inner_mul_inner_div_inner_starProjection_singleton {φ Ξ Ξ' : E}
    (h : ⟪(𝕜 ∙ φ).starProjection Ξ, (𝕜 ∙ φ).starProjection Ξ'⟫_𝕜 ≠ 0) :
    ⟪Ξ, φ⟫_𝕜 * ⟪φ, Ξ'⟫_𝕜 / ⟪(𝕜 ∙ φ).starProjection Ξ, (𝕜 ∙ φ).starProjection Ξ'⟫_𝕜 =
      (‖φ‖ : 𝕜) ^ 2 := by
  rw [← norm_sq_mul_inner_starProjection_singleton (𝕜 := 𝕜) φ Ξ Ξ',
    mul_div_cancel_right₀ _ h]

end TauCeti

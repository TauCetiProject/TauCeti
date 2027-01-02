/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Ayush Khaitan
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Dimension

/-!
# The hyperplane orthogonal to a vector, and projections onto lines

Let `E` be an inner product space of dimension `n + 1` and `v` a nonzero vector of `E`. Its
orthogonal hyperplane `(𝕜 ∙ v)ᗮ` has dimension `n`, so every space `W` of dimension `n` maps
isomorphically onto it. Composing with the inclusion and the orthogonal projection gives a
continuous linear map `L : W → E` with values orthogonal to `v` and a left inverse `P` of `L`
that kills `v`.

In dimension at least two, `(𝕜 ∙ v)ᗮ` contains a nonzero vector, and in rank at least two,
possibly infinite, it contains a unit vector. Since `(𝕜 ∙ e)ᗮ` has dimension one less than `E`, an
alternating map in `dim E` arguments vanishes on families of vectors in it, so on a family whose
vectors but one are orthogonal to a unit vector `e` it only sees the component of the remaining
vector along `e`.

In a seminormed inner product space, the explicit formula `z - (⟪ν, z⟫ / ‖ν‖²) ν` is orthogonal to
`ν` and does not increase norms, and neither does the explicit line-projection formula
`(⟪ν, z⟫ / ‖ν‖²) ν`. When `‖ν‖ ≠ 0` these are the projections onto `(𝕜 ∙ ν)ᗮ` and onto the line
`𝕜 ∙ ν`; in a normed space they are `z - (𝕜 ∙ ν).starProjection z` and
`(𝕜 ∙ ν).starProjection z`, and a linear map `ℓ` takes the projection of `a` onto the line
`𝕜 ∙ ν` to `⟪ν, a⟫ • ℓ (ν / ‖ν‖²)`.

The orthogonal projection onto `(𝕜 ∙ v)ᗮ` takes values orthogonal to `v`, and for a unit vector
`e` every `z` is `⟪e, z⟫ e` plus its projection onto `(𝕜 ∙ e)ᗮ`.

In a real inner product space of dimension two, `(ℝ ∙ v)ᗮ` is a line, so its unit vectors are a
unit vector `w` orthogonal to `v` and its negative `-w`.

## Main results

* `Submodule.notMem_orthogonal_span_singleton_self`: a nonzero vector is not orthogonal to itself.
* `AlternatingMap.map_update_eq_inner_smul_map_update`: an alternating map in at least `dim E`
  arguments, on a family whose vectors but the `i`-th are orthogonal to a unit vector `e`, only
  sees the component along `e` of the `i`-th vector.
* `TauCeti.disjoint_orthogonal_span_singleton_of_inner_ne_zero`: the integer line through a
  vector pairing nontrivially with the normal is disjoint from the hyperplane.
* `TauCeti.disjoint_inf_orthogonal_span_singleton_of_inner_ne_zero`: the same line is disjoint
  from the perpendicular section of any additive subgroup.
* `LinearMap.range_eq_orthogonal_span_singleton_of_finrank_add_one`: the range of an injective
  codimension-one map is the hyperplane orthogonal to any nonzero normal vector.
* `TauCeti.exists_leftInverse_inner_eq_zero_of_finrank_eq`: maps `L : W → E` with values
  orthogonal to `v` and `P : E → W` with `P ∘ L = id` and `P v = 0`.
* `TauCeti.exists_ne_zero_mem_orthogonal_singleton`: a nonzero vector orthogonal to `v` when
  `2 ≤ finrank 𝕜 E`.
* `TauCeti.exists_ne_zero_mem_orthogonal_pair`: a nonzero vector orthogonal to `v` and `w` when
  `3 ≤ finrank 𝕜 E`.
* `TauCeti.exists_norm_eq_one_inner_eq_zero_of_one_lt_rank`,
  `TauCeti.exists_norm_eq_one_mem_orthogonal_singleton`: in rank at least two, possibly infinite,
  every vector has an orthogonal unit vector.
* `TauCeti.inner_sub_div_norm_sq_smul_self_eq_zero`, `TauCeti.norm_sub_div_norm_sq_smul_self_le`:
  the explicit formula `z - (⟪ν, z⟫ / ‖ν‖²) ν` is orthogonal to `ν` and does not increase norms,
  in a seminormed inner product space.
* `TauCeti.norm_inner_div_norm_sq_smul_self_le`: the explicit line-projection formula
  `(⟪ν, z⟫ / ‖ν‖²) ν` does not increase norms, in a seminormed inner product space.
* `TauCeti.apply_starProjection_singleton`: a linear map `ℓ` at the projection onto the line
  `𝕜 ∙ ν` is `⟪ν, a⟫ • ℓ (ν / ‖ν‖²)`.
* `TauCeti.inner_mul_inner_eq_inner_self_mul_inner_starProjection`: the pairing of two
  projections onto a line, multiplied by the squared norm of its spanning vector, equals the
  product of the two pairings with that vector.
* `TauCeti.starProjection_singleton_self`: the projection onto the line `𝕜 ∙ x` fixes `x`.
* `TauCeti.norm_sq_eq_norm_sq_orthogonalProjectionOnto_orthogonal_singleton_add`: Pythagoras for
  the projections onto the hyperplane `(𝕜 ∙ w)ᗮ` and onto the line `𝕜 ∙ w`,
  `‖v‖² = ‖P v‖² + ‖⟪w, v⟫‖² / ‖w‖²`.
* `TauCeti.inner_starProjection_orthogonal_singleton_eq_zero`,
  `TauCeti.inner_starProjection_orthogonal_singleton_smul_eq_zero`: the projection onto
  `(𝕜 ∙ v)ᗮ`, or onto `(𝕜 ∙ c v)ᗮ` for `c ≠ 0`, is orthogonal to `v`.
* `TauCeti.inner_smul_add_starProjection_eq`: `⟪e, z⟫ e + P z = z` for a unit vector `e` and the
  projection `P` onto `(𝕜 ∙ e)ᗮ`.
* `TauCeti.inner_smul_add_smul_eq_and_norm_sq_eq`: for orthonormal `η` and `ζ`, `b ζ + a η` has
  inner product `a` with `η` and squared norm `b² + a²`.
* `TauCeti.inner_eq_and_norm_eq_sqrt_smul_add_smul`: for orthonormal `η` and `ζ`, every `x` has
  the inner product with `η` and the norm of `√(‖x‖² - ⟪η, x⟫²) ζ + ⟪η, x⟫ η`.
* `TauCeti.sq_norm_sub_sq_inner_div_norm_le`: in dimension `n`, the component of `e` orthogonal to
  `x ≠ 0` has squared norm at most `(n - 1) ‖e‖²`.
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

/-- A nonzero vector does not lie in the hyperplane orthogonal to it. -/
theorem Submodule.notMem_orthogonal_span_singleton_self {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {v : E} (hv : v ≠ 0) : v ∉ (𝕜 ∙ v)ᗮ :=
  fun h ↦ hv (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h))

/-- **Alternating maps on a family orthogonal to a unit vector.** Let `f` be an alternating map
in at least `dim E` arguments and `e` a unit vector. If the vectors `v j`, `j ≠ i`, are orthogonal
to `e`, then replacing `v i` by `w` gives `⟪e, w⟫` times the value obtained by replacing `v i` by
`e`: only the component of `w` along `e` matters. -/
theorem AlternatingMap.map_update_eq_inner_smul_map_update {𝕜 E N ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [AddCommGroup N]
    [Module 𝕜 N] [Fintype ι] [DecidableEq ι] (f : E [⋀^ι]→ₗ[𝕜] N)
    (hι : finrank 𝕜 E ≤ Fintype.card ι) {e : E} (he : ‖e‖ = 1) {v : ι → E} {i : ι}
    (hv : ∀ j ≠ i, ⟪e, v j⟫_𝕜 = 0) (w : E) :
    f (Function.update v i w) = ⟪e, w⟫_𝕜 • f (Function.update v i e) := by
  -- The tangential part `w - ⟪e, w⟫ e` and the `v j`, `j ≠ i`, lie in the hyperplane `e^⊥`, of
  -- dimension one less than the space, so these vectors are linearly dependent.
  have hT : f (Function.update v i (w - ⟪e, w⟫_𝕜 • e)) = 0 := by
    refine f.map_linearDependent _ fun hli ↦ ?_
    have hmem (j : ι) : Function.update v i (w - ⟪e, w⟫_𝕜 • e) j ∈ (𝕜 ∙ e)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, inner_sub_right, inner_smul_right,
          inner_self_eq_one_of_norm_eq_one he, mul_one, sub_self]
      · rw [Function.update_of_ne hj, hv j hj]
    have hK := (LinearIndependent.of_comp (𝕜 ∙ e)ᗮ.subtype (v := fun j ↦
      (⟨_, hmem j⟩ : (𝕜 ∙ e)ᗮ)) hli).fintype_card_le_finrank
    have hsum := Submodule.finrank_add_finrank_orthogonal (𝕜 ∙ e)
    rw [finrank_span_singleton (norm_ne_zero_iff.1 (he.trans_ne one_ne_zero))] at hsum
    omega
  conv_lhs => rw [show w = ⟪e, w⟫_𝕜 • e + (w - ⟪e, w⟫_𝕜 • e) by abel]
  rw [f.map_update_add, f.map_update_smul, hT, add_zero]

namespace TauCeti

open Submodule in
/-- The integer line through a vector with nonzero pairing meets the perpendicular hyperplane
only at zero. -/
theorem disjoint_orthogonal_span_singleton_of_inner_ne_zero {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {w z : E}
    (h : ⟪w, z⟫_𝕜 ≠ 0) :
    Disjoint ((𝕜 ∙ w)ᗮ.restrictScalars ℤ) (ℤ ∙ z) := by
  apply Disjoint.mono_right (span_le_restrictScalars ℤ 𝕜 {z})
  rw [disjoint_restrictScalars_iff]
  exact disjoint_span_singleton_of_notMem fun hz ↦
    h (mem_orthogonal_singleton_iff_inner_right.mp hz)

/-- If `z` pairs nontrivially with `w`, its integer span is disjoint from the section of
any additive subgroup perpendicular to `w`. -/
theorem disjoint_inf_orthogonal_span_singleton_of_inner_ne_zero {𝕜 E : Type*}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {L : Submodule ℤ E} {w z : E}
    (h : ⟪w, z⟫_𝕜 ≠ 0) :
    Disjoint (L ⊓ (𝕜 ∙ w)ᗮ.restrictScalars ℤ) (ℤ ∙ z) :=
  (disjoint_orthogonal_span_singleton_of_inner_ne_zero h).mono_left inf_le_right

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

/-- In dimension at least three, any two vectors `v` and `w` have a common nonzero orthogonal
vector. -/
theorem exists_ne_zero_mem_orthogonal_pair (hE : 3 ≤ finrank 𝕜 E) (v w : E) :
    ∃ u ∈ (Submodule.span 𝕜 {v, w})ᗮ, u ≠ 0 := by
  classical
  have : finrank 𝕜 (Submodule.span 𝕜 {v, w}) ≤ 2 :=
    (finrank_span_le_card ({v, w} : Set E)).trans (by
      simpa using Finset.card_le_two (a := v) (b := w))
  obtain ⟨u, hu, hun⟩ := Submodule.exists_mem_orthogonal_inf_norm_eq_of_finrank_add_lt
    (Submodule.span 𝕜 {v, w}) ⊥ (by rw [finrank_bot]; omega) zero_le_one
  exact ⟨u, hu.1, by rintro rfl; simp at hun⟩

/-- In rank at least two, possibly infinite, every vector has an orthogonal unit vector: the
orthogonal complement of the line `𝕜 ∙ v` is not trivial, since the line is not the whole space. -/
theorem exists_norm_eq_one_inner_eq_zero_of_one_lt_rank (hE : 1 < Module.rank 𝕜 E) (v : E) :
    ∃ e : E, ‖e‖ = 1 ∧ ⟪v, e⟫_𝕜 = 0 := by
  obtain ⟨e, he, he₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := (𝕜 ∙ v)ᗮ) fun h ↦ by
    rw [Submodule.orthogonal_eq_bot_iff] at h
    have := rank_span_le (R := 𝕜) ({v} : Set E)
    rw [h, rank_top, Cardinal.mk_singleton] at this
    exact hE.not_ge this
  exact ⟨(‖e‖⁻¹ : 𝕜) • e, norm_smul_inv_norm he₀, by
    rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 he, mul_zero]⟩

/-- In dimension at least two, the orthogonal complement of any vector contains a unit vector. -/
theorem exists_norm_eq_one_mem_orthogonal_singleton (e : E) (hE : 2 ≤ Module.finrank 𝕜 E) :
    ∃ w : (𝕜 ∙ e)ᗮ, ‖(w : E)‖ = 1 := by
  obtain ⟨w, hw, horth⟩ :=
    exists_norm_eq_one_inner_eq_zero_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank hE) e
  exact ⟨⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.2 horth⟩, hw⟩

section Seminormed

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The explicit formula `z - (⟪ν, z⟫ / ‖ν‖²) ν` is orthogonal to `ν`. When `‖ν‖ ≠ 0` it is the
projection onto the subspace orthogonal to `ν`, and in a normed space it is
`z - (𝕜 ∙ ν).starProjection z`, by `Submodule.starProjection_singleton`. -/
@[simp]
theorem inner_sub_div_norm_sq_smul_self_eq_zero (z ν : E) :
    ⟪z - (⟪ν, z⟫_𝕜 / (‖ν‖ : 𝕜) ^ 2) • ν, ν⟫_𝕜 = 0 := by
  rcases eq_or_ne ‖ν‖ 0 with hν | hν
  · exact inner_eq_zero_of_right _ hν
  rw [inner_eq_zero_symm]
  simp [inner_sub_right, inner_smul_right, hν]

/-- The explicit formula `z - (⟪ν, z⟫ / ‖ν‖²) ν` for the projection onto the subspace orthogonal
to `ν` does not increase norms. -/
theorem norm_sub_div_norm_sq_smul_self_le (z ν : E) :
    ‖z - (⟪ν, z⟫_𝕜 / (‖ν‖ : 𝕜) ^ 2) • ν‖ ≤ ‖z‖ := by
  set a := ⟪ν, z⟫_𝕜 / (‖ν‖ : 𝕜) ^ 2
  -- Pythagoras for `z = (z - a • ν) + a • ν`, whose two summands are orthogonal.
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (z - a • ν) (a • ν)
    (by simp only [inner_smul_right, a, inner_sub_div_norm_sq_smul_self_eq_zero, mul_zero])
  rw [sub_add_cancel] at h
  rw [mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _), h]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- The explicit line-projection formula `(⟪ν, z⟫ / ‖ν‖²) ν` does not increase norms. When
`‖ν‖ ≠ 0` it is the projection onto the line spanned by `ν`, and in a normed space it is
`(𝕜 ∙ ν).starProjection z`, by `Submodule.starProjection_singleton`. -/
theorem norm_inner_div_norm_sq_smul_self_le (z ν : E) : ‖(⟪ν, z⟫_𝕜 / (‖ν‖ : 𝕜) ^ 2) • ν‖ ≤ ‖z‖ := by
  rcases eq_or_ne ‖ν‖ 0 with hν | hν
  · simp [hν]
  -- `‖(⟪ν, z⟫ / ‖ν‖²) ν‖ = ‖⟪ν, z⟫‖ / ‖ν‖`, and Cauchy–Schwarz bounds `‖⟪ν, z⟫‖` by `‖ν‖ ‖z‖`.
  rw [norm_smul, norm_div, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hν, div_le_iff₀ (lt_of_le_of_ne (norm_nonneg ν) hν.symm), mul_comm]
  exact norm_inner_le_norm ν z

/-- Orthogonal decomposition of `‖w - β • z‖ ^ 2` about the optimal scalar
`β₀ = ⟪z, w⟫_𝕜 / ‖z‖²`:
`‖w - β • z‖ ^ 2 = (‖w‖ ^ 2 - ‖⟪z, w⟫_𝕜‖ ^ 2 / ‖z‖ ^ 2) + ‖β - ⟪z, w⟫_𝕜 / ‖z‖²‖ ^ 2 * ‖z‖ ^ 2`
for all `z`, `w`, and `β` (including `‖z‖ = 0`, with `0 / 0 = 0`). -/
theorem norm_sub_smul_sq_eq_add (z w : E) (β : 𝕜) :
    ‖w - β • z‖ ^ 2 =
      (‖w‖ ^ 2 - ‖⟪z, w⟫_𝕜‖ ^ 2 / ‖z‖ ^ 2) +
        ‖β - ⟪z, w⟫_𝕜 / (‖z‖ : 𝕜) ^ 2‖ ^ 2 * ‖z‖ ^ 2 := by
  set β₀ : 𝕜 := ⟪z, w⟫_𝕜 / (‖z‖ : 𝕜) ^ 2
  have horth : ∀ c : 𝕜, ⟪w - β₀ • z, c • z⟫_𝕜 = 0 := fun c ↦ by
    have h0 : ⟪w - β₀ • z, z⟫_𝕜 = 0 := inner_sub_div_norm_sq_smul_self_eq_zero (𝕜 := 𝕜) w z
    rw [inner_smul_right, h0, mul_zero]
  have hw := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
    (w - β₀ • z) (β₀ • z) (horth β₀)
  rw [sub_add_cancel] at hw
  have hβ₀ : ‖β₀ • z‖ ^ 2 = ‖⟪z, w⟫_𝕜‖ ^ 2 / ‖z‖ ^ 2 := by
    simp only [β₀, norm_smul, norm_div, norm_pow, RCLike.norm_ofReal, abs_norm]
    rcases eq_or_ne ‖z‖ 0 with hz | hz
    · simp [hz]
    · field_simp
  have hdiff := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
    (w - β₀ • z) ((β₀ - β) • z) (horth (β₀ - β))
  rw [show w - β₀ • z + (β₀ - β) • z = w - β • z by module] at hdiff
  have hterm : ‖(β₀ - β) • z‖ ^ 2 = ‖β - β₀‖ ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_sub_rev]
  simp only [← sq] at hw hdiff
  linarith

/-- Least squared error when approximating `w` by scalar multiples of `z`, attained at
`⟪z, w⟫_𝕜 / (‖z‖ : 𝕜) ^ 2`, even if `‖z‖ = 0`. -/
theorem isLeast_range_norm_sub_smul_sq (z w : E) :
    IsLeast (Set.range fun β : 𝕜 ↦ ‖w - β • z‖ ^ 2)
      (‖w‖ ^ 2 - ‖⟪z, w⟫_𝕜‖ ^ 2 / ‖z‖ ^ 2) := by
  refine ⟨⟨⟪z, w⟫_𝕜 / (‖z‖ : 𝕜) ^ 2, by
    change ‖w - (⟪z, w⟫_𝕜 / (‖z‖ : 𝕜) ^ 2) • z‖ ^ 2 = _
    rw [norm_sub_smul_sq_eq_add]; simp⟩, fun _ ⟨β, hβ⟩ ↦ ?_⟩
  rw [← hβ]; dsimp only; rw [norm_sub_smul_sq_eq_add]
  exact le_add_of_nonneg_right (by positivity)

end Seminormed

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A linear map at the projection of `a` onto the line `𝕜 ∙ ν` is
`⟪ν, a⟫ • ℓ (ν / ‖ν‖²)`. -/
theorem apply_starProjection_singleton {M F : Type*} [AddCommMonoid M] [Module 𝕜 M]
    [FunLike F E M] [LinearMapClass F 𝕜 E M] (ℓ : F) (ν a : E) :
    ℓ ((𝕜 ∙ ν).starProjection a) = ⟪ν, a⟫_𝕜 • ℓ (((‖ν‖ : 𝕜) ^ 2)⁻¹ • ν) := by
  rw [Submodule.starProjection_singleton, RCLike.ofReal_pow, div_eq_mul_inv, ← smul_smul, map_smul]

/-- The pairing of two projections onto the span of `v`, multiplied by `⟪v, v⟫`, is the
product of the corresponding pairings with `v`. -/
theorem inner_mul_inner_eq_inner_self_mul_inner_starProjection (v x y : E) :
    ⟪x, v⟫_𝕜 * ⟪v, y⟫_𝕜 =
      ⟪v, v⟫_𝕜 * ⟪(𝕜 ∙ v).starProjection x, (𝕜 ∙ v).starProjection y⟫_𝕜 := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : (↑‖v‖ : 𝕜) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hv
  simp only [Submodule.starProjection_singleton, inner_smul_left, inner_smul_right,
    map_div₀, RCLike.conj_ofReal, inner_conj_symm, inner_self_eq_norm_sq_to_K]
  push_cast
  field_simp

/-- The orthogonal projection onto the line `𝕜 ∙ x` fixes `x`. With `map_smul` it fixes every
multiple `r • x`. -/
@[simp]
theorem starProjection_singleton_self (x : E) : (𝕜 ∙ x).starProjection x = x :=
  Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self x)

/-- **Pythagoras along a line.** The squared norm of `v` is the squared norm of its projection
onto the hyperplane `(𝕜 ∙ w)ᗮ` plus `‖⟪w, v⟫‖² / ‖w‖²`, the squared norm of its projection onto
the line `𝕜 ∙ w`. For `w = 0` both sides are `‖v‖²`. -/
theorem norm_sq_eq_norm_sq_orthogonalProjectionOnto_orthogonal_singleton_add (w v : E) :
    ‖v‖ ^ 2 = ‖(𝕜 ∙ w)ᗮ.orthogonalProjectionOnto v‖ ^ 2 + ‖⟪w, v⟫_𝕜‖ ^ 2 / ‖w‖ ^ 2 := by
  have hline : ‖(𝕜 ∙ w).orthogonalProjectionOnto v‖ = ‖⟪w, v⟫_𝕜‖ / ‖w‖ := by
    simpa only [Submodule.starProjection_apply, Submodule.norm_coe] using
      Submodule.norm_starProjection_singleton (𝕜 := 𝕜) w v
  rw [Submodule.norm_sq_eq_add_norm_sq_projection v (𝕜 ∙ w), hline, div_pow]
  exact add_comm _ _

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

section Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For orthonormal `η` and `ζ`, the vector `b ζ + a η` has inner product `a` with `η` and squared
norm `b² + a²`. -/
theorem inner_smul_add_smul_eq_and_norm_sq_eq {η ζ : E} (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (hηζ : ⟪η, ζ⟫_ℝ = 0) (a b : ℝ) :
    ⟪η, b • ζ + a • η⟫_ℝ = a ∧ ‖b • ζ + a • η‖ ^ 2 = b ^ 2 + a ^ 2 := by
  constructor
  · rw [inner_add_right, inner_smul_right, inner_smul_right, hηζ, real_inner_self_eq_norm_sq, hη]
    ring
  · rw [norm_smul_add_smul_sq_real_inner, real_inner_comm, hηζ, hζ, hη]
    ring

/-- For orthonormal `η` and `ζ`, every vector `x` has the same inner product with `η` and the same
norm as the vector `√(‖x‖² - ⟪η, x⟫²) ζ + ⟪η, x⟫ η` of the plane spanned by `η` and `ζ`. -/
theorem inner_eq_and_norm_eq_sqrt_smul_add_smul {η ζ : E} (hη : ‖η‖ = 1) (hζ : ‖ζ‖ = 1)
    (hηζ : ⟪η, ζ⟫_ℝ = 0) (x : E) :
    ⟪η, x⟫_ℝ = ⟪η, √(‖x‖ ^ 2 - ⟪η, x⟫_ℝ ^ 2) • ζ + ⟪η, x⟫_ℝ • η⟫_ℝ ∧
      ‖x‖ = ‖√(‖x‖ ^ 2 - ⟪η, x⟫_ℝ ^ 2) • ζ + ⟪η, x⟫_ℝ • η‖ := by
  set a := ⟪η, x⟫_ℝ
  -- Cauchy–Schwarz: `a² ≤ ‖x‖²`, so the square root is the length of the component orthogonal
  -- to `η`
  have hcs : |a| ≤ ‖x‖ := by simpa [hη] using abs_real_inner_le_norm η x
  have hb2 : √(‖x‖ ^ 2 - a ^ 2) ^ 2 = ‖x‖ ^ 2 - a ^ 2 :=
    Real.sq_sqrt (by nlinarith [abs_nonneg a, sq_abs a])
  obtain ⟨hinner, hnorm⟩ := inner_smul_add_smul_eq_and_norm_sq_eq hη hζ hηζ a (√(‖x‖ ^ 2 - a ^ 2))
  refine ⟨hinner.symm, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩
  rw [hnorm, hb2]
  ring

/-- In a real inner product space of dimension `n`, the squared norm `‖e‖² - (⟪e, x⟫ / ‖x‖)²` of the
component of `e` orthogonal to `x ≠ 0` is at most `(n - 1) ‖e‖²`. In dimension one this says that
the component vanishes; in higher dimension it follows from the bound `‖e‖²`. -/
theorem sq_norm_sub_sq_inner_div_norm_le [Module.Finite ℝ E] {x : E} (hx : x ≠ 0) (e : E) :
    ‖e‖ ^ 2 - (⟪e, x⟫_ℝ / ‖x‖) ^ 2 ≤ (finrank ℝ E - 1) * ‖e‖ ^ 2 := by
  have : Nontrivial E := ⟨x, 0, hx⟩
  rcases (Nat.succ_le_of_lt (finrank_pos (R := ℝ) (M := E))).eq_or_lt with h1 | h1
  · obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one h1.symm hx e
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs, ← h1]
    field_simp [norm_ne_zero_iff.2 hx]
    simp
  · have h2 : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast h1
    nlinarith [sq_nonneg (⟪e, x⟫_ℝ / ‖x‖), sq_nonneg ‖e‖]

end Real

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

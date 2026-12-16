/-
Copyright (c) 2026 The Tau Ceti contributors and Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jon Crall, GPT-6
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal vectors, projections onto lines and projected bases

The orthogonal complement of the span of a finite linearly independent family has codimension its
cardinality, and fewer than
`dim E` vectors have a common nonzero orthogonal vector, which may be taken of norm one. In rank at
least two, possibly infinite, every vector has an orthogonal unit vector, so two vectors of a real
space make nonacute angles with a common vector orthogonal to their difference; the segment between
two vectors of norm `r` making a nonacute angle stays outside the ball of radius `r / 2`. A nonzero
vector followed by a linearly independent family in its orthogonal complement is linearly
independent.

In a seminormed inner product space, the explicit projection `z - (⟪ν, z⟫ / ‖ν‖²) ν` is orthogonal
to `ν` and does not increase norms, and neither does the projection `(⟪ν, z⟫ / ‖ν‖²) ν` onto the
line spanned by `ν`. In a normed space they are `z - (𝕜 ∙ ν).starProjection z` and
`(𝕜 ∙ ν).starProjection z`, and a linear map `ℓ` takes the projection of `a` onto the line
`𝕜 ∙ ν` to `⟪ν, a⟫ • ℓ (ν / ‖ν‖²)`.

For a family of subspaces `K x` of a finite-dimensional real inner product space whose orthogonal
projections are continuous at `x₀`, projecting linearly independent vectors of `K x₀` onto `K x`
keeps them linearly independent near `x₀`. If moreover a second such family `L x` has
`dim K x + dim L x = dim E` near `x₀`, the projections of a basis of `K x₀` form a basis of `K x`
near `x₀`.

## Main results

* `TauCeti.exists_ne_zero_forall_inner_eq_zero_of_card_lt_finrank`,
  `TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank`: fewer than `dim E` vectors
  have a common nonzero, and hence a common unit, orthogonal vector.
* `TauCeti.exists_norm_eq_one_eq_norm_smul_forall_inner_eq_zero_of_card_lt_finrank`: a vector
  orthogonal to fewer than `dim E` vectors is a nonnegative multiple of a unit vector orthogonal
  to them.
* `TauCeti.exists_norm_eq_one_inner_eq_zero_of_one_lt_rank`: in rank at least two, possibly
  infinite, every vector has an orthogonal unit vector.
* `TauCeti.exists_norm_eq_inner_nonneg`: in a real space of rank at least two, two vectors make
  nonacute angles with a common vector of any prescribed norm, orthogonal to their difference.
* `TauCeti.half_le_norm_of_mem_segment`: the segment between two vectors of norm `r` making a
  nonacute angle stays outside the ball of radius `r / 2`.
* `TauCeti.ne_neg_of_inner_eq_zero`: a vector orthogonal to a nonzero vector `b` is not `-b`.
* `TauCeti.norm_inner_le_norm_mul_infDist`: a vector `w` orthogonal to a subspace `P` satisfies
  `‖⟪w, z⟫‖ ≤ ‖w‖ * infDist z P`.
* `TauCeti.exists_mem_orthogonal_inner_ne_zero_of_not_le`: if `S` is not contained in `P`, some
  vector orthogonal to `P` is not orthogonal to `S`.
* `TauCeti.tendsto_starProjection_span_finset_atTop`: the projections onto the spans of finite
  sets of vectors, directed by inclusion, converge strongly to the identity.
* `TauCeti.inner_sub_div_norm_sq_smul_self_eq_zero`, `TauCeti.norm_sub_div_norm_sq_smul_self_le`:
  the explicit projection `z - (⟪ν, z⟫ / ‖ν‖²) ν` is orthogonal to `ν` and does not increase
  norms, in a seminormed inner product space.
* `TauCeti.norm_inner_div_norm_sq_smul_self_le`: the explicit projection `(⟪ν, z⟫ / ‖ν‖²) ν`
  onto the line spanned by `ν` does not increase norms, in a seminormed inner product space.
* `TauCeti.apply_starProjection_singleton`: a linear map `ℓ` at the projection onto the line
  `𝕜 ∙ ν` is `⟪ν, a⟫ • ℓ (ν / ‖ν‖²)`.
* `TauCeti.inner_mul_inner_eq_inner_self_mul_inner_starProjection`: the pairing of two
  projections onto a line, multiplied by the squared norm of its spanning vector, equals the
  product of the two pairings with that vector.
* `TauCeti.eventually_linearIndependent_starProjection_apply`,
  `TauCeti.eventually_linearIndependent_and_span_starProjection`: projected bases of a
  continuously varying family of subspaces stay linearly independent, and stay bases under a
  complementary dimension count.
* `LinearIndependent.finrank_orthogonal_span`: `dim (span v)ᗮ = dim E - card ι` for a finite
  linearly independent family `v`.
* `LinearIndependent.finCons_orthogonal_span_singleton`: a nonzero vector `p` followed by a
  linearly independent family in `(𝕜 ∙ p)ᗮ` is linearly independent.
* `LinearIsometry.exists_mem_sphere_inner_eq_zero`: a linear isometry into a space of larger
  finite dimension has a unit vector orthogonal to its range.
-/

public section

noncomputable section

namespace TauCeti

open scoped InnerProductSpace

section Seminormed

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The projection `z - (⟪ν, z⟫ / ‖ν‖²) ν` onto the subspace orthogonal to `ν` is orthogonal to
`ν`. In a normed space it is `z - (𝕜 ∙ ν).starProjection z`, by
`Submodule.starProjection_singleton`. -/
@[simp]
theorem inner_sub_div_norm_sq_smul_self_eq_zero (z ν : E) :
    ⟪z - (⟪ν, z⟫_𝕜 / (‖ν‖ : 𝕜) ^ 2) • ν, ν⟫_𝕜 = 0 := by
  rcases eq_or_ne ‖ν‖ 0 with hν | hν
  · exact inner_eq_zero_of_right _ hν
  rw [inner_eq_zero_symm]
  simp [inner_sub_right, inner_smul_right, hν]

/-- The projection `z - (⟪ν, z⟫ / ‖ν‖²) ν` onto the subspace orthogonal to `ν` does not increase
norms. -/
theorem norm_sub_div_norm_sq_smul_self_le (z ν : E) :
    ‖z - (⟪ν, z⟫_𝕜 / (‖ν‖ : 𝕜) ^ 2) • ν‖ ≤ ‖z‖ := by
  set a := ⟪ν, z⟫_𝕜 / (‖ν‖ : 𝕜) ^ 2
  -- Pythagoras for `z = (z - a • ν) + a • ν`, whose two summands are orthogonal.
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) (z - a • ν) (a • ν)
    (by simp only [inner_smul_right, a, inner_sub_div_norm_sq_smul_self_eq_zero, mul_zero])
  rw [sub_add_cancel] at h
  rw [mul_self_le_mul_self_iff (norm_nonneg _) (norm_nonneg _), h]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- The projection `(⟪ν, z⟫ / ‖ν‖²) ν` onto the line spanned by `ν` does not increase norms. In a
normed space it is `(𝕜 ∙ ν).starProjection z`, by `Submodule.starProjection_singleton`. -/
theorem norm_inner_div_norm_sq_smul_self_le (z ν : E) : ‖(⟪ν, z⟫_𝕜 / (‖ν‖ : 𝕜) ^ 2) • ν‖ ≤ ‖z‖ := by
  rcases eq_or_ne ‖ν‖ 0 with hν | hν
  · simp [hν]
  -- `‖(⟪ν, z⟫ / ‖ν‖²) ν‖ = ‖⟪ν, z⟫‖ / ‖ν‖`, and Cauchy–Schwarz bounds `‖⟪ν, z⟫‖` by `‖ν‖ ‖z‖`.
  rw [norm_smul, norm_div, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two, div_mul_eq_mul_div,
    mul_div_mul_right _ _ hν, div_le_iff₀ (lt_of_le_of_ne (norm_nonneg ν) hν.symm), mul_comm]
  exact norm_inner_le_norm ν z

end Seminormed

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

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

/-- Fewer than `dim E` vectors have a common nonzero orthogonal vector: the orthogonal complement
of their span is nontrivial. -/
theorem exists_ne_zero_forall_inner_eq_zero_of_card_lt_finrank (s : Finset E)
    (hs : s.card < Module.finrank 𝕜 E) : ∃ e : E, e ≠ 0 ∧ ∀ u ∈ s, ⟪u, e⟫_𝕜 = 0 := by
  have : FiniteDimensional 𝕜 E := Module.finite_of_finrank_pos (by omega)
  set K := Submodule.span 𝕜 (s : Set E)
  have hK : Module.finrank 𝕜 K < Module.finrank 𝕜 E := (finrank_span_finset_le_card s).trans_lt hs
  obtain ⟨e, he, he₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Kᗮ) fun h ↦ by
    have := K.finrank_add_finrank_orthogonal
    rw [h, finrank_bot] at this
    omega
  exact ⟨e, he₀, fun u hu ↦ Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hu) he⟩

/-- Fewer than `dim E` vectors have a common orthogonal unit vector. -/
theorem exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (s : Finset E)
    (hs : s.card < Module.finrank 𝕜 E) : ∃ e : E, ‖e‖ = 1 ∧ ∀ u ∈ s, ⟪u, e⟫_𝕜 = 0 := by
  obtain ⟨e, he₀, he⟩ := exists_ne_zero_forall_inner_eq_zero_of_card_lt_finrank s hs
  exact ⟨(‖e‖⁻¹ : 𝕜) • e, norm_smul_inv_norm he₀, fun u hu ↦ by
    rw [inner_smul_right, he u hu, mul_zero]⟩

/-- A vector `y` orthogonal to fewer than `dim E` vectors is `‖y‖ • e` for a unit vector `e`
orthogonal to them. For `y = 0` any common orthogonal unit vector works. -/
theorem exists_norm_eq_one_eq_norm_smul_forall_inner_eq_zero_of_card_lt_finrank (s : Finset E)
    (hs : s.card < Module.finrank 𝕜 E) {y : E} (hy : ∀ u ∈ s, ⟪u, y⟫_𝕜 = 0) :
    ∃ e : E, ‖e‖ = 1 ∧ y = (‖y‖ : 𝕜) • e ∧ ∀ u ∈ s, ⟪u, e⟫_𝕜 = 0 := by
  rcases eq_or_ne y 0 with rfl | hy₀
  · obtain ⟨e, he, horth⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank s hs
    exact ⟨e, he, by simp, horth⟩
  refine ⟨(‖y‖⁻¹ : 𝕜) • y, norm_smul_inv_norm hy₀, ?_, fun u hu ↦ by
    rw [inner_smul_right, hy u hu, mul_zero]⟩
  rw [smul_smul, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hy₀)), one_smul]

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

section Real

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The segment between two vectors of norm `r` making a nonacute angle stays outside the ball of
radius `r / 2`. -/
theorem half_le_norm_of_mem_segment {a w z : F} {r : ℝ} (ha : ‖a‖ = r) (hw : ‖w‖ = r)
    (haw : 0 ≤ ⟪a, w⟫_ℝ) (hz : z ∈ segment ℝ a w) : r / 2 ≤ ‖z‖ := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hz
  have hr : 0 ≤ r := ha ▸ norm_nonneg a
  -- `‖s a + u w‖² ≥ (s² + u²) r² ≥ r² / 2`.
  have hsq : (r / 2) ^ 2 ≤ ‖s • a + u • w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, ha, hw, real_inner_comm a w, RCLike.conj_to_real]
    have hu' : u = 1 - s := by linarith
    subst hu'
    nlinarith [mul_nonneg (mul_nonneg hs hu) haw, sq_nonneg (s - 1 / 2), sq_nonneg r]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- In rank at least two, any two vectors `x` and `y` make nonacute angles with a common vector of
any prescribed norm `r ≥ 0`, orthogonal to their difference. -/
theorem exists_norm_eq_inner_nonneg (hF : 1 < Module.rank ℝ F) (x y : F) {r : ℝ} (hr : 0 ≤ r) :
    ∃ w : F, ‖w‖ = r ∧ 0 ≤ ⟪x, w⟫_ℝ ∧ 0 ≤ ⟪y, w⟫_ℝ ∧ ⟪x - y, w⟫_ℝ = 0 := by
  obtain ⟨e, he, he'⟩ := exists_norm_eq_one_inner_eq_zero_of_one_lt_rank hF (x - y)
  have hw₀ : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr]
  have horth : ⟪x - y, r • e⟫_ℝ = 0 := by rw [inner_smul_right, he', mul_zero]
  have heq : ⟪x, r • e⟫_ℝ = ⟪y, r • e⟫_ℝ := by rw [← sub_eq_zero, ← inner_sub_left, horth]
  rcases le_total 0 ⟪x, r • e⟫_ℝ with h | h
  · exact ⟨r • e, hw₀, h, heq ▸ h, horth⟩
  · refine ⟨-(r • e), by rw [norm_neg, hw₀], ?_, ?_, ?_⟩ <;> rw [inner_neg_right] <;> linarith

end Real

/-- A vector orthogonal to a nonzero vector `b` is not `-b`. -/
theorem ne_neg_of_inner_eq_zero {a b : E} (hb : b ≠ 0) (hab : ⟪a, b⟫_𝕜 = 0) : a ≠ -b := by
  rintro rfl
  rw [inner_neg_left, neg_eq_zero, inner_self_eq_zero] at hab
  exact hb hab

/-- A vector `w` orthogonal to a subspace `P` pairs with any vector `z` to at most `‖w‖` times the
distance from `z` to `P`. -/
theorem norm_inner_le_norm_mul_infDist {P : Submodule 𝕜 E} {w : E} (hw : w ∈ Pᗮ) (z : E) :
    ‖⟪w, z⟫_𝕜‖ ≤ ‖w‖ * Metric.infDist z (P : Set E) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [← div_le_iff₀' hpos]
  refine (Metric.le_infDist ⟨0, P.zero_mem⟩).mpr fun p hp ↦ ?_
  rw [div_le_iff₀' hpos, dist_eq_norm]
  calc ‖⟪w, z⟫_𝕜‖ = ‖⟪w, z - p⟫_𝕜‖ := by
        rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal hp hw, sub_zero]
    _ ≤ ‖w‖ * ‖z - p‖ := norm_inner_le_norm w (z - p)

/-- If a subspace `S` is not contained in a subspace `P` admitting an orthogonal projection, some
vector orthogonal to `P` has nonzero inner product with some vector of `S`. -/
theorem exists_mem_orthogonal_inner_ne_zero_of_not_le {S P : Submodule 𝕜 E}
    [P.HasOrthogonalProjection] (h : ¬ S ≤ P) : ∃ w ∈ Pᗮ, ∃ s ∈ S, ⟪w, s⟫_𝕜 ≠ 0 := by
  rw [← P.orthogonal_orthogonal] at h
  obtain ⟨s, hs, hsP⟩ := not_le_iff_exists_mem_notMem.mp h
  rw [Submodule.mem_orthogonal] at hsP
  push Not at hsP
  obtain ⟨w, hw, hne⟩ := hsP
  exact ⟨w, hw, s, hs, hne⟩

open Filter Topology in
/-- The orthogonal projections onto the spans of finite sets of vectors, directed by inclusion,
converge strongly to the identity. -/
theorem tendsto_starProjection_span_finset_atTop (x : E) :
    Tendsto (fun s : Finset E ↦ (Submodule.span 𝕜 (s : Set E)).starProjection x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop {x}] with s hs
  exact (Submodule.starProjection_eq_self_iff.2
    (Submodule.subset_span (Finset.singleton_subset_iff.1 hs))).symm

section ProjectedBasis

open Filter Module
open scoped Topology

variable {X : Type*} [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {K L : X → Submodule ℝ F} {x₀ : X}

/-- Projecting linearly independent vectors of `K x₀` onto `K x` keeps them linearly independent
for `x` near `x₀`, when the orthogonal projections onto the subspaces `K x` are continuous at
`x₀`. -/
theorem eventually_linearIndependent_starProjection_apply
    (hK : ContinuousAt (fun x ↦ (K x).starProjection) x₀)
    {ι : Type*} [Finite ι] {b : ι → F} (hb : LinearIndependent ℝ b) (hbK : ∀ i, b i ∈ K x₀) :
    ∀ᶠ x in 𝓝 x₀, LinearIndependent ℝ fun i ↦ (K x).starProjection (b i) := by
  have h₀ : (fun i ↦ (K x₀).starProjection (b i)) = b :=
    funext fun i ↦ Submodule.starProjection_eq_self_iff.mpr (hbK i)
  have hb' := hb.eventually
  rw [← h₀] at hb'
  exact (continuousAt_pi.2 fun i ↦ hK.clm_apply continuousAt_const).eventually hb'

/-- Let `K x` and `L x` be subspaces whose orthogonal projections are continuous at `x₀` and whose
dimensions add up to `finrank ℝ F` near `x₀`. Then projecting a basis of `K x₀` onto `K x` gives,
for every `x` near `x₀`, a basis of `K x`. -/
theorem eventually_linearIndependent_and_span_starProjection
    (hK : ContinuousAt (fun x ↦ (K x).starProjection) x₀)
    (hL : ContinuousAt (fun x ↦ (L x).starProjection) x₀)
    (hdim : ∀ᶠ x in 𝓝 x₀, finrank ℝ (K x) + finrank ℝ (L x) = finrank ℝ F)
    {k : ℕ} (b : Basis (Fin k) ℝ (K x₀)) :
    ∀ᶠ x in 𝓝 x₀, LinearIndependent ℝ (fun i ↦ (K x).starProjection (b i)) ∧
      Submodule.span ℝ (Set.range fun i ↦ (K x).starProjection (b i)) = K x := by
  have hk := finrank_eq_card_basis b
  obtain ⟨bL⟩ : Nonempty (Basis (Fin (finrank ℝ (L x₀))) ℝ (L x₀)) := ⟨finBasis ℝ _⟩
  have hK' := eventually_linearIndependent_starProjection_apply (b := fun i ↦ (b i : F)) hK
    (b.linearIndependent.map' (K x₀).subtype (Submodule.ker_subtype _)) fun i ↦ (b i).property
  have hL' := eventually_linearIndependent_starProjection_apply (b := fun i ↦ (bL i : F)) hL
    (bL.linearIndependent.map' (L x₀).subtype (Submodule.ker_subtype _)) fun i ↦ (bL i).property
  have h₀ := hdim.self_of_nhds
  filter_upwards [hK', hL', hdim] with x hliK hliL hx
  have hle (M : Submodule ℝ F) {κ : Type} (c : κ → F) :
      Submodule.span ℝ (Set.range fun i ↦ M.starProjection (c i)) ≤ M :=
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ Submodule.starProjection_apply_mem _ _
  -- Both projected families are linearly independent, so they fill `K x` and `L x`, whose
  -- dimensions add up to `finrank ℝ F`.
  have hleK := hle (K x) fun i ↦ (b i : F)
  have h₁ := (finrank_span_eq_card hliK).symm.trans_le (Submodule.finrank_mono hleK)
  have h₂ := (finrank_span_eq_card hliL).symm.trans_le
    (Submodule.finrank_mono (hle (L x) fun i ↦ (bL i : F)))
  rw [Fintype.card_fin] at h₁ h₂ hk
  refine ⟨hliK, Submodule.eq_of_le_of_finrank_eq hleK ?_⟩
  rw [finrank_span_eq_card hliK, Fintype.card_fin]
  omega

end ProjectedBasis

end TauCeti

namespace LinearIndependent

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {m : ℕ}

/-- The orthogonal complement of the span of a finite linearly independent family `v` has
dimension `dim E - card ι`. -/
theorem finrank_orthogonal_span [FiniteDimensional 𝕜 E] {ι : Type*} [Fintype ι] {v : ι → E}
    (hv : LinearIndependent 𝕜 v) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (Set.range v))ᗮ =
      Module.finrank 𝕜 E - Fintype.card ι := by
  have h := (Submodule.span 𝕜 (Set.range v)).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card hv] at h
  omega

/-- A nonzero vector followed by a linearly independent family in its orthogonal complement is
linearly independent. -/
theorem finCons_orthogonal_span_singleton {p : E} (hp : p ≠ 0) {w : Fin m → E}
    (hw : LinearIndependent 𝕜 w) (hwp : ∀ i, w i ∈ (𝕜 ∙ p)ᗮ) :
    LinearIndependent 𝕜 (Fin.cons p w) := by
  refine linearIndependent_finCons.2 ⟨hw, fun h ↦ hp ?_⟩
  have hle : Submodule.span 𝕜 (Set.range w) ≤ (𝕜 ∙ p)ᗮ :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hwp)
  exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle h))

end LinearIndependent

namespace LinearIsometry

open scoped InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- A linear isometry into a space of larger finite dimension has a unit vector orthogonal to its
range. The hypothesis on the dimensions forces the target to be finite-dimensional. -/
theorem exists_mem_sphere_inner_eq_zero (ι : F →ₗᵢ[ℝ] E)
    (h : Module.finrank ℝ F < Module.finrank ℝ E) :
    ∃ v : Metric.sphere (0 : E) 1, ∀ x, ⟪(v : E), ι x⟫_ℝ = 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hW : LinearMap.range ι.toLinearMap ≠ ⊤ := fun hW ↦ by
    have := LinearMap.finrank_range_of_inj ι.injective
    rw [hW, finrank_top] at this
    omega
  obtain ⟨w, hw, hw0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.orthogonal_eq_bot_iff.not.2 hW)
  refine ⟨⟨‖w‖⁻¹ • w, by simp [norm_smul, norm_ne_zero_iff.2 hw0]⟩, fun x ↦ ?_⟩
  rw [inner_smul_left, (Submodule.mem_orthogonal' _ w).1 hw (ι x) ⟨x, rfl⟩, mul_zero]

end LinearIsometry

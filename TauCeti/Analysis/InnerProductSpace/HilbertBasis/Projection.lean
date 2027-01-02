/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Diagonal
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.Normed.Lp.Indicator
public import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.Topology.MetricSpace.Equicontinuity

/-!
# Coordinate projections in a Hilbert basis

For a Hilbert basis `b : HilbertBasis ι 𝕜 E` and a set `s` of indices, `b.projection s` is the
orthogonal projection onto the closed span of the basis vectors `b i` with `i ∈ s`: it keeps the
coordinates `⟪b i, x⟫` with `i ∈ s` and replaces the others by zero. It is the diagonal operator
`b.diagonal` whose entries are the indicator function of `s`, so it is defined for every set `s`,
and it has finite rank when `s` is finite. The complementary projection is
`b.projection sᶜ = 1 - b.projection s`.

When `b` is an eigenbasis of a nonnegative self-adjoint operator `A` with eigenvalues `w i`, the
projection onto the indices with `w i ≤ R` is the spectral cutoff of `A` at `R`, and the
complementary projection is controlled by the quadratic form of `A`: if `R ≤ w i` for every
`i ∈ s` and `0 ≤ w i` for the other indices, then

`R ‖b.projection s x‖² ≤ ∑ i, w i ‖⟪b i, x⟫‖²`

(`HilbertBasis.mul_norm_projection_sq_le`). For a bounded operator `T` this bounds
`T - T ∘ b.projection sᶜ` from the form domain of `A` to the target by `‖T‖ / √R`
(`HilbertBasis.mul_norm_apply_projection_sq_le`). This is how a bounded operator is approximated,
in the operator norm from the form domain, by the finite-rank operators `T ∘ b.projection sᶜ`
built from finitely many eigenvectors.

## Main declarations

* `HilbertBasis.projection`: the coordinate projection onto the closed span of `b i`, `i ∈ s`,
  with `HilbertBasis.projection_eq_diagonal` relating it to `HilbertBasis.diagonal`.
* `HilbertBasis.repr_projection`, `HilbertBasis.projection_apply_self`,
  `HilbertBasis.hasSum_projection`, `HilbertBasis.projection_eq_sum`: its coordinates, its values
  on the basis and its expansion in the basis.
* `HilbertBasis.projection_mapₗᵢ_apply`: the coordinate projection of a basis transported along a
  linear isometric equivalence `e` is the conjugate of the original one by `e`.
* `HilbertBasis.mem_span_image_iff`: for finite `s`, the span of the `b i` with `i ∈ s` consists
  of the vectors whose coordinates off `s` vanish.
* `HilbertBasis.tendsto_projection_apply`: the projections onto growing finite sets of indices
  converge pointwise to the identity.
* `HilbertBasis.tendstoUniformlyOn_projection_comp`: these projections converge uniformly on
  the image of a compact set under a continuous map.
* `HilbertBasis.projection_mul_projection`, `HilbertBasis.commute_projection`,
  `HilbertBasis.isIdempotentElem_projection`, `HilbertBasis.isSymmetric_projection`,
  `HilbertBasis.projection_compl`: it is an orthogonal projection, and these projections form a
  Boolean algebra of commuting projections.
* `HilbertBasis.isStarProjection_projection`, `HilbertBasis.adjoint_projection`,
  `HilbertBasis.projection_eq_starProjection`: in a complete space it is the star projection
  onto the closure of the span of `b '' s`, and onto the span itself for finite `s`
  (`HilbertBasis.projection_eq_starProjection_of_finite`).
* `HilbertBasis.hasSum_norm_projection_sq`, `HilbertBasis.norm_projection_le`,
  `HilbertBasis.norm_projection_apply_le`, `HilbertBasis.norm_projection`: the norm of the
  projection of a vector, the bound `‖b.projection s‖ ≤ 1` and its pointwise form, and equality for
  nonempty `s`.
* `HilbertBasis.hasFiniteRange_projection`: the projection has finite rank for finite `s`.
* `HilbertBasis.mul_norm_projection_sq_le`, `HilbertBasis.mul_norm_apply_projection_sq_le`: the
  weighted bounds above.
* `HilbertBasis.mul_norm_apply_sub_apply_projection_le_of_hasSum`: for a vector `x` with
  `∑ w i ‖⟪b i, x⟫‖² ≤ r²`, the bound `R ‖T x - T (b.projection {i | w i ≤ R²} x)‖ ≤ ‖T‖ r`.
* `HilbertBasis.mul_norm_apply_sub_apply_projection_le`,
  `HilbertBasis.norm_comp_sub_comp_projection_comp_le`,
  `HilbertBasis.tendsto_norm_comp_sub_comp_projection_comp`: for a bounded map `J : G → E` with
  `∑ w i ‖⟪b i, J v⟫‖² ≤ ‖v‖²`, the bound
  `‖T ∘ J - T ∘ b.projection {i | w i ≤ R²} ∘ J‖ ≤ ‖T‖ / R` and the resulting norm convergence as
  `R → ∞`.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  §II.3 (orthonormal bases) and §VI.5 (compact operators as norm limits of finite-rank operators).
-/

public section

noncomputable section

open RCLike
open scoped InnerProductSpace lp ENNReal Topology

namespace HilbertBasis

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (b : HilbertBasis ι 𝕜 E) (s t : Set ι)

/-- The **coordinate projection** of the Hilbert basis `b` onto the indices in `s`: the orthogonal
projection onto the closed span of the basis vectors `b i` with `i ∈ s`, which keeps the
coordinates `⟪b i, x⟫` with `i ∈ s` and replaces the others by zero. It is the diagonal operator
whose entries are the indicator function of `s`. -/
def projection : E →L[𝕜] E :=
  b.diagonal (lp.indicatorOne 𝕜 s)

/-- The coordinate projection is the diagonal operator whose entries are the indicator function
of `s`. -/
theorem projection_eq_diagonal : b.projection s = b.diagonal (lp.indicatorOne 𝕜 s) := by
  rw [projection]

/-- The coordinates of `b.projection s x` are those of `x` on `s` and zero off `s`. -/
@[simp]
theorem repr_projection (x : E) (i : ι) :
    b.repr (b.projection s x) i = s.indicator (b.repr x) i := by
  by_cases hi : i ∈ s <;> simp [projection, hi]

/-- The coordinates of `b.projection s x`, in the form `⟪b i, b.projection s x⟫`. -/
@[simp]
theorem inner_projection_right (x : E) (i : ι) :
    ⟪b i, b.projection s x⟫_𝕜 = s.indicator (fun i ↦ ⟪b i, x⟫_𝕜) i := by
  by_cases hi : i ∈ s <;> simp [← b.repr_apply_apply, hi]

/-- In the standard Hilbert basis of `ℓ²(ι, 𝕜)`, the coordinate projection onto `s` multiplies a
sequence by the indicator function of `s`. -/
@[simp]
theorem default_projection_apply (x : ℓ²(ι, 𝕜)) (i : ι) :
    (default : HilbertBasis ι 𝕜 ℓ²(ι, 𝕜)).projection s x i = s.indicator x i := by
  rw [← inner_default_apply, inner_projection_right]
  simp only [inner_default_apply]

/-- The coordinate projection keeps the basis vectors indexed by `s` and kills the others. -/
@[simp]
theorem projection_apply_self (i : ι) : b.projection s (b i) = s.indicator b i := by
  by_cases hi : i ∈ s <;> simp [projection, hi]

/-- The expansion of `b.projection s x` in the basis: the terms `⟪b i, x⟫ • b i` with `i ∈ s`. -/
theorem hasSum_projection (x : E) :
    HasSum (fun i ↦ s.indicator (fun i ↦ ⟪b i, x⟫_𝕜 • b i) i) (b.projection s x) := by
  convert b.hasSum_repr (b.projection s x) using 1
  ext i
  by_cases hi : i ∈ s <;> simp [hi, ← b.repr_apply_apply]

/-- For a finite set of indices the coordinate projection is the finite sum
`∑ i ∈ s, ⟪b i, x⟫ • b i`. -/
theorem projection_eq_sum (s : Finset ι) (x : E) :
    b.projection s x = ∑ i ∈ s, ⟪b i, x⟫_𝕜 • b i := by
  rw [← Finset.sum_congr rfl fun i hi ↦
    Set.indicator_of_mem (Finset.mem_coe.2 hi) (fun i ↦ ⟪b i, x⟫_𝕜 • b i)]
  exact (b.hasSum_projection s x).unique
    (hasSum_sum_of_ne_finset_zero fun i hi ↦ Set.indicator_of_notMem (by simpa using hi) _)

/-- The coordinate projection of a Hilbert basis transported along a linear isometric equivalence
`e` is the conjugate by `e` of the coordinate projection of the original basis. -/
@[simp]
theorem projection_mapₗᵢ_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) (x : F) : (b.mapₗᵢ e).projection s x = e (b.projection s (e.symm x)) := by
  apply (b.mapₗᵢ e).repr.injective
  ext i
  rw [repr_projection]
  simp

variable {s} in
/-- A vector lies in the span of the basis vectors `b i` with `i` in a finite set `s` exactly when
its coordinates `⟪b i, x⟫` with `i ∉ s` vanish. -/
theorem mem_span_image_iff (hs : s.Finite) {x : E} :
    x ∈ Submodule.span 𝕜 (b '' s) ↔ ∀ i ∉ s, ⟪b i, x⟫_𝕜 = 0 := by
  refine ⟨fun hx i hi ↦ ?_, fun hx ↦ ?_⟩
  · have hle : Submodule.span 𝕜 (b '' s) ≤ LinearMap.ker (innerₛₗ 𝕜 (b i)) :=
      Submodule.span_le.2 <| by
        rintro _ ⟨j, hj, rfl⟩
        exact b.orthonormal.inner_eq_zero fun h ↦ hi (h ▸ hj)
    exact hle hx
  -- `x` is its own coordinate projection onto `s`, a finite combination of the `b i`, `i ∈ s`.
  have hpx : b.projection s x = x := by
    rw [← sub_eq_zero]
    refine b.eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
    rw [inner_eq_zero_symm]
    by_cases hi : i ∈ s <;> simp [inner_sub_right, hi, hx]
  rw [← hpx, ← hs.coe_toFinset, b.projection_eq_sum]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, by simpa using hi, rfl⟩)

/-- Along finite sets of indices that eventually contain every finite set, the coordinate
projections converge pointwise to the identity. -/
theorem tendsto_projection_apply {α : Type*} {l : Filter α} {K : α → Finset ι}
    (hK : Filter.Tendsto K l Filter.atTop) (x : E) :
    Filter.Tendsto (fun a ↦ b.projection (K a) x) l (𝓝 x) := by
  simp only [b.projection_eq_sum, ← b.repr_apply_apply]
  exact (b.hasSum_repr x).comp hK

/-- Two coordinate projections in the same basis multiply to the projection onto the
intersection. -/
@[simp]
theorem projection_mul_projection : b.projection s * b.projection t = b.projection (s ∩ t) := by
  ext1 x
  apply b.repr.injective
  ext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

/-- Two coordinate projections in the same basis compose to the projection onto the
intersection. -/
@[simp]
theorem projection_comp_projection :
    b.projection s ∘L b.projection t = b.projection (s ∩ t) :=
  b.projection_mul_projection s t

/-- Coordinate projections in the same basis commute. -/
theorem commute_projection : Commute (b.projection s) (b.projection t) := by
  rw [Commute, SemiconjBy, projection_mul_projection, projection_mul_projection, Set.inter_comm]

/-- The coordinate projection is idempotent. -/
theorem isIdempotentElem_projection : IsIdempotentElem (b.projection s) := by
  rw [IsIdempotentElem, projection_mul_projection, Set.inter_self]

/-- The coordinate projection onto all indices is the identity. -/
@[simp]
theorem projection_univ : b.projection Set.univ = 1 := by
  ext1 x
  apply b.repr.injective
  ext i
  simp

/-- The coordinate projection onto no index is zero. -/
@[simp]
theorem projection_empty : b.projection ∅ = 0 := by
  ext1 x
  apply b.repr.injective
  ext i
  simp

/-- The coordinate projections onto complementary sets of indices add up to the identity. -/
theorem projection_compl : b.projection sᶜ = 1 - b.projection s := by
  ext1 x
  apply b.repr.injective
  ext i
  by_cases hi : i ∈ s <;> simp [hi]

/-- The coordinate projection is symmetric: `⟪b.projection s x, y⟫ = ⟪x, b.projection s y⟫`. -/
theorem isSymmetric_projection : (b.projection s : E →ₗ[𝕜] E).IsSymmetric := by
  intro x y
  -- Both sides are the Parseval sum `∑_{i ∈ s} conj ⟪b i, x⟫ ⟪b i, y⟫`.
  have key (x y : E) : HasSum (fun i ↦ s.indicator (fun i ↦ ⟪x, b i⟫_𝕜 * ⟪b i, y⟫_𝕜) i)
      ⟪x, b.projection s y⟫_𝕜 := by
    convert b.hasSum_inner_mul_inner x (b.projection s y) using 1
    ext i
    by_cases hi : i ∈ s <;> simp [inner_projection_right, hi]
  have hstar : HasSum (fun i ↦ s.indicator (fun i ↦ ⟪x, b i⟫_𝕜 * ⟪b i, y⟫_𝕜) i)
      (star ⟪y, b.projection s x⟫_𝕜) := by
    convert (key y x).star using 1
    ext i
    by_cases hi : i ∈ s <;> simp [hi, mul_comm]
  simpa only [ContinuousLinearMap.coe_coe, ← starRingEnd_apply, inner_conj_symm] using
    hstar.unique (key x y)

/-- The squared norm of `b.projection s x` is the sum of the squared coordinates of `x` on `s`. -/
theorem hasSum_norm_projection_sq (x : E) :
    HasSum (fun i ↦ s.indicator (fun i ↦ ‖⟪b i, x⟫_𝕜‖ ^ 2) i) (‖b.projection s x‖ ^ 2) := by
  convert b.hasSum_norm_inner_sq (b.projection s x) using 1
  ext i
  by_cases hi : i ∈ s <;> simp [inner_projection_right, hi]

/-- The coordinate projection is a contraction. -/
theorem norm_projection_le : ‖b.projection s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    refine hasSum_le (fun i ↦ ?_) (b.hasSum_norm_projection_sq s x) (b.hasSum_norm_inner_sq x)
    by_cases hi : i ∈ s <;> simp [hi]

/-- The coordinate projection does not increase the norm of a vector. -/
theorem norm_projection_apply_le (x : E) : ‖b.projection s x‖ ≤ ‖x‖ :=
  ((b.projection s).le_of_opNorm_le (b.norm_projection_le s) x).trans_eq (one_mul _)

/-- The coordinate projections converge uniformly along the image of a compact set under
a continuous map as the projected index sets exhaust the basis. -/
theorem tendstoUniformlyOn_projection_comp {α X : Type*} [TopologicalSpace X]
    {l : Filter α} {K : α → Finset ι} (hK : Filter.Tendsto K l Filter.atTop)
    {S : Set X} (hS : IsCompact S) {w : X → E} (hw : ContinuousOn w S) :
    TendstoUniformlyOn (fun a x ↦ b.projection (K a) (w x)) w l S :=
  ((TauCeti.tendstoUniformlyOn_of_lipschitzWith (K := 1)
    (Filter.Eventually.of_forall fun a ↦ (b.projection (K a)).lipschitzWith.weaken
      (by exact_mod_cast b.norm_projection_le _))
    (hS.image_of_continuousOn hw).totallyBounded
    fun x _ ↦ b.tendsto_projection_apply hK x).comp w).mono (Set.subset_preimage_image w S)

/-- The coordinate projection onto a nonempty set of indices has norm exactly one: it is a
contraction, and it fixes the basis vectors `b i` with `i ∈ s`. -/
theorem norm_projection {s : Set ι} (hs : s.Nonempty) : ‖b.projection s‖ = 1 := by
  obtain ⟨i, hi⟩ := hs
  refine le_antisymm (b.norm_projection_le s) ?_
  have h := (b.projection s).le_opNorm (b i)
  rwa [projection_apply_self, Set.indicator_of_mem hi, b.orthonormal.1, mul_one] at h

/-- The coordinate projection onto a finite set of indices has finite rank. -/
theorem hasFiniteRange_projection (hs : s.Finite) :
    (b.projection s : E →ₗ[𝕜] E).HasFiniteRange :=
  b.hasFiniteRange_of_apply_eq_zero _ hs.toFinset fun i hi ↦ by
    simp [Set.indicator_of_notMem (by simpa using hi : i ∉ s)]

section CompleteSpace

variable [CompleteSpace E]

/-- In a complete space the coordinate projection is a star projection. -/
theorem isStarProjection_projection : IsStarProjection (b.projection s) :=
  ⟨b.isIdempotentElem_projection s,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (b.isSymmetric_projection s)⟩

/-- The coordinate projection is self-adjoint. -/
@[simp]
theorem adjoint_projection : (b.projection s).adjoint = b.projection s :=
  (b.isStarProjection_projection s).isSelfAdjoint.adjoint_eq

/-- The coordinate projection is the orthogonal projection onto the closure of the span of the
basis vectors `b i` with `i ∈ s`. -/
theorem projection_eq_starProjection :
    b.projection s = (Submodule.span 𝕜 (b '' s)).topologicalClosure.starProjection := by
  set S := Submodule.span 𝕜 (b '' s)
  have hbS {i : ι} (hi : i ∈ s) : b i ∈ S.topologicalClosure :=
    S.le_topologicalClosure (Submodule.subset_span ⟨i, hi, rfl⟩)
  ext1 x
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_).symm
  · refine S.isClosed_topologicalClosure.mem_of_tendsto (b.hasSum_projection s x)
      (Filter.Eventually.of_forall fun F ↦ Submodule.sum_mem _ fun i _ ↦ ?_)
    by_cases hi : i ∈ s
    · simpa [hi] using Submodule.smul_mem _ ⟪b i, x⟫_𝕜 (hbS hi)
    · simp [hi]
  · have hx : x - b.projection s x = b.projection sᶜ x := by simp [projection_compl]
    rw [hx, ← Submodule.mem_orthogonal_singleton_iff_inner_right]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_orthogonal _) hw
    rintro _ ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right,
      ← ContinuousLinearMap.coe_coe, b.isSymmetric_projection]
    simp [hi]

/-- For a finite set `s` of indices, the coordinate projection is the orthogonal projection onto
the span of the basis vectors `b i` with `i ∈ s`, which is closed. -/
theorem projection_eq_starProjection_of_finite [Finite s] :
    b.projection s = (Submodule.span 𝕜 (b '' s)).starProjection := by
  rw [b.projection_eq_starProjection]
  congr 1
  exact (Submodule.span 𝕜 (b '' s)).isClosed_of_finiteDimensional.submodule_topologicalClosure_eq

end CompleteSpace

/-- **Weighted bound for a coordinate projection.** Let `w` be a family of weights with
`c ≤ w i` for `i ∈ s` and `0 ≤ w i` for `i ∉ s`. If the weighted sum of the squared coordinates
of `x` is `q`, then `c ‖b.projection s x‖² ≤ q`. For `w` the eigenvalues of a nonnegative operator
in the eigenbasis `b`, `q` is its quadratic form at `x`. -/
theorem mul_norm_projection_sq_le {w : ι → ℝ} {c q : ℝ} (hc : ∀ i ∈ s, c ≤ w i)
    (hw : ∀ i ∉ s, 0 ≤ w i) {x : E} (hq : HasSum (fun i ↦ w i * ‖⟪b i, x⟫_𝕜‖ ^ 2) q) :
    c * ‖b.projection s x‖ ^ 2 ≤ q := by
  refine hasSum_le (fun i ↦ ?_) ((b.hasSum_norm_projection_sq s x).mul_left c) hq
  by_cases hi : i ∈ s
  · simpa [hi] using mul_le_mul_of_nonneg_right (hc i hi) (sq_nonneg ‖⟪b i, x⟫_𝕜‖)
  · simpa [hi] using mul_nonneg (hw i hi) (sq_nonneg ‖⟪b i, x⟫_𝕜‖)

/-- **Truncation estimate.** Under the hypotheses of `HilbertBasis.mul_norm_projection_sq_le`
with `0 ≤ c`, a bounded operator `T` satisfies `c ‖T (b.projection s x)‖² ≤ ‖T‖² q`. Applied to
`s = {i | R < w i}`, this bounds the difference `T x - T (b.projection {i | w i ≤ R} x)` between `T`
and its finite-rank truncation by `‖T‖ / √R` times the form norm `√q` of `x`. -/
theorem mul_norm_apply_projection_sq_le {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] (T : E →L[𝕜] F) {w : ι → ℝ} {c q : ℝ} (hc₀ : 0 ≤ c)
    (hc : ∀ i ∈ s, c ≤ w i) (hw : ∀ i ∉ s, 0 ≤ w i) {x : E}
    (hq : HasSum (fun i ↦ w i * ‖⟪b i, x⟫_𝕜‖ ^ 2) q) :
    c * ‖T (b.projection s x)‖ ^ 2 ≤ ‖T‖ ^ 2 * q := by
  calc c * ‖T (b.projection s x)‖ ^ 2 ≤ c * (‖T‖ ^ 2 * ‖b.projection s x‖ ^ 2) := by
        gcongr
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    _ = ‖T‖ ^ 2 * (c * ‖b.projection s x‖ ^ 2) := by ring
    _ ≤ ‖T‖ ^ 2 * q := by gcongr; exact b.mul_norm_projection_sq_le s hc hw hq

section FormNorm

variable {G F : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G] [SeminormedAddCommGroup F]
  [NormedSpace 𝕜 F] {J : G →L[𝕜] E} {w : ι → ℝ}

/-- **Truncation estimate for a vector of finite form norm.** Let `w` be a family of nonnegative
weights and `x` a vector whose weighted sum of squared coordinates `∑ w i ‖⟪b i, x⟫‖²` is at most
`r²`, so that `x` has form norm at most `r` for the operator with eigenvalues `w i` in the
eigenbasis `b`. For every bounded operator `T` and every `R ≥ 0`,
`R ‖T x - T (Π_R x)‖ ≤ ‖T‖ r`, where `Π_R = b.projection {i | w i ≤ R²}`. -/
theorem mul_norm_apply_sub_apply_projection_le_of_hasSum (hw : ∀ i, 0 ≤ w i) (T : E →L[𝕜] F)
    {R r q : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) {x : E}
    (hx : HasSum (fun i ↦ w i * ‖⟪b i, x⟫_𝕜‖ ^ 2) q) (hq : q ≤ r ^ 2) :
    R * ‖T x - T (b.projection {i | w i ≤ R ^ 2} x)‖ ≤ ‖T‖ * r := by
  have hsub : T x - T (b.projection {i | w i ≤ R ^ 2} x) =
      T (b.projection {i | w i ≤ R ^ 2}ᶜ x) := by
    simp [b.projection_compl]
  -- The coordinates of `x - Π_R x` live where `R² < w i`.
  have h := b.mul_norm_apply_projection_sq_le {i | w i ≤ R ^ 2}ᶜ T (sq_nonneg R)
    (fun i hi ↦ le_of_lt (not_le.1 hi)) (fun i _ ↦ hw i) hx
  rw [hsub, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow]
  exact h.trans (by gcongr)

/-- **Truncation estimate in a form norm.** Let `J : G → E` be a bounded operator and `w` a family
of nonnegative weights with `∑ w i ‖⟪b i, J v⟫‖² ≤ ‖v‖²` for every `v`, so that the form norm of
the operator with eigenvalues `w i` in the eigenbasis `b` is bounded on `G` by the norm of `G`.
For every bounded operator `T`, every `R ≥ 0` and every `v`,
`R ‖T (J v) - T (Π_R (J v))‖ ≤ ‖T‖ ‖v‖`, where `Π_R = b.projection {i | w i ≤ R²}`. -/
theorem mul_norm_apply_sub_apply_projection_le (hw : ∀ i, 0 ≤ w i)
    (hJ : ∀ v, ∃ q ≤ ‖v‖ ^ 2, HasSum (fun i ↦ w i * ‖⟪b i, J v⟫_𝕜‖ ^ 2) q) (T : E →L[𝕜] F)
    {R : ℝ} (hR : 0 ≤ R) (v : G) :
    R * ‖T (J v) - T (b.projection {i | w i ≤ R ^ 2} (J v))‖ ≤ ‖T‖ * ‖v‖ :=
  have ⟨_, hq, hx⟩ := hJ v
  b.mul_norm_apply_sub_apply_projection_le_of_hasSum hw T hR (norm_nonneg v) hx hq

/-- **Truncation estimate in the operator norm from a form domain.** Under the hypotheses of
`HilbertBasis.mul_norm_apply_sub_apply_projection_le`, for every bounded operator `T` and `R > 0`,
the operator `T ∘ Π_R ∘ J` approximates `T ∘ J`: `‖T ∘ J - T ∘ Π_R ∘ J‖ ≤ ‖T‖ / R`, where
`Π_R = b.projection {i | w i ≤ R²}`. -/
theorem norm_comp_sub_comp_projection_comp_le (hw : ∀ i, 0 ≤ w i)
    (hJ : ∀ v, ∃ q ≤ ‖v‖ ^ 2, HasSum (fun i ↦ w i * ‖⟪b i, J v⟫_𝕜‖ ^ 2) q) (T : E →L[𝕜] F)
    {R : ℝ} (hR : 0 < R) : ‖T ∘L J - T ∘L b.projection {i | w i ≤ R ^ 2} ∘L J‖ ≤ ‖T‖ / R := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hR, mul_comm _ R]
  simp only [sub_apply, ContinuousLinearMap.comp_apply]
  exact b.mul_norm_apply_sub_apply_projection_le hw hJ T hR.le v

/-- **Norm convergence of truncations from a form domain.** Under the hypotheses of
`HilbertBasis.mul_norm_apply_sub_apply_projection_le`, for every bounded operator `T` the operators
`T ∘ b.projection {i | w i ≤ R²} ∘ J` converge to `T ∘ J` in the operator norm as `R → ∞`. -/
theorem tendsto_norm_comp_sub_comp_projection_comp (hw : ∀ i, 0 ≤ w i)
    (hJ : ∀ v, ∃ q ≤ ‖v‖ ^ 2, HasSum (fun i ↦ w i * ‖⟪b i, J v⟫_𝕜‖ ^ 2) q) (T : E →L[𝕜] F) :
    Filter.Tendsto (fun R : ℝ ↦ ‖T ∘L J - T ∘L b.projection {i | w i ≤ R ^ 2} ∘L J‖)
      Filter.atTop (𝓝 0) :=
  squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((Filter.eventually_gt_atTop 0).mono fun _ hR ↦
      b.norm_comp_sub_comp_projection_comp_le hw hJ T hR)
    (tendsto_const_nhds.div_atTop Filter.tendsto_id)

end FormNorm

end HilbertBasis

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
public import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
public import TauCeti.Analysis.InnerProductSpace.Parseval
public import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Projection.Approximation

/-!
# The Schmidt series of a compact operator

Let `T : E →L[𝕜] F` be a bounded map between inner product spaces over `ℝ` or `ℂ` and let `(bᵢ)`
be a Hilbert basis of `E` whose images `T bᵢ` are pairwise orthogonal. Expanding `x` in the
basis gives the Schmidt series
`T x = ∑ᵢ ⟪bᵢ, x⟫ T bᵢ = ∑ᵢ sᵢ ⟪bᵢ, x⟫ fᵢ`, where `sᵢ = ‖T bᵢ‖` and the unit vectors
`fᵢ = sᵢ⁻¹ T bᵢ`, for `sᵢ ≠ 0`, form an orthonormal family of `F`. Orthogonality of the images
gives Pythagoras, `‖T x‖² = ∑ᵢ ‖⟪bᵢ, x⟫‖² sᵢ²`, from which the norm of `T` on vectors supported
on a set of indices is controlled by the values `sᵢ` on that set. In particular, truncating the
series to a finite set `s` of indices leaves an error of operator norm at most the largest `sᵢ`
with `i ∉ s`, and each `bᵢ` with `sᵢ ≠ 0` is orthogonal to the kernel of `T`.

If `T` is compact, the images of any orthonormal family `(vᵢ)` lie in a totally bounded set.
Cover it by finitely many balls of radius `ε / 2` centred at points `y`. A large image `T vᵢ` has
a large inner product with its centre, and by Bessel's inequality for the functional `⟪y, T ·⟫`
this happens for only finitely many `i`. So only finitely many `‖T vᵢ‖` exceed any positive
threshold, the values `sᵢ` tend to zero along the cofinite filter, and the Schmidt series
converges to `T` in operator norm.

Such a basis exists for every compact operator from a Hilbert space: an orthonormal basis of
eigenvectors of the compact positive operator `T† T`, provided by
`ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector`, has pairwise orthogonal images,
since `⟪T bᵢ, T bⱼ⟫ = ⟪bᵢ, T† T bⱼ⟫`. The target need not be complete: the adjoint is taken
after embedding `F` in its completion, which does not change inner products. The `sᵢ` are then
the square roots of the eigenvalues of `T† T`, the singular values of `T`, and `(bᵢ)` and `(fᵢ)`
are its right and left singular vectors.

## Main declarations

* `HilbertBasis.hasSum_norm_sq_inner_mul_norm_sq_apply`: Pythagoras,
  `‖T x‖² = ∑ᵢ ‖⟪bᵢ, x⟫‖² ‖T bᵢ‖²`, for pairwise orthogonal images.
* `HilbertBasis.norm_apply_le_of_forall_inner_eq_zero` and
  `HilbertBasis.mul_norm_le_norm_apply_of_forall_inner_eq_zero`: upper and lower bounds for `T`
  on vectors whose coordinates vanish outside or inside a set of indices.
* `HilbertBasis.inner_eq_zero_of_apply_eq_zero`: the basis vectors with nonzero image are
  orthogonal to the kernel of `T`.
* `HilbertBasis.adjoint_apply_apply`: between Hilbert spaces, each `bᵢ` is an eigenvector of
  `T† T` with eigenvalue `‖T bᵢ‖²`.
* `HilbertBasis.hasSum_inner_div_smul_apply`: the expansion of a vector in the closure of the
  range of `T` along the pairwise orthogonal images `T bᵢ`.
* `HilbertBasis.norm_sub_sum_rankOne_le`: the error of a finite truncation of the Schmidt series.
* `Orthonormal.finite_setOf_le_norm_apply` and `Orthonormal.tendsto_norm_apply_cofinite`: for
  compact `T` and an orthonormal family `(vᵢ)`, only finitely many `‖T vᵢ‖` exceed any positive
  threshold.
* `HilbertBasis.hasSum_rankOne`: for compact `T`, the Schmidt series
  `∑ᵢ ⟪bᵢ, ·⟫ T bᵢ` converges to `T` in operator norm.
* `IsCompactOperator.exists_hilbertBasis_pairwise_inner_eq_zero`: a compact operator from a
  Hilbert space sends some Hilbert basis to pairwise orthogonal vectors.

## References

* E. Schmidt, *Zur Theorie der linearen und nichtlinearen Integralgleichungen. I. Teil:
  Entwicklung willkürlicher Funktionen nach Systemen vorgeschriebener*, Math. Ann. **63**
  (1907), 433–476.
* I. C. Gohberg, M. G. Krein, *Introduction to the Theory of Linear Nonselfadjoint Operators*,
  Translations of Mathematical Monographs 18, AMS (1969), Chapter II, §2.
* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge Studies in Advanced Mathematics 13,
  Cambridge University Press (1987), §2.11.
-/

public section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace Orthonormal

variable {v : ι → E} (hv : Orthonormal 𝕜 v) {T : E →L[𝕜] F}
include hv

/-- **Finitely many large images.** If `T` is compact and `(vᵢ)` is an orthonormal family, then
only finitely many `‖T vᵢ‖` are at least a given `ε > 0`. -/
theorem finite_setOf_le_norm_apply (hTc : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    {i | ε ≤ ‖T (v i)‖}.Finite := by
  -- The images lie in the totally bounded set `T (closedBall 0 1)`, which is covered by
  -- finitely many balls of radius `ε / 2`.
  obtain ⟨t, -, ht, hcover⟩ := Metric.finite_approx_of_totallyBounded
    (hTc.isCompact_closure_image_closedBall 1).totallyBounded (ε / 2) (half_pos hε)
  have hmem (i : ι) : ∃ y ∈ t, dist (T (v i)) y < ε / 2 := by
    have : T (v i) ∈ closure (T '' Metric.closedBall 0 1) :=
      subset_closure ⟨v i, mem_closedBall_zero_iff.mpr (hv.1 i).le, rfl⟩
    simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hcover this
  choose g hgt hgd using hmem
  -- A large image `T vᵢ` has a large inner product with its centre `g i`, and for each centre
  -- `y` only finitely many `⟪y, T vᵢ⟫` are large, by Bessel's inequality.
  have hfin (y : F) : {i | (ε ^ 2 / 2) ^ 2 ≤ ‖⟪y, T (v i)⟫_𝕜‖ ^ 2}.Finite := by
    have h := (hv.summable_norm_apply_sq ((innerSL 𝕜 y).comp T)).tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < (ε ^ 2 / 2) ^ 2))
    simpa only [eventually_cofinite, not_lt, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      using h
  refine (ht.biUnion fun y _ ↦ hfin y).subset fun i hi ↦ ?_
  rw [Set.mem_ofPred_eq] at hi
  refine Set.mem_biUnion (hgt i) ?_
  rw [Set.mem_ofPred_eq]
  have hd : ‖T (v i) - g i‖ < ε / 2 := by rw [← dist_eq_norm]; exact hgd i
  have h1 : ‖T (v i)‖ ^ 2 ≤ ‖⟪g i, T (v i)⟫_𝕜‖ + ‖T (v i) - g i‖ * ‖T (v i)‖ := by
    calc ‖T (v i)‖ ^ 2 = ‖⟪g i, T (v i)⟫_𝕜 + ⟪T (v i) - g i, T (v i)⟫_𝕜‖ := by
          rw [← inner_add_left, add_sub_cancel, inner_self_eq_norm_sq_to_K, norm_pow,
            RCLike.norm_ofReal, abs_norm]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr; exact norm_inner_le_norm _ _)
  have h2 : ε ^ 2 / 2 ≤ ‖⟪g i, T (v i)⟫_𝕜‖ := by nlinarith [norm_nonneg (T (v i) - g i)]
  exact pow_le_pow_left₀ (by positivity) h2 2

/-- **The images of an orthonormal family under a compact operator tend to zero.** If `T` is
compact and `(vᵢ)` is an orthonormal family, then `‖T vᵢ‖ → 0` along the cofinite filter. -/
theorem tendsto_norm_apply_cofinite (hTc : IsCompactOperator T) :
    Tendsto (fun i ↦ ‖T (v i)‖) cofinite (𝓝 0) :=
  tendsto_order.2 ⟨fun _ ha ↦ Eventually.of_forall fun _ ↦ ha.trans_le (norm_nonneg _),
    fun _ hε ↦ eventually_cofinite.2 (by
      simpa only [not_lt] using hv.finite_setOf_le_norm_apply hTc hε)⟩

end Orthonormal

namespace HilbertBasis

variable (b : HilbertBasis ι 𝕜 E) {T : E →L[𝕜] F}

/-- **Pythagoras for an operator with orthogonal basis images.** If `T` sends the Hilbert basis
`(bᵢ)` to pairwise orthogonal vectors, then `‖T x‖² = ∑ᵢ ‖⟪bᵢ, x⟫‖² ‖T bᵢ‖²`. -/
theorem hasSum_norm_sq_inner_mul_norm_sq_apply
    (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) (x : E) :
    HasSum (fun i ↦ ‖⟪b i, x⟫_𝕜‖ ^ 2 * ‖T (b i)‖ ^ 2) (‖T x‖ ^ 2) := by
  have hv : Pairwise fun i j ↦ ⟪⟪b i, x⟫_𝕜 • T (b i), ⟪b j, x⟫_𝕜 • T (b j)⟫_𝕜 = 0 :=
    fun i j hij ↦ by simp [inner_smul_left, inner_smul_right, hT hij]
  simpa only [norm_smul, mul_pow] using
    TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero hv (b.hasSum_inner_smul_apply T x)

/-- **Upper bound on vectors supported off a set of indices.** Let `T` send the Hilbert basis
`(bᵢ)` to pairwise orthogonal vectors, and let `‖T bᵢ‖ ≤ c` for `i ∉ s`. If the coordinates of
`x` vanish on `s`, then `‖T x‖ ≤ c ‖x‖`. -/
theorem norm_apply_le_of_forall_inner_eq_zero
    (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) {s : Set ι} {c : ℝ}
    (hc : ∀ i ∉ s, ‖T (b i)‖ ≤ c) {x : E} (hx : ∀ i ∈ s, ⟪b i, x⟫_𝕜 = 0) :
    ‖T x‖ ≤ c * ‖x‖ := by
  rcases lt_or_ge c 0 with hc0 | hc0
  · -- A negative bound forces every index into `s`, so that `x = 0`.
    have hx0 : ‖x‖ ^ 2 = 0 := (b.hasSum_norm_inner_sq x).unique (by
      convert hasSum_zero with i
      by_cases hi : i ∈ s
      · simp [hx i hi]
      · exact ((norm_nonneg _).trans (hc i hi) |>.not_gt hc0).elim)
    simp [norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hx0)]
  have hsq : ‖T x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun i ↦ ?_) (b.hasSum_norm_sq_inner_mul_norm_sq_apply hT x)
      ((b.hasSum_norm_inner_sq x).mul_left (c ^ 2))
    by_cases hi : i ∈ s
    · simp [hx i hi]
    · rw [mul_comm]
      gcongr
      exact hc i hi
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- **Lower bound on vectors supported on a set of indices.** Let `T` send the Hilbert basis
`(bᵢ)` to pairwise orthogonal vectors, and let `c ≤ ‖T bᵢ‖` for `i ∈ s`. If the coordinates of
`x` vanish off `s`, then `c ‖x‖ ≤ ‖T x‖`. -/
theorem mul_norm_le_norm_apply_of_forall_inner_eq_zero
    (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) {s : Set ι} {c : ℝ}
    (hc : ∀ i ∈ s, c ≤ ‖T (b i)‖) {x : E} (hx : ∀ i ∉ s, ⟪b i, x⟫_𝕜 = 0) :
    c * ‖x‖ ≤ ‖T x‖ := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact (mul_nonpos_of_nonpos_of_nonneg hc0 (norm_nonneg _)).trans (norm_nonneg _)
  have hsq : (c * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun i ↦ ?_) ((b.hasSum_norm_inner_sq x).mul_left (c ^ 2))
      (b.hasSum_norm_sq_inner_mul_norm_sq_apply hT x)
    by_cases hi : i ∈ s
    · rw [mul_comm]
      gcongr
      exact hc i hi
    · simp [hx i hi]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

/-- **The singular vectors are orthogonal to the kernel.** If `T` sends the Hilbert basis `(bᵢ)`
to pairwise orthogonal vectors, then every `bᵢ` with `T bᵢ ≠ 0` is orthogonal to every `x` with
`T x = 0`. -/
theorem inner_eq_zero_of_apply_eq_zero (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0)
    {x : E} (hx : T x = 0) {i : ι} (hi : T (b i) ≠ 0) : ⟪b i, x⟫_𝕜 = 0 := by
  have h := b.hasSum_norm_sq_inner_mul_norm_sq_apply hT x
  rw [hx, norm_zero, zero_pow two_ne_zero, hasSum_zero_iff_of_nonneg fun _ ↦ by positivity] at h
  simpa [hi] using congrFun h i

/-- **Orthogonal expansion on the closure of the range.** If `T` sends the Hilbert basis `(bᵢ)` to
pairwise orthogonal vectors, then every `y` in the closure of the range of `T` is the
unconditional sum of its projections `(⟪T bᵢ, y⟫ / ‖T bᵢ‖²) T bᵢ` onto the lines spanned by the
images. The indices with `T bᵢ = 0` contribute zero. -/
theorem hasSum_inner_div_smul_apply (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) {y : F}
    (hy : y ∈ T.range.topologicalClosure) :
    HasSum (fun i ↦ (⟪T (b i), y⟫_𝕜 / ((‖T (b i)‖ ^ 2 : ℝ) : 𝕜)) • T (b i)) y := by
  -- each `T x` is a limit of combinations of the `T bᵢ`
  have hrange : T.range ≤ (⨆ i, 𝕜 ∙ T (b i)).topologicalClosure := by
    rintro _ ⟨x, rfl⟩
    refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
      (b.hasSum_inner_smul_apply T x) (.of_forall fun s ↦ ?_)
    exact Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.mem_iSup_of_mem i (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  simpa only [Submodule.starProjection_singleton] using
    (TauCeti.orthogonalFamily_span_singleton_iff.2 hT).hasSum_starProjection
      (Submodule.topologicalClosure_minimal _ hrange
        (Submodule.isClosed_topologicalClosure _) hy)

/-- **Truncation error of the Schmidt series.** Let `T` send the Hilbert basis `(bᵢ)` to pairwise
orthogonal vectors. If `‖T bᵢ‖ ≤ c` for every `i ∉ s`, then the truncation of the series
`∑ᵢ ⟪bᵢ, ·⟫ T bᵢ` to `s` approximates `T` within `c` in operator norm. -/
theorem norm_sub_sum_rankOne_le (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0)
    {s : Finset ι} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i ∉ s, ‖T (b i)‖ ≤ c) :
    ‖T - ∑ i ∈ s, rankOne 𝕜 (T (b i)) (b i)‖ ≤ c := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ hc0 fun x ↦ ?_
  set y := x - ∑ j ∈ s, ⟪b j, x⟫_𝕜 • b j
  have hy : (T - ∑ i ∈ s, rankOne 𝕜 (T (b i)) (b i)) x = T y := by
    simp [y, map_sub, map_sum, map_smul]
  -- On `y` only the coordinates outside `s` survive, and they are those of `x`.
  have hcoord (i : ι) : ⟪b i, y⟫_𝕜 = if i ∈ s then 0 else ⟪b i, x⟫_𝕜 := by
    rw [inner_sub_right]
    split_ifs with hi
    · rw [b.orthonormal.inner_right_sum _ hi, sub_self]
    · rw [inner_sum, Finset.sum_eq_zero fun j hj ↦ ?_, sub_zero]
      rw [inner_smul_right, b.orthonormal.inner_eq_zero (ne_of_mem_of_not_mem hj hi).symm,
        mul_zero]
  have hTy : ‖T y‖ ≤ c * ‖y‖ :=
    b.norm_apply_le_of_forall_inner_eq_zero hT (s := ↑s) hc fun i hi ↦ by
      simp [hcoord i, Finset.mem_coe.mp hi]
  -- Dropping coordinates does not increase the norm.
  have hyx : ‖y‖ ≤ ‖x‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (hasSum_le (fun i ↦ ?_) (b.hasSum_norm_inner_sq y) (b.hasSum_norm_inner_sq x))
    rw [hcoord i]
    split_ifs <;> simp
  rw [hy]
  exact hTy.trans (by gcongr)

/-- **The Schmidt series converges in operator norm.** If `T` is compact and sends the Hilbert
basis `(bᵢ)` to pairwise orthogonal vectors, then `T = ∑ᵢ ⟪bᵢ, ·⟫ T bᵢ`, the sum converging in
the operator norm along finite sets of indices. -/
theorem hasSum_rankOne (hTc : IsCompactOperator T)
    (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) :
    HasSum (fun i ↦ rankOne 𝕜 (T (b i)) (b i)) T := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter]
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  -- Once a truncation contains every index with `‖T bᵢ‖ ≥ ε / 2`, its error is at most `ε / 2`.
  obtain ⟨N, hN⟩ :=
    (b.orthonormal.finite_setOf_le_norm_apply hTc (half_pos hε)).exists_finset_coe
  refine ⟨N, fun s hs ↦ ?_⟩
  rw [dist_eq_norm']
  refine (b.norm_sub_sum_rankOne_le hT (half_pos hε).le fun i hi ↦ ?_).trans_lt (half_lt_self hε)
  refine le_of_lt (not_le.mp fun h ↦ hi (hs ?_))
  rw [← Finset.mem_coe, hN]
  exact h

/-- **The basis vectors are eigenvectors of `T† T`.** If `T` sends the Hilbert basis `(bᵢ)` to
pairwise orthogonal vectors, then `T† T bᵢ = ‖T bᵢ‖² bᵢ`. So whenever `T bᵢ ≠ 0`, `‖T bᵢ‖` is a
singular value of `T` with right singular vector `bᵢ`. -/
theorem adjoint_apply_apply [CompleteSpace E] [CompleteSpace F]
    (hT : Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0) (i : ι) :
    ContinuousLinearMap.adjoint T (T (b i)) = ((‖T (b i)‖ ^ 2 : ℝ) : 𝕜) • b i := by
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right]
  rcases eq_or_ne j i with rfl | hji
  · rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    simp
  · rw [hT hji, b.orthonormal.inner_eq_zero hji, mul_zero]

end HilbertBasis

/-- A unit eigenvector of `T† T` has eigenvalue equal to the squared norm of its image. -/
theorem ContinuousLinearMap.norm_apply_sq_of_adjoint_apply_eq_smul
    [CompleteSpace E] [CompleteSpace F] (T : E →L[𝕜] F) {x : E} (hx : ‖x‖ = 1) {r : 𝕜}
    (h : T.adjoint (T x) = r • x) : ((‖T x‖ ^ 2 : ℝ) : 𝕜) = r := by
  rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, ← ContinuousLinearMap.adjoint_inner_right,
    h, inner_smul_right, inner_self_eq_one_of_norm_eq_one hx, mul_one]

/-- An orthogonal family of eigenvectors of `T† T` has pairwise orthogonal images under `T`. -/
theorem Pairwise.inner_apply_eq_zero_of_adjoint_apply_eq_smul
    [CompleteSpace E] [CompleteSpace F] {v : ι → E}
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_𝕜 = 0) {T : E →L[𝕜] F} {ν : ι → 𝕜}
    (h : ∀ i, T.adjoint (T (v i)) = ν i • v i) :
    Pairwise fun i j ↦ ⟪T (v i), T (v j)⟫_𝕜 = 0 := fun i j hij ↦ by
  change ⟪T (v i), T (v j)⟫_𝕜 = 0
  rw [← ContinuousLinearMap.adjoint_inner_right, h, inner_smul_right, hv hij, mul_zero]

/-- **Existence of a Schmidt basis.** A compact operator from a Hilbert space to an inner
product space sends some Hilbert basis of its source to pairwise orthogonal vectors: any
orthonormal basis of eigenvectors of `T† T` does, because `⟪T bᵢ, T bⱼ⟫ = ⟪bᵢ, T† T bⱼ⟫`. The
adjoint is taken after embedding the target in its completion. -/
theorem IsCompactOperator.exists_hilbertBasis_pairwise_inner_eq_zero [CompleteSpace E]
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    ∃ (s : Set E) (b : HilbertBasis s 𝕜 E), ⇑b = ((↑) : s → E) ∧
      Pairwise fun i j ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0 := by
  set ι : F →L[𝕜] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  set T' : E →L[𝕜] UniformSpace.Completion F := ι ∘L T
  set A : E →L[𝕜] E := ContinuousLinearMap.adjoint T' ∘L T'
  have hA : IsCompactOperator A := (hT.clm_comp ι).clm_comp _
  have hA' : (A : E →ₗ[𝕜] E).IsSymmetric := fun x y ↦ by
    simp [A, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  obtain ⟨s, b, nu, hb, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hA hA'
  refine ⟨s, b, hb, fun i j hij ↦ ?_⟩
  have hj : A (b j) = nu j • b j := by
    rw [hb]
    exact Module.End.mem_eigenspace_iff.mp (hev j).1
  -- `T' x` is the image of `T x` in the completion, and the embedding preserves inner products.
  calc ⟪T (b i), T (b j)⟫_𝕜 = ⟪T' (b i), T' (b j)⟫_𝕜 :=
        (UniformSpace.Completion.inner_coe _ _).symm
    _ = ⟪b i, A (b j)⟫_𝕜 := (ContinuousLinearMap.adjoint_inner_right T' (b i) (T' (b j))).symm
    _ = 0 := by rw [hj, inner_smul_right, b.orthonormal.inner_eq_zero hij, mul_zero]

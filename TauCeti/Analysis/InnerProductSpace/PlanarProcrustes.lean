/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton

/-!
# Planar full Procrustes distance, Procrustes mean and shape space

In the plane, a configuration of `k` landmarks is represented by a complex vector `z` in
`EuclideanSpace ℂ (Fin k)` (or more generally in any complex inner product space `E`), so planar
rotations and nonnegative scalings act as scalar multiplication by `β : ℂ`. The squared *planar
full Procrustes distance* from `z` to `w` is

`planarFullProcrustesDistSq z w = ⨅ β : ℂ, ‖w - β • z‖ ^ 2`,

the squared Euclidean distance from `w` to the complex line `ℂ ∙ z`. By orthogonal projection onto
`ℂ ∙ z`, this infimum is attained at `β = ⟪z, w⟫_ℂ / ‖z‖²` with value
`‖w‖² - ‖⟪z, w⟫_ℂ‖² / ‖z‖²`, which simplifies to `1 - ‖⟪z, w⟫_ℂ‖²` for unit vectors `z` and `w`
(Dryden–Mardia, Result 4.3 and (4.25), p. 68).

For a finite family `z : ι → E` of unit configurations, the sum of squared planar full Procrustes
distances to a unit configuration `w` is `card ι - Re ⟪S w, w⟫_ℂ`, where `S = frameOperator ℂ z`
sends `w` to `∑ i, ⟪z i, w⟫_ℂ • z i` (the complex sum-of-squares-and-products operator `∑ zᵢ zᵢ*`).
Consequently, a unit vector `μ` minimizes `w ↦ ∑ i, planarFullProcrustesDistSq (z i) w` over the
unit sphere if and only if `μ` is an eigenvector of `S` for its largest eigenvalue (Dryden–Mardia,
Result 3.2, p. 44, after Kent). Because `S` has finite rank (its image lies in the
finite-dimensional span of the `z i`), both this characterization and the existence of a planar
full Procrustes mean hold in any complex inner product space, without finite-dimensionality or
completeness assumptions.

Finally, the centred planar configurations `∑ i, z i = 0` in `EuclideanSpace ℂ ι` form a complex
subspace `planarCenteredSubspace ι` of dimension `card ι - 1`. Quotienting nonzero centred
configurations by `ℂˣ` (rotation and positive scaling) yields the complex projective space
`ℙ ℂ (planarCenteredSubspace ι)`, identified via any orthonormal basis with
`ℙ ℂ (EuclideanSpace ℂ (Fin (card ι - 1)))` (`ℂP^{k-2}` for `k ≥ 2` landmarks, Dryden–Mardia,
Result 4.3, p. 68). For any family of centred configurations with at least one nonzero member,
every planar full Procrustes mean automatically lies in `planarCenteredSubspace ι`.

## Main definitions

* `TauCeti.planarFullProcrustesDistSq`: the squared planar full Procrustes distance
  `⨅ β : ℂ, ‖w - β • z‖ ^ 2`.
* `TauCeti.planarCenteredSubspace`: the subspace `{z | ∑ i, z i = 0}` of centred planar
  configurations in `EuclideanSpace ℂ ι`.
* `TauCeti.planarCenteredSubspaceEquiv`: a unitary identification of `planarCenteredSubspace ι`
  with `EuclideanSpace ℂ (Fin (Fintype.card ι - 1))`.
* `TauCeti.planarShape`: the projection `z ↦ [z]` sending a nonzero centred planar configuration to
  a point of `ℙ ℂ (planarCenteredSubspace ι)`.
* `TauCeti.planarShapeSpaceEquiv`: the bijection
  `ℙ ℂ (planarCenteredSubspace ι) ≃ ℙ ℂ (EuclideanSpace ℂ (Fin (Fintype.card ι - 1)))`.

## Main results

* `TauCeti.planarFullProcrustesDistSq_eq`:
  `planarFullProcrustesDistSq z w = ‖w‖² - ‖⟪z, w⟫‖² / ‖z‖²`.
* `TauCeti.planarFullProcrustesDistSq_eq_one_sub`: `planarFullProcrustesDistSq z w = 1 - ‖⟪z, w⟫‖²`
  for unit vectors `z` and `w`.
* `TauCeti.planarFullProcrustesDistSq_eq_infDist_span_sq`:
  `planarFullProcrustesDistSq z w = Metric.infDist w (ℂ ∙ z : Set E) ^ 2`.
* `TauCeti.planarFullProcrustesDistSq_eq_zero_iff_mk_eq`: for nonzero `z` and `w`,
  `planarFullProcrustesDistSq z w = 0` iff `[z] = [w]` in `ℙ ℂ E`.
* `TauCeti.isMaxOn_re_inner_frameOperator_sphere_iff`: Rayleigh characterization of unit maximizers
  of a finite-family frame operator over `ℝ` or `ℂ`, without finite-dimensionality or completeness.
* `TauCeti.planarFullProcrustesMean`: unit-sphere distance formula and top-eigenvector
  characterization of the planar full Procrustes mean.
* `TauCeti.exists_isMinOn_sum_planarFullProcrustesDistSq`: existence of a planar full Procrustes
  mean in any nontrivial complex inner product space.
* `TauCeti.finrank_planarCenteredSubspace`: `finrank ℂ (planarCenteredSubspace ι) = card ι - 1`.
* `TauCeti.planarShape_eq_iff`: two nonzero centred planar configurations determine the same point
  of projective space iff they differ by a nonzero complex factor.
* `TauCeti.mem_planarCenteredSubspace_of_isMinOn`: every planar full Procrustes mean of a family
  of centred configurations with a nonzero member is centred.

## References

* I. L. Dryden and K. V. Mardia, *Statistical Shape Analysis*, Wiley, 1998, Result 3.2 (p. 44)
  and Result 4.3 and (4.25) (p. 68).
-/

public section

noncomputable section

open Metric
open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace TauCeti

/-! ### Squared planar full Procrustes distance -/

section Distance

/-- The squared planar full Procrustes distance `⨅ β : ℂ, ‖w - β • z‖ ^ 2`, obtained by
minimizing the squared Euclidean distance from `w` to all complex rotations and scalings `β • z`
of `z`. -/
def planarFullProcrustesDistSq {E : Type*} [SeminormedAddCommGroup E] [SMul ℂ E]
    (z w : E) : ℝ :=
  ⨅ β : ℂ, ‖w - β • z‖ ^ 2

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Orthogonal decomposition of `‖w - β • z‖ ^ 2` about the optimal complex scale
`β₀ = ⟪z, w⟫_ℂ / ‖z‖²`:
`‖w - β • z‖ ^ 2 = (‖w‖ ^ 2 - ‖⟪z, w⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2) + ‖β - ⟪z, w⟫_ℂ / ‖z‖²‖ ^ 2 * ‖z‖ ^ 2`
for all `z`, `w`, and `β` (including `‖z‖ = 0`, with `0 / 0 = 0`). -/
theorem norm_sub_smul_sq_eq_add (z w : E) (β : ℂ) :
    ‖w - β • z‖ ^ 2 =
      (‖w‖ ^ 2 - ‖⟪z, w⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2) +
        ‖β - ⟪z, w⟫_ℂ / (‖z‖ : ℂ) ^ 2‖ ^ 2 * ‖z‖ ^ 2 := by
  rcases eq_or_ne ‖z‖ 0 with hz | hz
  · have hβz : ‖β • z‖ = 0 := by rw [norm_smul, hz, mul_zero]
    have hnorm : ‖w - β • z‖ = ‖w‖ :=
      le_antisymm (by simpa [hβz] using norm_sub_le w (β • z))
        (by simpa [hβz] using norm_le_norm_sub_add w (β • z))
    simp [hnorm, hz]
  · set β₀ : ℂ := ⟪z, w⟫_ℂ / (‖z‖ : ℂ) ^ 2
    have horth : ∀ c : ℂ, ⟪w - β₀ • z, c • z⟫_ℂ = 0 := fun c ↦ by
      have h0 : ⟪w - β₀ • z, z⟫_ℂ = 0 := inner_sub_div_norm_sq_smul_self_eq_zero (𝕜 := ℂ) w z
      rw [inner_smul_right, h0, mul_zero]
    have hw := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (w - β₀ • z) (β₀ • z) (horth β₀)
    rw [sub_add_cancel] at hw
    have hβ₀ : ‖β₀ • z‖ ^ 2 = ‖⟪z, w⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 := by
      simp only [β₀, norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      field_simp [hz]
    have hdiff := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (w - β₀ • z) ((β₀ - β) • z) (horth (β₀ - β))
    rw [show w - β₀ • z + (β₀ - β) • z = w - β • z by module] at hdiff
    have hterm : ‖(β₀ - β) • z‖ ^ 2 = ‖β - β₀‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [norm_smul, mul_pow, norm_sub_rev]
    simp only [← sq] at hw hdiff
    linarith

/-- The infimum defining `planarFullProcrustesDistSq z w` is attained (at `β = ⟪z, w⟫_ℂ / ‖z‖²`)
with value `‖w‖ ^ 2 - ‖⟪z, w⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2`. -/
theorem isLeast_range_norm_sub_smul_sq (z w : E) :
    IsLeast (Set.range fun β : ℂ ↦ ‖w - β • z‖ ^ 2)
      (‖w‖ ^ 2 - ‖⟪z, w⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2) := by
  refine ⟨⟨⟪z, w⟫_ℂ / (‖z‖ : ℂ) ^ 2, by
    change ‖w - (⟪z, w⟫_ℂ / (‖z‖ : ℂ) ^ 2) • z‖ ^ 2 = _
    rw [norm_sub_smul_sq_eq_add]; simp⟩, fun _ ⟨β, hβ⟩ ↦ ?_⟩
  rw [← hβ]; dsimp only; rw [norm_sub_smul_sq_eq_add]
  exact le_add_of_nonneg_right (by positivity)

/-- Closed form of the squared planar full Procrustes distance:
`planarFullProcrustesDistSq z w = ‖w‖ ^ 2 - ‖⟪z, w⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2`. -/
theorem planarFullProcrustesDistSq_eq (z w : E) :
    planarFullProcrustesDistSq z w = ‖w‖ ^ 2 - ‖⟪z, w⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 :=
  (isLeast_range_norm_sub_smul_sq z w).csInf_eq

/-- The optimal complex scale `β = ⟪z, w⟫_ℂ / ‖z‖²` attains `planarFullProcrustesDistSq z w`. -/
theorem norm_sub_optimal_smul_sq (z w : E) :
    ‖w - (⟪z, w⟫_ℂ / (‖z‖ : ℂ) ^ 2) • z‖ ^ 2 = planarFullProcrustesDistSq z w := by
  rw [planarFullProcrustesDistSq_eq, norm_sub_smul_sq_eq_add]; simp

/-- Lower bound: `planarFullProcrustesDistSq z w ≤ ‖w - β • z‖ ^ 2` for every complex scale `β`. -/
theorem planarFullProcrustesDistSq_le (z w : E) (β : ℂ) :
    planarFullProcrustesDistSq z w ≤ ‖w - β • z‖ ^ 2 := by
  rw [planarFullProcrustesDistSq_eq]
  exact (isLeast_range_norm_sub_smul_sq z w).right ⟨β, rfl⟩

/-- For unit vectors `z` and `w`, `planarFullProcrustesDistSq z w = 1 - ‖⟪z, w⟫_ℂ‖ ^ 2`
(Dryden–Mardia, Result 4.3 and (4.25), p. 68). -/
theorem planarFullProcrustesDistSq_eq_one_sub {z w : E} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    planarFullProcrustesDistSq z w = 1 - ‖⟪z, w⟫_ℂ‖ ^ 2 := by
  rw [planarFullProcrustesDistSq_eq, hz, hw]; simp

/-- The squared planar full Procrustes distance is nonnegative. -/
theorem planarFullProcrustesDistSq_nonneg (z w : E) : 0 ≤ planarFullProcrustesDistSq z w :=
  norm_sub_optimal_smul_sq z w ▸ sq_nonneg _

/-- The squared planar full Procrustes distance from `z` to `w` is at most `‖w‖ ^ 2`. -/
theorem planarFullProcrustesDistSq_le_norm_sq (z w : E) :
    planarFullProcrustesDistSq z w ≤ ‖w‖ ^ 2 := by
  simpa using planarFullProcrustesDistSq_le z w 0

/-- The squared planar full Procrustes distance vanishes on the diagonal. -/
@[simp]
theorem planarFullProcrustesDistSq_self (z : E) : planarFullProcrustesDistSq z z = 0 :=
  le_antisymm (by simpa using planarFullProcrustesDistSq_le z z 1)
    (planarFullProcrustesDistSq_nonneg z z)

/-- For orthogonal `z` and `w`, `planarFullProcrustesDistSq z w = ‖w‖ ^ 2`. -/
theorem planarFullProcrustesDistSq_of_inner_eq_zero {z w : E} (h : ⟪z, w⟫_ℂ = 0) :
    planarFullProcrustesDistSq z w = ‖w‖ ^ 2 := by
  simp [planarFullProcrustesDistSq_eq, h]

/-- Nonzero complex scaling (rotation and positive scaling) of the first argument preserves
`planarFullProcrustesDistSq`. -/
@[simp]
theorem planarFullProcrustesDistSq_smul_left {c : ℂ} (hc : c ≠ 0) (z w : E) :
    planarFullProcrustesDistSq (c • z) w = planarFullProcrustesDistSq z w := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  rw [planarFullProcrustesDistSq_eq, planarFullProcrustesDistSq_eq, inner_smul_left, norm_mul,
    RCLike.norm_conj, norm_smul, mul_pow, mul_pow, mul_div_mul_left _ _ hc']

/-- Complex scaling of the second argument scales `planarFullProcrustesDistSq` by `‖c‖ ^ 2`; in
particular, pure rotations (`‖c‖ = 1`) leave it invariant. -/
theorem planarFullProcrustesDistSq_smul_right (c : ℂ) (z w : E) :
    planarFullProcrustesDistSq z (c • w) = ‖c‖ ^ 2 * planarFullProcrustesDistSq z w := by
  rw [planarFullProcrustesDistSq_eq, planarFullProcrustesDistSq_eq, norm_smul, inner_smul_right,
    norm_mul, mul_pow, mul_pow, mul_div_assoc, ← mul_sub]

/-- On vectors of equal norm (in particular, unit vectors), `planarFullProcrustesDistSq` is
symmetric. -/
theorem planarFullProcrustesDistSq_comm_of_norm_eq {z w : E} (h : ‖z‖ = ‖w‖) :
    planarFullProcrustesDistSq z w = planarFullProcrustesDistSq w z := by
  rw [planarFullProcrustesDistSq_eq, planarFullProcrustesDistSq_eq, norm_inner_symm, h]

/-- Linear isometries preserve `planarFullProcrustesDistSq`. -/
@[simp]
theorem planarFullProcrustesDistSq_linearIsometry {F : Type*} [SeminormedAddCommGroup F]
    [InnerProductSpace ℂ F] (f : E →ₗᵢ[ℂ] F) (z w : E) :
    planarFullProcrustesDistSq (f z) (f w) = planarFullProcrustesDistSq z w := by
  simp [planarFullProcrustesDistSq_eq]

/-- The squared planar full Procrustes distance from `z` to `w` is the squared distance from `w` to
the complex line `ℂ ∙ z`. -/
theorem planarFullProcrustesDistSq_eq_infDist_span_sq (z w : E) :
    planarFullProcrustesDistSq z w = infDist w (ℂ ∙ z : Set E) ^ 2 := by
  set β₀ : ℂ := ⟪z, w⟫_ℂ / (‖z‖ : ℂ) ^ 2
  have hmem : β₀ • z ∈ (ℂ ∙ z : Set E) :=
    Submodule.smul_mem _ β₀ (Submodule.mem_span_singleton_self z)
  have hle₁ : infDist w (ℂ ∙ z : Set E) ≤ ‖w - β₀ • z‖ := by
    simpa [dist_eq_norm] using infDist_le_dist_of_mem hmem
  have hle₂ : ‖w - β₀ • z‖ ≤ infDist w (ℂ ∙ z : Set E) := by
    refine (le_infDist ⟨0, Submodule.zero_mem _⟩).2 fun u hu ↦ ?_
    obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_optimal_smul_sq]
    exact planarFullProcrustesDistSq_le z w β
  rw [← norm_sub_optimal_smul_sq z w, le_antisymm hle₁ hle₂]

end Distance

section NormedDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `planarFullProcrustesDistSq z w = 0` iff `w` is a complex multiple of `z`. -/
theorem planarFullProcrustesDistSq_eq_zero_iff (z w : E) :
    planarFullProcrustesDistSq z w = 0 ↔ ∃ β : ℂ, w = β • z := by
  constructor
  · intro h
    rw [← norm_sub_optimal_smul_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
    exact ⟨⟪z, w⟫_ℂ / (‖z‖ : ℂ) ^ 2, h⟩
  · rintro ⟨β, rfl⟩
    exact le_antisymm (by simpa using planarFullProcrustesDistSq_le z (β • z) β)
      (planarFullProcrustesDistSq_nonneg z (β • z))

/-- For nonzero `z` and `w`, `planarFullProcrustesDistSq z w = 0` iff `z` and `w` define the same
point in complex projective space `ℙ ℂ E`. -/
theorem planarFullProcrustesDistSq_eq_zero_iff_mk_eq {z w : E} (hz : z ≠ 0) (hw : w ≠ 0) :
    planarFullProcrustesDistSq z w = 0 ↔
      Projectivization.mk ℂ z hz = Projectivization.mk ℂ w hw := by
  rw [planarFullProcrustesDistSq_eq_zero_iff z w, eq_comm, Projectivization.mk_eq_mk_iff']
  exact exists_congr fun β ↦ eq_comm

end NormedDistance

/-! ### Top-eigenvector characterization of the frame operator on the unit sphere -/

section FrameMax

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- At an eigenvector with real eigenvalue `c`, the quadratic form equals `c * ‖x‖ ^ 2`. -/
private theorem re_inner_eq_of_apply_eq_smul {T : E →ₗ[𝕜] E} {x : E} {c : ℝ}
    (h : T x = (c : 𝕜) • x) : RCLike.re ⟪T x, x⟫_𝕜 = c * ‖x‖ ^ 2 := by
  rw [h, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

/-- The frame operator maps every vector into the span of the family. -/
private theorem frameOperator_mem_span (z : ι → E) (x : E) :
    frameOperator 𝕜 z x ∈ Submodule.span 𝕜 (Set.range z) := by
  rw [frameOperator_apply]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Restriction of the frame operator `frameOperator 𝕜 z` to the finite-dimensional span of `z`. -/
private def frameOperatorRestrict (z : ι → E) :
    Submodule.span 𝕜 (Set.range z) →ₗ[𝕜] Submodule.span 𝕜 (Set.range z) :=
  (frameOperator 𝕜 z).restrict fun x _ ↦ frameOperator_mem_span z x

private theorem isSymmetric_frameOperatorRestrict (z : ι → E) :
    (frameOperatorRestrict (𝕜 := 𝕜) z).IsSymmetric :=
  (isSymmetric_frameOperator z).restrict_invariant _

private theorem re_inner_frameOperator_starProjection (z : ι → E)
    [(Submodule.span 𝕜 (Set.range z)).HasOrthogonalProjection] (w : E) :
    RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜 =
      RCLike.re ⟪frameOperator 𝕜 z ((Submodule.span 𝕜 (Set.range z)).starProjection w),
        (Submodule.span 𝕜 (Set.range z)).starProjection w⟫_𝕜 := by
  set V := Submodule.span 𝕜 (Set.range z)
  rw [re_inner_frameOperator_apply_self, re_inner_frameOperator_apply_self]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have horth : ⟪z i, w - V.starProjection w⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i))
      (V.sub_starProjection_mem_orthogonal w)
  rw [inner_sub_right, sub_eq_zero] at horth
  rw [horth]

/-- Scaling invariance of the Rayleigh bound from a unit-sphere maximizer of a frame operator. -/
private theorem re_inner_frameOperator_le_of_isMaxOn {z : ι → E} {μ : E}
    (hmax : IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ) (x : E) :
    RCLike.re ⟪frameOperator 𝕜 z x, x⟫_𝕜 ≤
      RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜 * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : E := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hu : u ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
      inv_mul_cancel₀ hx0.ne']
  have hle : RCLike.re ⟪frameOperator 𝕜 z u, u⟫_𝕜 ≤ RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜 :=
    hmax hu
  have hscale : RCLike.re ⟪frameOperator 𝕜 z u, u⟫_𝕜 =
      (‖x‖ ^ 2)⁻¹ * RCLike.re ⟪frameOperator 𝕜 z x, x⟫_𝕜 := by
    simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
      ← RCLike.ofReal_mul, RCLike.re_ofReal_mul, sq, mul_inv]
  rw [hscale, inv_mul_le_iff₀ (pow_pos hx0 2), mul_comm] at hle
  exact hle

/-- A unit maximizer with positive Rayleigh value lies in the span of `z`. -/
private theorem mem_span_of_re_inner_frameOperator_pos {z : ι → E} {μ : E} (hμ : ‖μ‖ = 1)
    (hle : ∀ x : E, RCLike.re ⟪frameOperator 𝕜 z x, x⟫_𝕜 ≤
      RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜 * ‖x‖ ^ 2)
    (hpos : 0 < RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜) :
    μ ∈ Submodule.span 𝕜 (Set.range z) := by
  set V := Submodule.span 𝕜 (Set.range z)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have hVproj := (re_inner_frameOperator_starProjection (𝕜 := 𝕜) z μ).symm
  have h1 := hle (V.starProjection μ)
  rw [hVproj] at h1
  have hv_ge : 1 ≤ ‖V.starProjection μ‖ ^ 2 := by nlinarith
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜)
    (V.starProjection μ) (μ - V.starProjection μ)
    (Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem μ)
      (V.sub_starProjection_mem_orthogonal μ))
  rw [add_sub_cancel, ← sq, ← sq, ← sq, hμ, one_pow] at hpyth
  have hsub0 : μ - V.starProjection μ = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
  rw [sub_eq_zero.1 hsub0]
  exact V.starProjection_apply_mem μ

/-- Forward direction of `isMaxOn_re_inner_frameOperator_sphere_iff`: a unit maximizer of the frame
quadratic form is an eigenvector for the largest eigenvalue. -/
private theorem isMaxOn_re_inner_frameOperator_imp {z : ι → E} {μ : E} (hμ : ‖μ‖ = 1)
    (hmax : IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ) :
    ∃ c : ℝ, frameOperator 𝕜 z μ = (c : 𝕜) • μ ∧
      ∀ (c' : ℝ) (ν : E), ν ≠ 0 → frameOperator 𝕜 z ν = (c' : 𝕜) • ν → c' ≤ c := by
  set c : ℝ := RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜
  have hle := re_inner_frameOperator_le_of_isMaxOn hmax
  refine ⟨c, ?_, fun c' ν hν hνe ↦ le_of_mul_le_mul_right
    (re_inner_eq_of_apply_eq_smul hνe ▸ hle ν) (pow_pos (norm_pos_iff.2 hν) 2)⟩
  have hc0 : 0 ≤ c := by
    rw [show c = ∑ i, ‖⟪z i, μ⟫_𝕜‖ ^ 2 from re_inner_frameOperator_apply_self z μ]; positivity
  rcases hc0.eq_or_lt with hc | hc
  · have hsum : ∑ i, ‖⟪z i, μ⟫_𝕜‖ ^ 2 = 0 := by
      rw [← re_inner_frameOperator_apply_self]; exact hc.symm
    have hzero (i : ι) : ⟪z i, μ⟫_𝕜 = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hsum i (Finset.mem_univ i)))
    simp [frameOperator_apply, hzero, ← hc]
  · set V := Submodule.span 𝕜 (Set.range z)
    have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
    have hμV : μ ∈ V := mem_span_of_re_inner_frameOperator_pos hμ hle hc
    have hSV := isSymmetric_frameOperatorRestrict (𝕜 := 𝕜) z
    set b := hSV.eigenvectorBasis rfl
    exact congrArg Subtype.val <| LinearMap.apply_eq_smul_of_re_inner_eq_of_eigenbasis
      (frameOperatorRestrict (𝕜 := 𝕜) z) b (hSV.apply_eigenvectorBasis rfl) (s := Set.univ)
      (c := c) (fun i _ ↦ by
        have hbe : frameOperator 𝕜 z (b i : E) = (hSV.eigenvalues rfl i : 𝕜) • (b i : E) :=
          congrArg Subtype.val (hSV.apply_eigenvectorBasis rfl i)
        have hbi := hle (b i : E)
        rw [re_inner_eq_of_apply_eq_smul hbe, show ‖(b i : E)‖ = 1 from b.orthonormal.left i,
          one_pow, mul_one, mul_one] at hbi
        exact hbi)
      (by simp) (x := ⟨μ, hμV⟩) (by change c = c * ‖μ‖ ^ 2; rw [hμ, one_pow, mul_one])

/-- Backward direction of `isMaxOn_re_inner_frameOperator_sphere_iff`: a unit eigenvector for the
largest eigenvalue maximizes the frame quadratic form on the unit sphere. -/
private theorem isMaxOn_re_inner_frameOperator_of_eigenvector {z : ι → E} {μ : E} (hμ : ‖μ‖ = 1)
    {c : ℝ} (heig : frameOperator 𝕜 z μ = (c : 𝕜) • μ)
    (htop : ∀ (c' : ℝ) (ν : E), ν ≠ 0 → frameOperator 𝕜 z ν = (c' : 𝕜) • ν → c' ≤ c) :
    IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ := by
  have hμval : RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜 = c := by
    rw [re_inner_eq_of_apply_eq_smul heig, hμ, one_pow, mul_one]
  have hc0 : 0 ≤ c := by rw [← hμval, re_inner_frameOperator_apply_self]; positivity
  set V := Submodule.span 𝕜 (Set.range z)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have hSV := isSymmetric_frameOperatorRestrict (𝕜 := 𝕜) z
  set b := hSV.eigenvectorBasis rfl
  intro w hw
  change RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜 ≤ RCLike.re ⟪frameOperator 𝕜 z μ, μ⟫_𝕜
  have hproj : RCLike.re ⟪frameOperator 𝕜 z (V.starProjection w), V.starProjection w⟫_𝕜 ≤
      c * ‖V.starProjection w‖ ^ 2 :=
    LinearMap.re_inner_le_of_eigenbasis (frameOperatorRestrict (𝕜 := 𝕜) z) b
      (hSV.apply_eigenvectorBasis rfl) (s := Set.univ) (fun i _ ↦
        htop (hSV.eigenvalues rfl i) (b i : E) (fun h ↦ b.orthonormal.ne_zero i (Subtype.ext h))
          (congrArg Subtype.val (hSV.apply_eigenvectorBasis rfl i))) (by simp)
  have hnorm : ‖V.starProjection w‖ ^ 2 ≤ 1 := by
    have hle := (V.norm_starProjection_apply_le w).trans_eq (mem_sphere_zero_iff_norm.1 hw)
    nlinarith [norm_nonneg (V.starProjection w)]
  rw [hμval, re_inner_frameOperator_starProjection z w]
  exact hproj.trans (mul_le_of_le_one_right hc0 hnorm)

/-- **Rayleigh characterization for finite-family frame operators.** On any inner product space
(not necessarily finite-dimensional or complete), a unit vector `μ` maximizes
`w ↦ Re ⟪frameOperator 𝕜 z w, w⟫` over the unit sphere iff `μ` is an eigenvector of
`frameOperator 𝕜 z` for its largest eigenvalue. -/
theorem isMaxOn_re_inner_frameOperator_sphere_iff (z : ι → E) {μ : E} (hμ : ‖μ‖ = 1) :
    IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ ↔
      ∃ c : ℝ, frameOperator 𝕜 z μ = (c : 𝕜) • μ ∧
        ∀ (c' : ℝ) (ν : E), ν ≠ 0 → frameOperator 𝕜 z ν = (c' : 𝕜) • ν → c' ≤ c :=
  ⟨isMaxOn_re_inner_frameOperator_imp hμ, fun ⟨_, heig, htop⟩ ↦
    isMaxOn_re_inner_frameOperator_of_eigenvector hμ heig htop⟩

/-- **Existence of a unit maximizer for a finite-family frame operator.** In any nontrivial inner
product space, the quadratic form of `frameOperator 𝕜 z` attains its maximum on the unit sphere. -/
theorem exists_isMaxOn_re_inner_frameOperator_sphere [Nontrivial E] (z : ι → E) :
    ∃ μ ∈ sphere (0 : E) 1,
      IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜) (sphere 0 1) μ := by
  set V := Submodule.span 𝕜 (Set.range z)
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range z)
  rcases eq_or_ne (Module.finrank 𝕜 V) 0 with h0 | h0
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hzero (w : E) : frameOperator 𝕜 z w = 0 :=
      (Submodule.mem_bot 𝕜).1 (Submodule.finrank_eq_zero.1 h0 ▸ frameOperator_mem_span z w)
    exact ⟨(‖x‖ : 𝕜)⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx), fun w _ ↦ by
      change RCLike.re ⟪frameOperator 𝕜 z w, w⟫_𝕜 ≤ RCLike.re ⟪frameOperator 𝕜 z _ , _⟫_𝕜
      simp [hzero]⟩
  · have hpos : 0 < Module.finrank 𝕜 V := Nat.pos_of_ne_zero h0
    have hSV := isSymmetric_frameOperatorRestrict (𝕜 := 𝕜) z
    set lam₀ := hSV.eigenvalues rfl ⟨0, hpos⟩
    set μ : E := (hSV.eigenvectorBasis rfl ⟨0, hpos⟩ : E)
    have hμ : ‖μ‖ = 1 := (hSV.eigenvectorBasis rfl).orthonormal.left ⟨0, hpos⟩
    have hμeig : frameOperator 𝕜 z μ = (lam₀ : 𝕜) • μ :=
      congrArg Subtype.val (hSV.apply_eigenvectorBasis rfl ⟨0, hpos⟩)
    have hlam₀ : 0 ≤ lam₀ := by
      have h := re_inner_eq_of_apply_eq_smul hμeig
      rw [hμ, one_pow, mul_one, re_inner_frameOperator_apply_self] at h
      rw [← h]; positivity
    refine ⟨μ, mem_sphere_zero_iff_norm.2 hμ,
      isMaxOn_re_inner_frameOperator_of_eigenvector hμ hμeig fun c' ν hν hνe ↦ ?_⟩
    rcases le_or_gt c' 0 with hc' | hc'
    · exact hc'.trans hlam₀
    · have hνV : ν ∈ V := by
        rw [show ν = ((c'⁻¹ : ℝ) : 𝕜) • frameOperator 𝕜 z ν by
          rw [hνe, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hc'.ne', RCLike.ofReal_one,
            one_smul]]
        exact V.smul_mem _ (frameOperator_mem_span z ν)
      have hle := hSV.re_inner_apply_self_le_eigenvalues_zero_mul_norm_sq rfl hpos ⟨ν, hνV⟩
      rw [re_inner_eq_of_apply_eq_smul (Subtype.ext hνe)] at hle
      exact le_of_mul_le_mul_right hle (pow_pos (norm_pos_iff.2 hν) 2)

end FrameMax

/-! ### Planar full Procrustes mean -/

section Mean

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For an arbitrary family `z : ι → E` and a unit vector `w`, the sum of squared planar full
Procrustes distances is `card ι - Re ⟪frameOperator ℂ u w, w⟫_ℂ` for the normalized family
`u i = ‖z i‖⁻¹ • z i`. -/
private theorem sum_planarFullProcrustesDistSq_eq_sub_normalized (z : ι → E) {w : E}
    (hw : ‖w‖ = 1) :
    ∑ i, planarFullProcrustesDistSq (z i) w =
      (Fintype.card ι : ℝ) -
        RCLike.re ⟪frameOperator ℂ (fun i ↦ ((‖z i‖⁻¹ : ℝ) : ℂ) • z i) w, w⟫_ℂ := by
  rw [re_inner_frameOperator_apply_self]
  have hterm (i : ι) : planarFullProcrustesDistSq (z i) w =
      1 - ‖⟪((‖z i‖⁻¹ : ℝ) : ℂ) • z i, w⟫_ℂ‖ ^ 2 := by
    rw [planarFullProcrustesDistSq_eq, hw, one_pow, inner_smul_left, norm_mul, RCLike.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow,
      inv_mul_eq_div]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Minimizing `∑ i, planarFullProcrustesDistSq (z i) w` over the unit sphere is equivalent to
maximizing `Re ⟪frameOperator ℂ u w, w⟫_ℂ` for `u i = ‖z i‖⁻¹ • z i`. -/
private theorem isMinOn_sum_planarFullProcrustesDistSq_iff_isMaxOn_normalized (z : ι → E)
    {μ : E} (hμ : ‖μ‖ = 1) :
    IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ ↔
      IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator ℂ (fun i ↦ ((‖z i‖⁻¹ : ℝ) : ℂ) • z i) w, w⟫_ℂ)
        (sphere 0 1) μ := by
  refine forall₂_congr fun w hw ↦ ?_
  change (∑ i, planarFullProcrustesDistSq (z i) μ ≤ ∑ i, planarFullProcrustesDistSq (z i) w) ↔ _
  rw [sum_planarFullProcrustesDistSq_eq_sub_normalized z hμ,
    sum_planarFullProcrustesDistSq_eq_sub_normalized z (mem_sphere_zero_iff_norm.1 hw)]
  exact sub_le_sub_iff_left _

/-- For unit configurations `z i` and a unit vector `w`, the sum of squared planar full Procrustes
distances is `card ι - Re ⟪frameOperator ℂ z w, w⟫_ℂ`. -/
theorem sum_planarFullProcrustesDistSq_eq {z : ι → E} (hz : ∀ i, ‖z i‖ = 1) {w : E} (hw : ‖w‖ = 1) :
    ∑ i, planarFullProcrustesDistSq (z i) w =
      (Fintype.card ι : ℝ) - RCLike.re ⟪frameOperator ℂ z w, w⟫_ℂ := by
  simpa [hz] using sum_planarFullProcrustesDistSq_eq_sub_normalized z hw

/-- **Characterization of the planar full Procrustes mean.** For unit configurations `z : ι → E`,
a unit vector `μ` minimizes `w ↦ ∑ i, planarFullProcrustesDistSq (z i) w` over the unit sphere if
and only if `μ` is an eigenvector of `S = ∑ i, z i z i*` (`w ↦ ∑ i, ⟪z i, w⟫_ℂ • z i`) for its
largest eigenvalue (Dryden–Mardia, Result 3.2, p. 44). -/
theorem isMinOn_sum_planarFullProcrustesDistSq_iff {z : ι → E} (hz : ∀ i, ‖z i‖ = 1)
    {μ : E} (hμ : ‖μ‖ = 1) :
    IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ ↔
      ∃ c : ℝ, (∑ i, ⟪z i, μ⟫_ℂ • z i) = (c : ℂ) • μ ∧
        ∀ (c' : ℝ) (ν : E), ν ≠ 0 → (∑ i, ⟪z i, ν⟫_ℂ • z i) = (c' : ℂ) • ν → c' ≤ c := by
  have hiff := isMinOn_sum_planarFullProcrustesDistSq_iff_isMaxOn_normalized z hμ
  simp only [hz, inv_one, Complex.ofReal_one, one_smul] at hiff
  rw [hiff, isMaxOn_re_inner_frameOperator_sphere_iff (𝕜 := ℂ) z hμ]
  simp only [frameOperator_apply, Complex.coe_algebraMap]

/-- **The planar full Procrustes mean.** For unit configurations `z : ι → E`:
1. `planarFullProcrustesDistSq (z i) w = 1 - ‖⟪z i, w⟫_ℂ‖ ^ 2` for every unit `w` and every `i`;
2. a unit vector `μ` minimizes `w ↦ ∑ i, planarFullProcrustesDistSq (z i) w` over the unit sphere
   if and only if `μ` is an eigenvector of `S = ∑ i, z i z i*` for its largest eigenvalue
   (Dryden–Mardia, Result 3.2, p. 44, and Result 4.3, p. 68). -/
theorem planarFullProcrustesMean (z : ι → E) (hz : ∀ i, ‖z i‖ = 1) :
    (∀ w, ‖w‖ = 1 → ∀ i, planarFullProcrustesDistSq (z i) w = 1 - ‖⟪z i, w⟫_ℂ‖ ^ 2) ∧
    ∀ μ, ‖μ‖ = 1 →
      (IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ ↔
        ∃ c : ℝ, (∑ i, ⟪z i, μ⟫_ℂ • z i) = (c : ℂ) • μ ∧
          ∀ (c' : ℝ) (ν : E), ν ≠ 0 →
            (∑ i, ⟪z i, ν⟫_ℂ • z i) = (c' : ℂ) • ν → c' ≤ c) :=
  ⟨fun _ hw i ↦ planarFullProcrustesDistSq_eq_one_sub (hz i) hw,
    fun _ hμ ↦ isMinOn_sum_planarFullProcrustesDistSq_iff hz hμ⟩

/-- **Existence of a planar full Procrustes mean.** In any nontrivial complex inner product space,
any finite family of configurations admits a unit minimizer of the sum of squared planar full
Procrustes distances. -/
theorem exists_isMinOn_sum_planarFullProcrustesDistSq [Nontrivial E] (z : ι → E) :
    ∃ μ ∈ sphere (0 : E) 1,
      IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ := by
  obtain ⟨μ, hμ, hmax⟩ := exists_isMaxOn_re_inner_frameOperator_sphere (𝕜 := ℂ)
    (fun i ↦ ((‖z i‖⁻¹ : ℝ) : ℂ) • z i)
  exact ⟨μ, hμ, (isMinOn_sum_planarFullProcrustesDistSq_iff_isMaxOn_normalized z
    (mem_sphere_zero_iff_norm.1 hμ)).2 hmax⟩

/-- In finite dimension `d > 0`, a unit vector `μ` is a planar full Procrustes mean iff it is an
eigenvector of `frameOperator ℂ z` for its largest sorted eigenvalue `lam₀`. -/
theorem isMinOn_sum_planarFullProcrustesDistSq_iff_apply_eq_eigenvalues_zero
    [FiniteDimensional ℂ E] {d : ℕ} (hd : Module.finrank ℂ E = d) (h0 : 0 < d)
    {z : ι → E} (hz : ∀ i, ‖z i‖ = 1) {μ : E} (hμ : ‖μ‖ = 1) :
    IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ ↔
      frameOperator ℂ z μ =
        (((isSymmetric_frameOperator z).eigenvalues hd ⟨0, h0⟩ : ℝ) : ℂ) • μ := by
  have hS := isSymmetric_frameOperator (𝕜 := ℂ) z
  set lam₀ := hS.eigenvalues hd ⟨0, h0⟩
  have hbound : ∀ (c' : ℝ) (ν : E), ν ≠ 0 → frameOperator ℂ z ν = (algebraMap ℝ ℂ c') • ν →
      c' ≤ lam₀ := fun c' ν hν hνe ↦ by
    have hle := hS.re_inner_apply_self_le_eigenvalues_zero_mul_norm_sq hd h0 ν
    rw [re_inner_eq_of_apply_eq_smul hνe] at hle
    exact le_of_mul_le_mul_right hle (pow_pos (norm_pos_iff.2 hν) 2)
  rw [isMinOn_sum_planarFullProcrustesDistSq_iff hz hμ]
  constructor
  · rintro ⟨c, hc, htop⟩
    have hc' : frameOperator ℂ z μ = (algebraMap ℝ ℂ c) • μ := by
      simpa [frameOperator_apply, Complex.coe_algebraMap] using hc
    have hbe := hS.apply_eigenvectorBasis hd ⟨0, h0⟩
    rw [frameOperator_apply] at hbe
    have hlam_le : lam₀ ≤ c :=
      htop lam₀ (hS.eigenvectorBasis hd ⟨0, h0⟩)
        ((hS.eigenvectorBasis hd).orthonormal.ne_zero ⟨0, h0⟩) hbe
    rw [← le_antisymm (hbound c μ (norm_ne_zero_iff.1 (hμ ▸ one_ne_zero)) hc') hlam_le]
    simpa [frameOperator_apply] using hc
  · intro heig
    refine ⟨lam₀, by simpa [frameOperator_apply] using heig, fun c' ν hν hνe ↦
      hbound c' ν hν (by simpa [frameOperator_apply, Complex.coe_algebraMap] using hνe)⟩

/-- Every planar full Procrustes mean of a family containing at least one nonzero configuration
lies in the complex span of the configurations (since its normalized Rayleigh value is at least
`1 > 0`). -/
theorem mem_span_of_isMinOn_sum_planarFullProcrustesDistSq {z : ι → E} (hne : ∃ i, z i ≠ 0)
    {μ : E} (hμ : ‖μ‖ = 1)
    (hmin : IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ) :
    μ ∈ Submodule.span ℂ (Set.range z) := by
  set u : ι → E := fun i ↦ ((‖z i‖⁻¹ : ℝ) : ℂ) • z i
  have hmax := (isMinOn_sum_planarFullProcrustesDistSq_iff_isMaxOn_normalized z hμ).1 hmin
  obtain ⟨i₀, hi₀ne⟩ := hne
  have hu₀ : ‖u i₀‖ = 1 := by
    simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hi₀ne)]
  have hle : RCLike.re ⟪frameOperator ℂ u (u i₀), u i₀⟫_ℂ ≤
      RCLike.re ⟪frameOperator ℂ u μ, μ⟫_ℂ := hmax (mem_sphere_zero_iff_norm.2 hu₀)
  have hi₀ : (1 : ℝ) ≤ RCLike.re ⟪frameOperator ℂ u (u i₀), u i₀⟫_ℂ := by
    rw [re_inner_frameOperator_apply_self]
    have hterm : ‖⟪u i₀, u i₀⟫_ℂ‖ ^ 2 = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀]; simp
    exact hterm ▸ Finset.single_le_sum (f := fun i ↦ ‖⟪u i, u i₀⟫_ℂ‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have hmem := mem_span_of_re_inner_frameOperator_pos hμ
    (re_inner_frameOperator_le_of_isMaxOn hmax) (by linarith)
  have hsub : Submodule.span ℂ (Set.range u) ≤ Submodule.span ℂ (Set.range z) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact hsub hmem

end Mean

/-! ### Centred planar configurations and complex projective shape space -/

section ShapeSpace

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The complex subspace of centred planar configurations of landmarks indexed by `ι`: vectors
in `EuclideanSpace ℂ ι` whose coordinates sum to `0`. -/
def planarCenteredSubspace : Submodule ℂ (EuclideanSpace ℂ ι) where
  carrier := {z | ∑ i, z i = 0}
  add_mem' {x y} hx hy := by
    change ∑ i, (x + y) i = 0
    simp [Finset.sum_add_distrib, show ∑ i, x i = 0 from hx, show ∑ i, y i = 0 from hy]
  zero_mem' := by change ∑ i : ι, (0 : EuclideanSpace ℂ ι) i = 0; simp
  smul_mem' c {x} hx := by
    change ∑ i, (c • x) i = 0
    simp [← Finset.mul_sum, show ∑ i, x i = 0 from hx]

/-- A configuration belongs to `planarCenteredSubspace ι` iff its coordinates sum to `0`. -/
@[simp]
theorem mem_planarCenteredSubspace_iff {z : EuclideanSpace ℂ ι} :
    z ∈ planarCenteredSubspace ι ↔ ∑ i, z i = 0 :=
  Iff.rfl

/-- The complex dimension of the space of centred planar configurations of `k` landmarks is
`card ι - 1` (so its projectivization is `ℂP^{k-2}` for `k ≥ 2`). -/
theorem finrank_planarCenteredSubspace (ι : Type*) [Fintype ι] :
    Module.finrank ℂ (planarCenteredSubspace ι) = Fintype.card ι - 1 := by
  classical
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · have : Subsingleton (planarCenteredSubspace ι) := inferInstance
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero]
  · let f : EuclideanSpace ℂ ι →ₗ[ℂ] ℂ :=
      { toFun := fun z ↦ ∑ i, z i
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [← Finset.mul_sum] }
    have hker : LinearMap.ker f = planarCenteredSubspace ι := by
      ext z; rfl
    have hrange : LinearMap.range f = ⊤ := by
      refine eq_top_iff.2 fun c _ ↦ ⟨EuclideanSpace.single i₀ c, ?_⟩
      change ∑ i, EuclideanSpace.single i₀ c i = c
      simp
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, hker, finrank_top, Module.finrank_self, finrank_euclideanSpace] at hrn
    omega

variable (ι) in
/-- Unitary identification of `planarCenteredSubspace ι` with
`EuclideanSpace ℂ (Fin (Fintype.card ι - 1))` (Helmert coordinates). -/
def planarCenteredSubspaceEquiv :
    planarCenteredSubspace ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Fintype.card ι - 1)) :=
  (stdOrthonormalBasis ℂ (planarCenteredSubspace ι)).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (finrank_planarCenteredSubspace ι)))

/-- The planar shape of a nonzero centred configuration `z`, viewed as a point of the complex
projective space `ℙ ℂ (planarCenteredSubspace ι)`. -/
def planarShape (z : EuclideanSpace ℂ ι) (hzc : ∑ i, z i = 0) (hz : z ≠ 0) :
    ℙ ℂ (planarCenteredSubspace ι) :=
  Projectivization.mk ℂ ⟨z, hzc⟩ (by simpa [Subtype.ext_iff] using hz)

/-- Two nonzero centred planar configurations represent the same point of projective shape space
if and only if they differ by a nonzero complex factor (rotation and positive scaling). -/
theorem planarShape_eq_iff {z w : EuclideanSpace ℂ ι}
    (hzc : ∑ i, z i = 0) (hz : z ≠ 0) (hwc : ∑ i, w i = 0) (hw : w ≠ 0) :
    planarShape z hzc hz = planarShape w hwc hw ↔ ∃ β : ℂˣ, (β : ℂ) • w = z := by
  rw [planarShape, planarShape, Projectivization.mk_eq_mk_iff]
  exact exists_congr fun β ↦ Subtype.ext_iff

/-- Two nonzero centred planar configurations represent the same planar shape iff their squared
planar full Procrustes distance vanishes. -/
theorem planarShape_eq_iff_planarFullProcrustesDistSq_eq_zero {z w : EuclideanSpace ℂ ι}
    (hzc : ∑ i, z i = 0) (hz : z ≠ 0) (hwc : ∑ i, w i = 0) (hw : w ≠ 0) :
    planarShape z hzc hz = planarShape w hwc hw ↔ planarFullProcrustesDistSq w z = 0 := by
  rw [planarShape_eq_iff, planarFullProcrustesDistSq_eq_zero_iff w z]
  constructor
  · rintro ⟨β, hβ⟩
    exact ⟨β, hβ.symm⟩
  · rintro ⟨β, hβ⟩
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hβ
      exact hz hβ
    exact ⟨Units.mk0 β hβ0, hβ.symm⟩

/-- Every point of planar shape space `ℙ ℂ (planarCenteredSubspace ι)` is represented by a centred
unit configuration (pre-shape). -/
theorem exists_unit_planarShape_eq (p : ℙ ℂ (planarCenteredSubspace ι)) :
    ∃ (z : EuclideanSpace ℂ ι) (hzc : ∑ i, z i = 0) (hz : ‖z‖ = 1),
      planarShape z hzc (norm_ne_zero_iff.1 (hz ▸ one_ne_zero)) = p := by
  induction p using Projectivization.ind with
  | h v hv =>
    have hv0 : (v : EuclideanSpace ℂ ι) ≠ 0 := fun h ↦ hv (Subtype.ext h)
    set a : ℂ := ((‖(v : EuclideanSpace ℂ ι)‖⁻¹ : ℝ) : ℂ)
    set z : EuclideanSpace ℂ ι := a • (v : EuclideanSpace ℂ ι)
    have hzc : ∑ i, z i = 0 := (planarCenteredSubspace ι).smul_mem a v.property
    have hz1 : ‖z‖ = 1 := by
      simp only [z, a, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    refine ⟨z, hzc, hz1, ?_⟩
    rw [planarShape, Projectivization.mk_eq_mk_iff']
    exact ⟨a, Subtype.ext rfl⟩

variable (ι) in
/-- **Planar shape space as `ℂP^{k-2}`.** The Helmert isometry `planarCenteredSubspaceEquiv ι`
identifies the planar shape space `ℙ ℂ (planarCenteredSubspace ι)` bijectively with
`ℙ ℂ (EuclideanSpace ℂ (Fin (Fintype.card ι - 1)))` (Dryden–Mardia, Result 4.3, p. 68). -/
def planarShapeSpaceEquiv :
    ℙ ℂ (planarCenteredSubspace ι) ≃ ℙ ℂ (EuclideanSpace ℂ (Fin (Fintype.card ι - 1))) where
  toFun := Projectivization.map (planarCenteredSubspaceEquiv ι).toLinearMap
    (planarCenteredSubspaceEquiv ι).injective
  invFun := Projectivization.map (planarCenteredSubspaceEquiv ι).symm.toLinearMap
    (planarCenteredSubspaceEquiv ι).symm.injective
  left_inv p := by
    induction p using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]
  right_inv q := by
    induction q using Projectivization.ind with
    | h v hv => simp [Projectivization.map_mk]

/-- Every planar full Procrustes mean of a family of centred configurations containing at least
one nonzero configuration is automatically centred. -/
theorem mem_planarCenteredSubspace_of_isMinOn {κ : Type*} [Fintype κ]
    {z : κ → EuclideanSpace ℂ ι} (hne : ∃ j, z j ≠ 0) (hzc : ∀ j, ∑ i, z j i = 0)
    {μ : EuclideanSpace ℂ ι} (hμ : ‖μ‖ = 1)
    (hmin : IsMinOn (fun w ↦ ∑ j, planarFullProcrustesDistSq (z j) w) (sphere 0 1) μ) :
    μ ∈ planarCenteredSubspace ι := by
  have hle : Submodule.span ℂ (Set.range z) ≤ planarCenteredSubspace ι :=
    Submodule.span_le.2 fun _ ⟨j, hj⟩ ↦ hj ▸ hzc j
  exact hle (mem_span_of_isMinOn_sum_planarFullProcrustesDistSq hne hμ hmin)

/-- For a family of centred configurations containing at least one nonzero configuration, a
configuration `μ` minimizes the sum of squared planar full Procrustes distances over the centred
pre-shape sphere iff it minimizes it over the entire unit sphere of `EuclideanSpace ℂ ι`. -/
theorem isMinOn_planarCenteredSubspace_iff {κ : Type*} [Fintype κ]
    {z : κ → EuclideanSpace ℂ ι} (hne : ∃ j, z j ≠ 0) (hzc : ∀ j, ∑ i, z j i = 0)
    (μ : EuclideanSpace ℂ ι) :
    IsMinOn (fun w ↦ ∑ j, planarFullProcrustesDistSq (z j) w)
        ((planarCenteredSubspace ι : Set (EuclideanSpace ℂ ι)) ∩ sphere 0 1) μ ↔
      IsMinOn (fun w ↦ ∑ j, planarFullProcrustesDistSq (z j) w) (sphere 0 1) μ := by
  refine ⟨fun hmin w hw ↦ ?_, fun hmin w hw ↦ hmin hw.right⟩
  have : Nontrivial (EuclideanSpace ℂ ι) := by
    obtain ⟨j₀, hj₀⟩ := hne
    exact ⟨⟨z j₀, 0, hj₀⟩⟩
  obtain ⟨ν, hνs, hνmin⟩ := exists_isMinOn_sum_planarFullProcrustesDistSq z
  have hνc : ν ∈ planarCenteredSubspace ι :=
    mem_planarCenteredSubspace_of_isMinOn hne hzc (mem_sphere_zero_iff_norm.1 hνs) hνmin
  exact (hmin ⟨hνc, hνs⟩).trans (hνmin hw)

end ShapeSpace

/-! ### Concrete checks and sharpness examples -/

section Checks

/-- Rotating by `π / 2` (multiplication by `i`) gives squared planar full Procrustes distance
`0`. -/
example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] (z : E) :
    planarFullProcrustesDistSq z (Complex.I • z) = 0 := by
  rw [planarFullProcrustesDistSq_smul_right, planarFullProcrustesDistSq_self, mul_zero]

/-- Scaling by `2` gives squared planar full Procrustes distance `0`, whereas every pure rotation
leaves distance `1` for a unit vector `z`. -/
example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {z : E} (hz : ‖z‖ = 1) :
    planarFullProcrustesDistSq z ((2 : ℂ) • z) = 0 ∧
      ∀ c : ℂ, ‖c‖ = 1 → 1 ≤ ‖(2 : ℂ) • z - c • z‖ := by
  refine ⟨by rw [planarFullProcrustesDistSq_smul_right, planarFullProcrustesDistSq_self, mul_zero],
    fun c hc ↦ ?_⟩
  rw [← sub_smul, norm_smul, hz, mul_one]
  have htri : ‖(2 : ℂ)‖ ≤ ‖(2 : ℂ) - c‖ + ‖c‖ := norm_le_norm_sub_add (2 : ℂ) c
  rw [hc, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
  linarith

/-- Orthogonal unit vectors have squared planar full Procrustes distance `1`. -/
example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {z w : E}
    (hw : ‖w‖ = 1) (horth : ⟪z, w⟫_ℂ = 0) :
    planarFullProcrustesDistSq z w = 1 := by
  rw [planarFullProcrustesDistSq_of_inner_eq_zero horth, hw, one_pow]

/-- **Sharpness of the unit-norm hypothesis `hz`** in `planarFullProcrustesMean`: with
`z₀ = 2 • e₀` (`‖z₀‖ = 2 ≠ 1`) and `z₁ = e₁` (`‖z₁‖ = 1`) in `ℂ²`, the unit vector `e₁` minimizes
`w ↦ ∑ i, planarFullProcrustesDistSq (z i) w` over the unit sphere (the sum is identically `1`),
yet `e₁` is not an eigenvector of `S = ∑ i, z i z i*` for its largest eigenvalue (`4 > 1`). -/
example :
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    let z : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![(2 : ℂ) • e 0, e 1]
    IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) (e 1) ∧
      ¬ ∃ c : ℝ, (∑ i, ⟪z i, e 1⟫_ℂ • z i) = (c : ℂ) • e 1 ∧
        ∀ (c' : ℝ) (ν : EuclideanSpace ℂ (Fin 2)), ν ≠ 0 →
          (∑ i, ⟪z i, ν⟫_ℂ • z i) = (c' : ℂ) • ν → c' ≤ c := by
  intro e z
  have he (i j : Fin 2) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 e.orthonormal i j
  have hobj (w : EuclideanSpace ℂ (Fin 2)) (hw : ‖w‖ = 1) :
      ∑ i, planarFullProcrustesDistSq (z i) w = 1 := by
    have hsq := e.sum_sq_norm_inner_right w
    rw [hw, one_pow, Fin.sum_univ_two] at hsq
    rw [Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one,
      planarFullProcrustesDistSq_smul_left (by norm_num : (2 : ℂ) ≠ 0),
      planarFullProcrustesDistSq_eq_one_sub (e.orthonormal.left _) hw]
    linarith
  refine ⟨fun w hw ↦ ?_, fun ⟨c, hc, htop⟩ ↦ ?_⟩
  · change ∑ i, planarFullProcrustesDistSq (z i) (e 1) ≤ ∑ i, planarFullProcrustesDistSq (z i) w
    rw [hobj (e 1) (e.orthonormal.left 1), hobj w (mem_sphere_zero_iff_norm.1 hw)]
  · have he1 : (∑ i, ⟪z i, e 1⟫_ℂ • z i) = (1 : ℂ) • e 1 := by
      simp [z, Fin.sum_univ_two, inner_smul_left, he]
    have he0 : (∑ i, ⟪z i, e 0⟫_ℂ • z i) = ((4 : ℝ) : ℂ) • e 0 := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Fin.sum_univ_two]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, he, ↓reduceIte,
        h10, mul_one, smul_smul, zero_smul, add_zero]
      congr 1; rw [map_ofNat]; norm_num
    have h1c : (1 : ℂ) = (c : ℂ) := by
      simpa [e] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) (he1.symm.trans hc)
    have hc1 : c = 1 := by exact_mod_cast h1c.symm
    linarith [htop 4 (e 0) (e.orthonormal.ne_zero 0) he0]

/-- **Sharpness of the unit-norm hypothesis `‖μ‖ = 1`** in `planarFullProcrustesMean`: with three
unit configurations `z = ![e₀, e₀, e₁]` in `ℂ²`, the non-unit vector `μ = (1 / 2) • e₁` satisfies
`IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ` (value `1 / 2 ≤ 1`),
yet its eigenvalue `1` is strictly below the top eigenvalue `2`. -/
example :
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    let z : Fin 3 → EuclideanSpace ℂ (Fin 2) := ![e 0, e 0, e 1]
    let μ : EuclideanSpace ℂ (Fin 2) := ((1 / 2 : ℝ) : ℂ) • e 1
    IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ ∧
      ¬ ∃ c : ℝ, (∑ i, ⟪z i, μ⟫_ℂ • z i) = (c : ℂ) • μ ∧
        ∀ (c' : ℝ) (ν : EuclideanSpace ℂ (Fin 2)), ν ≠ 0 →
          (∑ i, ⟪z i, ν⟫_ℂ • z i) = (c' : ℂ) • ν → c' ≤ c := by
  intro e z μ
  have he (i j : Fin 2) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.1 e.orthonormal i j
  refine ⟨fun w hw ↦ ?_, fun ⟨c, hc, htop⟩ ↦ ?_⟩
  · change ∑ i, planarFullProcrustesDistSq (z i) μ ≤ ∑ i, planarFullProcrustesDistSq (z i) w
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have hsq := e.sum_sq_norm_inner_right w
    rw [hw1, one_pow, Fin.sum_univ_two] at hsq
    have h01 : planarFullProcrustesDistSq (e 0) (e 1) = 1 := by
      rw [planarFullProcrustesDistSq_of_inner_eq_zero (by simp [he]), e.orthonormal.left 1, one_pow]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [z, μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, planarFullProcrustesDistSq_smul_right,
      planarFullProcrustesDistSq_self, mul_zero, h01,
      planarFullProcrustesDistSq_eq_one_sub (e.orthonormal.left _) hw1]
    norm_num
    nlinarith [sq_nonneg ‖⟪e 0, w⟫_ℂ‖, sq_nonneg ‖⟪e 1, w⟫_ℂ‖]
  · have hμe : (∑ i, ⟪z i, μ⟫_ℂ • z i) = (1 : ℂ) • μ := by
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      rw [Fin.sum_univ_three]
      simp only [z, μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, inner_smul_right, he, h01, ↓reduceIte, mul_zero,
        zero_smul, add_zero, zero_add, mul_one, one_smul]
    have he0 : (∑ i, ⟪z i, e 0⟫_ℂ • z i) = ((2 : ℝ) : ℂ) • e 0 := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [Fin.sum_univ_three]
      simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, he, h10, ↓reduceIte, one_smul, zero_smul, add_zero]
      norm_num; module
    have hc1 : c = 1 := by
      have h : (c : ℂ) = 1 := by
        simpa [μ, e] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) (hμe.symm.trans hc)
      exact_mod_cast h
    linarith [htop 2 (e 0) (e.orthonormal.ne_zero 0) he0]

/-- **Sharpness of `∃ j, z j ≠ 0`** in `mem_planarCenteredSubspace_of_isMinOn`: for the zero
configuration `z : Fin 1 → EuclideanSpace ℂ (Fin 2)` (`z 0 = 0`), the unit basis vector `e₀`
minimizes the sum over the unit sphere, yet `e₀ ∉ planarCenteredSubspace (Fin 2)`. -/
example :
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    IsMinOn (fun w ↦ ∑ _ : Fin 1, planarFullProcrustesDistSq (0 : EuclideanSpace ℂ (Fin 2)) w)
        (sphere 0 1) (e 0) ∧
      e 0 ∉ planarCenteredSubspace (Fin 2) := by
  intro e
  refine ⟨fun w hw ↦ ?_, by simp [e]⟩
  change ∑ _ : Fin 1, planarFullProcrustesDistSq 0 (e 0) ≤
    ∑ _ : Fin 1, planarFullProcrustesDistSq 0 w
  simp [planarFullProcrustesDistSq_eq, e.orthonormal.left 0, mem_sphere_zero_iff_norm.1 hw]

end Checks

end TauCeti

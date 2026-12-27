/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.InnerProductSpace.Frame.Rayleigh
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.LinearAlgebra.Projectivization.Basic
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
finite-dimensional span of the `z i`), this characterization holds in any complex inner product
space. A planar full Procrustes mean exists in any nontrivial such space.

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

theorem planarFullProcrustesDistSq_def {E : Type*} [SeminormedAddCommGroup E] [SMul ℂ E]
    (z w : E) : planarFullProcrustesDistSq z w = ⨅ β : ℂ, ‖w - β • z‖ ^ 2 :=
  (rfl)

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Closed form of the squared planar full Procrustes distance:
`planarFullProcrustesDistSq z w = ‖w‖ ^ 2 - ‖⟪z, w⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2`. -/
theorem planarFullProcrustesDistSq_eq (z w : E) :
    planarFullProcrustesDistSq z w = ‖w‖ ^ 2 - ‖⟪z, w⟫_ℂ‖ ^ 2 / ‖z‖ ^ 2 :=
  (isLeast_range_norm_sub_smul_sq (𝕜 := ℂ) z w).csInf_eq

/-- The optimal complex scale `β = ⟪z, w⟫_ℂ / ‖z‖²` attains `planarFullProcrustesDistSq z w`. -/
theorem norm_sub_optimal_smul_sq (z w : E) :
    ‖w - (⟪z, w⟫_ℂ / (‖z‖ : ℂ) ^ 2) • z‖ ^ 2 = planarFullProcrustesDistSq z w := by
  rw [planarFullProcrustesDistSq_eq, norm_sub_smul_sq_eq_add]; simp

/-- Lower bound: `planarFullProcrustesDistSq z w ≤ ‖w - β • z‖ ^ 2` for every complex scale `β`. -/
theorem planarFullProcrustesDistSq_le (z w : E) (β : ℂ) :
    planarFullProcrustesDistSq z w ≤ ‖w - β • z‖ ^ 2 := by
  rw [planarFullProcrustesDistSq_eq]
  exact (isLeast_range_norm_sub_smul_sq (𝕜 := ℂ) z w).right ⟨β, rfl⟩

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

@[simp]
theorem planarFullProcrustesDistSq_zero_left (w : E) :
    planarFullProcrustesDistSq 0 w = ‖w‖ ^ 2 := by
  simp [planarFullProcrustesDistSq_eq]

@[simp]
theorem planarFullProcrustesDistSq_zero_right (z : E) :
    planarFullProcrustesDistSq z 0 = 0 := by
  simp [planarFullProcrustesDistSq_eq]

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
@[simp]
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
    simp

/-- For nonzero `z` and `w`, `planarFullProcrustesDistSq z w = 0` iff `z` and `w` define the same
point in complex projective space `ℙ ℂ E`. -/
theorem planarFullProcrustesDistSq_eq_zero_iff_mk_eq {z w : E} (hz : z ≠ 0) (hw : w ≠ 0) :
    planarFullProcrustesDistSq z w = 0 ↔
      Projectivization.mk ℂ z hz = Projectivization.mk ℂ w hw := by
  rw [planarFullProcrustesDistSq_eq_zero_iff z w, eq_comm, Projectivization.mk_eq_mk_iff']
  exact exists_congr fun β ↦ eq_comm

end NormedDistance

/-! ### Planar full Procrustes mean -/

section Mean

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For any family, the objective is a difference of quadratic forms, using the normalized
data (zero observations stay zero). -/
private theorem sum_planarFullProcrustesDistSq_eq_sub_normalized (z : ι → E) (w : E) :
    ∑ i, planarFullProcrustesDistSq (z i) w =
      (Fintype.card ι : ℝ) * ‖w‖ ^ 2 -
        RCLike.re ⟪frameOperator ℂ (fun i ↦ ((‖z i‖⁻¹ : ℝ) : ℂ) • z i) w, w⟫_ℂ := by
  rw [re_inner_frameOperator_apply_self]
  have hterm (i : ι) : planarFullProcrustesDistSq (z i) w =
      ‖w‖ ^ 2 - ‖⟪((‖z i‖⁻¹ : ℝ) : ℂ) • z i, w⟫_ℂ‖ ^ 2 := by
    rw [planarFullProcrustesDistSq_eq, inner_smul_left, norm_mul, RCLike.norm_conj,
      Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, mul_pow, inv_pow,
      inv_mul_eq_div]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Minimizing `∑ i, planarFullProcrustesDistSq (z i) w` over the unit sphere is equivalent to
maximizing `Re ⟪frameOperator ℂ u w, w⟫_ℂ` for `u i = ‖z i‖⁻¹ • z i`. -/
private theorem isMinOn_sum_planarFullProcrustesDistSq_iff_isMaxOn_normalized (z : ι → E)
    {μ : E} (hμ : ‖μ‖ = 1) :
    IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ ↔
      IsMaxOn (fun w ↦ RCLike.re ⟪frameOperator ℂ (fun i ↦ ((‖z i‖⁻¹ : ℝ) : ℂ) • z i) w, w⟫_ℂ)
        (sphere 0 1) μ := by
  rw [isMinOn_iff, isMaxOn_iff]
  refine forall₂_congr fun w hw ↦ ?_
  rw [sum_planarFullProcrustesDistSq_eq_sub_normalized z μ,
    sum_planarFullProcrustesDistSq_eq_sub_normalized z w, hμ, mem_sphere_zero_iff_norm.1 hw]
  exact sub_le_sub_iff_left _

/-- For unit configurations `z i` and a unit vector `w`, the sum of squared planar full Procrustes
distances is `card ι - Re ⟪frameOperator ℂ z w, w⟫_ℂ`. -/
theorem sum_planarFullProcrustesDistSq_eq {z : ι → E} (hz : ∀ i, ‖z i‖ = 1) {w : E} (hw : ‖w‖ = 1) :
    ∑ i, planarFullProcrustesDistSq (z i) w =
      (Fintype.card ι : ℝ) - RCLike.re ⟪frameOperator ℂ z w, w⟫_ℂ := by
  simpa [hz, hw] using sum_planarFullProcrustesDistSq_eq_sub_normalized z w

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

/-- For unit configurations `z : ι → E` in finite dimension `d > 0`, a unit vector `μ` is a planar
full Procrustes mean iff it is an eigenvector of `frameOperator ℂ z` for its largest sorted
eigenvalue `(isSymmetric_frameOperator z).eigenvalues hd ⟨0, h0⟩`. -/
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
    rw [LinearMap.re_inner_eq_of_apply_eq_smul hνe] at hle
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
lies in the complex span of the configurations. -/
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
  have hmem := mem_span_of_re_inner_frameOperator_pos hμ.le
    (re_inner_frameOperator_le_of_isMaxOn hmax) (by linarith)
  have hsub : Submodule.span ℂ (Set.range u) ≤ Submodule.span ℂ (Set.range z) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact hsub hmem

/-- With at least one nonzero observation, restricting the unit sphere to any subspace
containing all observations gives the same minimum test, even for a candidate outside it. -/
theorem isMinOn_sum_planarFullProcrustesDistSq_submodule_iff {K : Submodule ℂ E}
    {z : ι → E} (hne : ∃ i, z i ≠ 0) (hzK : ∀ i, z i ∈ K) (μ : E) :
    IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) ((K : Set E) ∩ sphere 0 1) μ ↔
      IsMinOn (fun w ↦ ∑ i, planarFullProcrustesDistSq (z i) w) (sphere 0 1) μ := by
  have : Nontrivial E := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨⟨z i, 0, hi⟩⟩
  obtain ⟨ν, hνs, hνmin⟩ := exists_isMinOn_sum_planarFullProcrustesDistSq z
  have hspan : Submodule.span ℂ (Set.range z) ≤ K :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hzK)
  have hνK := hspan (mem_span_of_isMinOn_sum_planarFullProcrustesDistSq hne
    (mem_sphere_zero_iff_norm.1 hνs) hνmin)
  rw [isMinOn_iff, isMinOn_iff]
  exact ⟨fun hmin _ hw ↦ (hmin ν ⟨hνK, hνs⟩).trans (hνmin hw), fun hmin w hw ↦ hmin w hw.2⟩

end Mean

/-! ### Centred planar configurations and complex projective shape space -/

section ShapeSpace

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The complex subspace of centred planar configurations of landmarks indexed by `ι`: vectors
in `EuclideanSpace ℂ ι` whose coordinates sum to `0`. -/
def planarCenteredSubspace : Submodule ℂ (EuclideanSpace ℂ ι) :=
  (singleParityCheckCode ℂ ι).comap (EuclideanSpace.equiv ι ℂ).toLinearMap

theorem planarCenteredSubspace_def (ι : Type*) [Fintype ι] :
    planarCenteredSubspace ι =
      (singleParityCheckCode ℂ ι).comap (EuclideanSpace.equiv ι ℂ).toLinearMap :=
  (rfl)

/-- A configuration belongs to `planarCenteredSubspace ι` iff its coordinates sum to `0`. -/
@[simp]
theorem mem_planarCenteredSubspace_iff {z : EuclideanSpace ℂ ι} :
    z ∈ planarCenteredSubspace ι ↔ ∑ i, z i = 0 :=
  mem_singleParityCheckCode ℂ ι

/-- The complex dimension of the space of centred planar configurations of `k` landmarks is
`card ι - 1` (so its projectivization is `ℂP^{k-2}` for `k ≥ 2`). -/
theorem finrank_planarCenteredSubspace (ι : Type*) [Fintype ι] :
    Module.finrank ℂ (planarCenteredSubspace ι) = Fintype.card ι - 1 := by
  rw [planarCenteredSubspace, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    finrank_singleParityCheckCode]

variable (ι) in
/-- Unitary identification of `planarCenteredSubspace ι` with
`EuclideanSpace ℂ (Fin (Fintype.card ι - 1))` via a noncanonical choice of orthonormal bases. -/
def planarCenteredSubspaceEquiv :
    planarCenteredSubspace ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Fintype.card ι - 1)) :=
  LinearIsometryEquiv.ofFinrankEq (𝕜 := ℂ)
    (E := planarCenteredSubspace ι) (F := EuclideanSpace ℂ (Fin (Fintype.card ι - 1)))
    ((finrank_planarCenteredSubspace ι).trans finrank_euclideanSpace_fin.symm)

theorem planarCenteredSubspaceEquiv_def (ι : Type*) [Fintype ι] :
    planarCenteredSubspaceEquiv ι = LinearIsometryEquiv.ofFinrankEq (𝕜 := ℂ)
      (E := planarCenteredSubspace ι) (F := EuclideanSpace ℂ (Fin (Fintype.card ι - 1)))
      ((finrank_planarCenteredSubspace ι).trans finrank_euclideanSpace_fin.symm) :=
  (rfl)

/-- The planar shape of a nonzero centred configuration `z`, viewed as a point of the complex
projective space `ℙ ℂ (planarCenteredSubspace ι)`. -/
def planarShape (z : EuclideanSpace ℂ ι) (hzc : ∑ i, z i = 0) (hz : z ≠ 0) :
    ℙ ℂ (planarCenteredSubspace ι) :=
  Projectivization.mk ℂ ⟨z, mem_planarCenteredSubspace_iff.2 hzc⟩
    (by simpa [Subtype.ext_iff] using hz)

theorem planarShape_def (z : EuclideanSpace ℂ ι) (hzc : ∑ i, z i = 0) (hz : z ≠ 0) :
    planarShape z hzc hz = Projectivization.mk ℂ
      (⟨z, mem_planarCenteredSubspace_iff.2 hzc⟩ : planarCenteredSubspace ι)
      (by simpa [Subtype.ext_iff] using hz) :=
  (rfl)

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
    have hzc : ∑ i, z i = 0 :=
      mem_planarCenteredSubspace_iff.1 ((planarCenteredSubspace ι).smul_mem a v.property)
    have hz1 : ‖z‖ = 1 := by
      simp only [z, a, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    refine ⟨z, hzc, hz1, ?_⟩
    rw [planarShape, Projectivization.mk_eq_mk_iff']
    exact ⟨a, Subtype.ext rfl⟩

variable (ι) in
/-- **Planar shape space as `ℂP^{k-2}`.** The isometry `planarCenteredSubspaceEquiv ι`
identifies the planar shape space `ℙ ℂ (planarCenteredSubspace ι)` bijectively with
`ℙ ℂ (EuclideanSpace ℂ (Fin (Fintype.card ι - 1)))` (Dryden–Mardia, Result 4.3, p. 68). -/
def planarShapeSpaceEquiv :
    ℙ ℂ (planarCenteredSubspace ι) ≃ ℙ ℂ (EuclideanSpace ℂ (Fin (Fintype.card ι - 1))) :=
  (planarCenteredSubspaceEquiv ι).toLinearEquiv.mapProjectivization

theorem planarShapeSpaceEquiv_def (ι : Type*) [Fintype ι] :
    planarShapeSpaceEquiv ι =
      (planarCenteredSubspaceEquiv ι).toLinearEquiv.mapProjectivization :=
  (rfl)

@[simp]
theorem planarShapeSpaceEquiv_mk (v : planarCenteredSubspace ι) (hv : v ≠ 0) :
    planarShapeSpaceEquiv ι (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (planarCenteredSubspaceEquiv ι v) (by simpa using hv) :=
  LinearEquiv.mapProjectivization_mk (planarCenteredSubspaceEquiv ι).toLinearEquiv v hv

@[simp]
theorem planarShapeSpaceEquiv_symm_mk (w : EuclideanSpace ℂ (Fin (Fintype.card ι - 1)))
    (hw : w ≠ 0) :
    (planarShapeSpaceEquiv ι).symm (Projectivization.mk ℂ w hw) =
      Projectivization.mk ℂ ((planarCenteredSubspaceEquiv ι).symm w) (by simpa using hw) := by
  rw [planarShapeSpaceEquiv_def, LinearEquiv.mapProjectivization_symm]
  exact LinearEquiv.mapProjectivization_mk (planarCenteredSubspaceEquiv ι).toLinearEquiv.symm w hw

@[simp]
theorem planarShapeSpaceEquiv_planarShape (z : EuclideanSpace ℂ ι)
    (hzc : ∑ i, z i = 0) (hz : z ≠ 0) :
    planarShapeSpaceEquiv ι (planarShape z hzc hz) =
      Projectivization.mk ℂ (planarCenteredSubspaceEquiv ι
        ⟨z, mem_planarCenteredSubspace_iff.2 hzc⟩) (by simpa [Subtype.ext_iff] using hz) := by
  rw [planarShape_def, planarShapeSpaceEquiv_mk]

/-- Every planar full Procrustes mean of a family of centred configurations containing at least
one nonzero configuration is automatically centred. -/
theorem mem_planarCenteredSubspace_of_isMinOn {κ : Type*} [Fintype κ]
    {z : κ → EuclideanSpace ℂ ι} (hne : ∃ j, z j ≠ 0) (hzc : ∀ j, ∑ i, z j i = 0)
    {μ : EuclideanSpace ℂ ι} (hμ : ‖μ‖ = 1)
    (hmin : IsMinOn (fun w ↦ ∑ j, planarFullProcrustesDistSq (z j) w) (sphere 0 1) μ) :
    μ ∈ planarCenteredSubspace ι := by
  have hle : Submodule.span ℂ (Set.range z) ≤ planarCenteredSubspace ι :=
    Submodule.span_le.2 fun _ ⟨j, hj⟩ ↦ hj ▸ mem_planarCenteredSubspace_iff.2 (hzc j)
  exact hle (mem_span_of_isMinOn_sum_planarFullProcrustesDistSq hne hμ hmin)

/-- For a family of centred configurations containing at least one nonzero configuration, a
configuration `μ` minimizes the sum of squared planar full Procrustes distances over the centred
pre-shape sphere iff it minimizes it over the entire unit sphere of `EuclideanSpace ℂ ι`. -/
theorem isMinOn_planarCenteredSubspace_iff {κ : Type*} [Fintype κ]
    {z : κ → EuclideanSpace ℂ ι} (hne : ∃ j, z j ≠ 0) (hzc : ∀ j, ∑ i, z j i = 0)
    (μ : EuclideanSpace ℂ ι) :
    IsMinOn (fun w ↦ ∑ j, planarFullProcrustesDistSq (z j) w)
        ((planarCenteredSubspace ι : Set (EuclideanSpace ℂ ι)) ∩ sphere 0 1) μ ↔
      IsMinOn (fun w ↦ ∑ j, planarFullProcrustesDistSq (z j) w) (sphere 0 1) μ :=
  isMinOn_sum_planarFullProcrustesDistSq_submodule_iff hne
    (fun j ↦ mem_planarCenteredSubspace_iff.2 (hzc j)) μ

end ShapeSpace

/-! ### Concrete checks and sharpness examples -/

section Checks

/-- Rotating by `π / 2` (multiplication by `i`) gives squared planar full Procrustes distance
`0`. -/
example {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] (z : E) :
    planarFullProcrustesDistSq z (Complex.I • z) = 0 := by
  rw [planarFullProcrustesDistSq_smul_right, planarFullProcrustesDistSq_self, mul_zero]

/-- Scaling by `2` gives squared planar full Procrustes distance `0`, whereas every pure rotation
leaves distance at least `1` for a unit vector `z`. -/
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
  refine ⟨isMinOn_iff.2 fun w hw ↦ ?_, fun ⟨c, hc, htop⟩ ↦ ?_⟩
  · rw [hobj (e 1) (e.orthonormal.left 1), hobj w (mem_sphere_zero_iff_norm.1 hw)]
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
  refine ⟨isMinOn_iff.2 fun w hw ↦ ?_, fun ⟨c, hc, htop⟩ ↦ ?_⟩
  · have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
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
  refine ⟨isMinOn_iff.2 fun w hw ↦ ?_, by simp [e]⟩
  simp [e.orthonormal.left 0, mem_sphere_zero_iff_norm.1 hw]

end Checks

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
public import Mathlib.Topology.MetricSpace.Cover
import TauCeti.Analysis.Normed.Operator.Compact.Compression
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Compact operators into a Hilbert space are almost finite-rank along a dense subspace

Let `K : X → H` be a compact operator from a normed space into an inner product space, and `D` a
dense subspace of `H`. For every `ε > 0` there is a finite orthonormal family `e₁, …, e_k` of
vectors of `D` such that the orthogonal projection `Π` onto their span almost fixes the values of
`K`:

`‖K x - Π (K x)‖ ≤ ε ‖x‖` for every `x`, where `Π y = ∑ᵢ ⟪eᵢ, y⟫ eᵢ`

(`IsCompactOperator.exists_orthonormal_norm_sub_sum_inner_smul_le`). Between Hilbert spaces, the
same holds on the other side of a compact operator `K : H → Y`, with the projection applied before
`K`:

`‖K x - K (Π x)‖ ≤ ε ‖x‖` for every `x`

(`IsCompactOperator.exists_orthonormal_norm_sub_apply_sum_inner_smul_le`), since `K - K Π` is the
adjoint of `K† - Π K†` and `K†` is compact. The image of the unit ball is
totally bounded, so it is covered by finitely many small balls; moving their centres slightly into
`D` and projecting onto the span of the moved centres gives `Π`.

The point of taking the vectors in `D` is that `D` may consist of regular objects, such as the
classes of smooth sections in an `L²` space of sections, so that `Π` is then an operator with a
smooth kernel.

The orthogonal projection onto a finite-dimensional subspace has finite rank
(`Submodule.hasFiniteRange_starProjection`), so it is compact
(`Submodule.isCompactOperator_starProjection`). Composing a compact operator into an inner product
space with such projections approximates it in operator norm
(`IsCompactOperator.exists_finset_subset_norm_sub_starProjection_span_comp_le`), so it is an
operator-norm limit of finite-rank operators (`IsCompactOperator.mem_closure_setOf_hasFiniteRange`);
neither space needs to be complete.
-/

public section

open Metric Set
open scoped InnerProductSpace

namespace IsCompactOperator

variable {𝕜 X H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Compact operators are almost fixed by projections onto finitely many vectors of a dense
subspace.** Let `K : X → H` be a compact operator into an inner product space and `D` a dense
subspace of `H`. For every `ε > 0` there is a finite orthonormal family `e` of vectors of `D` with

`‖K x - ∑ᵢ ⟪eᵢ, K x⟫ eᵢ‖ ≤ ε ‖x‖`

for every `x`: the orthogonal projection onto the span of the `eᵢ` is `ε`-close to the identity on
the range of `K`, in operator norm relative to `X`. -/
theorem exists_orthonormal_norm_sub_sum_inner_smul_le {K : X →L[𝕜] H} (hK : IsCompactOperator K)
    {D : Submodule 𝕜 H} (hD : Dense (D : Set H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (e : Fin k → H), Orthonormal 𝕜 e ∧ (∀ i, e i ∈ D) ∧
      ∀ x, ‖K x - ∑ i, ⟪e i, K x⟫_𝕜 • e i‖ ≤ ε * ‖x‖ := by
  -- Cover the image of the closed unit ball by finitely many balls of radius `ε / 2`.
  obtain ⟨N, -, hNfin, hN⟩ := exists_finite_isCover_of_totallyBounded
    (Real.toNNReal_pos.2 (half_pos hε)).ne'
    (hK.totallyBounded_image_closedBall (f := K.toLinearMap) 1)
  -- Move each centre into `D`, by less than `ε / 2`.
  have hmove : ∀ y : H, ∃ d ∈ D, dist y d < ε / 2 := fun y ↦ by
    obtain ⟨d, hyd, hd⟩ := (Metric.dense_iff.1 hD) y (ε / 2) (half_pos hε)
    exact ⟨d, hd, by simpa [dist_comm] using hyd⟩
  choose d hdD hd using hmove
  -- `U` is the span of the moved centres, a finite-dimensional subspace of `D`.
  set U : Submodule 𝕜 H := Submodule.span 𝕜 (d '' N)
  have : FiniteDimensional 𝕜 U := FiniteDimensional.span_of_finite 𝕜 (hNfin.image d)
  have hUD : U ≤ D := Submodule.span_le.2 (by rintro _ ⟨y, -, rfl⟩; exact hdD y)
  let B := stdOrthonormalBasis 𝕜 U
  refine ⟨Module.finrank 𝕜 U, fun i ↦ (B i : H), ?_, fun i ↦ hUD (B i).property, ?_⟩
  · exact B.orthonormal.comp_linearIsometry U.subtypeₗᵢ
  -- The sum is the orthogonal projection onto `U`.
  have hproj (y : H) : ∑ i, ⟪(B i : H), y⟫_𝕜 • (B i : H) = U.starProjection y := by
    simp [B.starProjection_eq_sum_rankOne, InnerProductSpace.rankOne_apply]
  simp_rw [hproj]
  -- On the unit sphere the distance to `U` is at most `ε`, through a moved centre.
  have hunit (x : X) (hx : ‖x‖ ≤ 1) : ‖K x - U.starProjection (K x)‖ ≤ ε := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 <| hN.subset_iUnion_closedBall <|
      mem_image_of_mem K (mem_closedBall_zero_iff.2 hx)
    rw [mem_closedBall, Real.coe_toNNReal _ (half_pos hε).le] at hxy
    have hdU : d y ∈ U := Submodule.subset_span (mem_image_of_mem d hy)
    calc ‖K x - U.starProjection (K x)‖ ≤ ‖K x - d y‖ := by
          rw [Submodule.starProjection_minimal]
          exact ciInf_le (f := fun z : U ↦ ‖K x - z‖) ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩
            ⟨d y, hdU⟩
      _ ≤ dist (K x) y + dist y (d y) := by rw [← dist_eq_norm]; exact dist_triangle _ _ _
      _ ≤ ε := by linarith [hd y]
  -- By homogeneity, the bound holds relative to `‖x‖`.
  have hnorm : ‖K - U.starProjection ∘L K‖ ≤ ε :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hε.le fun z hz ↦ by simpa using hunit z hz.le
  intro x
  simpa using (K - U.starProjection ∘L K).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))

/-- The orthogonal projection onto a finite-dimensional subspace has finite rank. -/
theorem _root_.Submodule.hasFiniteRange_starProjection (U : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 U] : (U.starProjection : H →ₗ[𝕜] H).HasFiniteRange := by
  rw [LinearMap.HasFiniteRange, Submodule.range_starProjection]
  exact Module.Finite.iff_fg.mp inferInstance

/-- The orthogonal projection onto a finite-dimensional subspace is a compact operator. -/
theorem _root_.Submodule.isCompactOperator_starProjection (U : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 U] : IsCompactOperator U.starProjection :=
  U.hasFiniteRange_starProjection.isCompactOperator

/-- A compact operator from a normed space into an inner product space is an operator-norm limit
of finite-rank operators. -/
theorem mem_closure_setOf_hasFiniteRange {K : X →L[𝕜] H} (hK : IsCompactOperator K) :
    K ∈ closure {T : X →L[𝕜] H | (T : X →ₗ[𝕜] H).HasFiniteRange} := by
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨s, -, hs⟩ :=
    hK.exists_finset_subset_norm_sub_starProjection_span_comp_le dense_univ (half_pos hε)
  refine ⟨(Submodule.span 𝕜 (s : Set H)).starProjection ∘L K,
    (Submodule.span 𝕜 (s : Set H)).hasFiniteRange_starProjection.comp_right _, ?_⟩
  rw [dist_eq_norm]
  exact hs.trans_lt (half_lt_self hε)

/-- **Compact operators are almost unchanged by first projecting onto finitely many vectors of a
dense subspace.** Let `K : H → Y` be a compact operator between Hilbert spaces and `D` a dense
subspace of `H`. For every `ε > 0` there is a finite orthonormal family `e` of vectors of `D` with

`‖K x - K (∑ᵢ ⟪eᵢ, x⟫ eᵢ)‖ ≤ ε ‖x‖`

for every `x`: composing `K` with the orthogonal projection onto the span of the `eᵢ` changes it by
at most `ε` in operator norm. -/
theorem exists_orthonormal_norm_sub_apply_sum_inner_smul_le {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace 𝕜 Y] [CompleteSpace Y] [CompleteSpace H] {K : H →L[𝕜] Y}
    (hK : IsCompactOperator K) {D : Submodule 𝕜 H} (hD : Dense (D : Set H)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (k : ℕ) (e : Fin k → H), Orthonormal 𝕜 e ∧ (∀ i, e i ∈ D) ∧
      ∀ x, ‖K x - K (∑ i, ⟪e i, x⟫_𝕜 • e i)‖ ≤ ε * ‖x‖ := by
  obtain ⟨k, e, he, heD, hKe⟩ := hK.adjoint.exists_orthonormal_norm_sub_sum_inner_smul_le hD hε
  refine ⟨k, e, he, heD, fun x ↦ ?_⟩
  set z := x - ∑ i, ⟪e i, x⟫_𝕜 • e i
  -- The map `x ↦ x - ∑ᵢ ⟪eᵢ, x⟫ eᵢ` is symmetric.
  have hsymm (y : H) : ⟪y, z⟫_𝕜 = ⟪y - ∑ i, ⟪e i, y⟫_𝕜 • e i, x⟫_𝕜 := by
    simp only [z, inner_sub_left, inner_sub_right, inner_sum, sum_inner, inner_smul_right,
      inner_smul_left, inner_conj_symm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  -- `‖K z‖² = ⟪K† K z, z⟫ = ⟪K† K z - Π K† K z, x⟫ ≤ ε ‖K z‖ ‖x‖`.
  have hz : ‖K z‖ ^ 2 ≤ ε * ‖K z‖ * ‖x‖ := by
    calc ‖K z‖ ^ 2 = RCLike.re ⟪K z, K z⟫_𝕜 := (inner_self_eq_norm_sq _).symm
      _ = RCLike.re ⟪K.adjoint (K z), z⟫_𝕜 := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ ≤ ‖⟪K.adjoint (K z) - ∑ i, ⟪e i, K.adjoint (K z)⟫_𝕜 • e i, x⟫_𝕜‖ := by
          rw [hsymm]; exact RCLike.re_le_norm _
      _ ≤ ‖K.adjoint (K z) - ∑ i, ⟪e i, K.adjoint (K z)⟫_𝕜 • e i‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ ε * ‖K z‖ * ‖x‖ := by gcongr; exact hKe _
  have hKz : ‖K z‖ ≤ ε * ‖x‖ := by
    rcases (norm_nonneg (K z)).eq_or_lt with h | h
    · rw [← h]; positivity
    · nlinarith
  simpa [z, map_sub] using hKz

end IsCompactOperator

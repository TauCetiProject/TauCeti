/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Projection.Nested

/-!
# Nested models, coefficient of determination, and linearly constrained least squares

This file develops the geometric theory of the coefficient of determination `R²` for nested linear
models and linearly constrained least squares in inner product spaces.

## Coefficient of determination `R²`

For nested subspaces `L₀ ≤ L` of an inner product space admitting orthogonal projections,
`TauCeti.Analysis.InnerProductSpace.Projection.Nested` identifies the projection difference
`P_L - P_{L₀}` with the orthogonal projection onto `L₀ᗮ ⊓ L` and gives the Pythagorean
decomposition `‖y - P_{L₀} y‖² = ‖y - P_L y‖² + ‖P_L y - P_{L₀} y‖²`.

The coefficient of determination
`Submodule.coeffOfDetermination L L₀ y = ‖P_L y - P_{L₀} y‖² / ‖y - P_{L₀} y‖²` lies in `[0, 1]`,
equals `1 - ‖y - P_L y‖² / ‖y - P_{L₀} y‖²` when `y ∉ L₀`, attains `1` precisely when `y ∈ L`
(for `y ∉ L₀`), attains `0` precisely when `P_L y ∈ L₀`, and equals
`‖⟪y - P_{L₀} y, P_L y - P_{L₀} y⟫‖² / (‖y - P_{L₀} y‖² * ‖P_L y - P_{L₀} y‖²)` (over `ℝ`, the
squared cosine of the angle between `y - P_{L₀} y` and `P_L y - P_{L₀} y`).

## Linearly constrained least squares

Let `X : E →ₗ[𝕜] F` be a design map, `C : E →ₗ[𝕜] G` a constraint map, `d : G`, and `y : F`,
with no rank assumptions on `X` or `C` unless stated otherwise.

* **Multiplier form.** Over finite-dimensional inner product spaces, given an unconstrained
  least-squares solution `bh` for `y` and a multiplier pair `(u, w)` solving `X† (X u) = C† w` and
  `C u = C bh - d`, every feasible `b` with `C b = d` satisfies
  `‖y - X b‖² = ‖y - X bh‖² + ‖X u‖² + ‖X (bh - u - b)‖²`, so `bh - u` minimizes `‖y - X b‖²` on
  `{b | C b = d}`. Over `ℝ`, `‖X u‖² = ⟪w, C bh - d⟫`, so the least constrained residual sum of
  squares is `‖y - X bh‖² + ⟪w, C bh - d⟫`, attained at `bh - u`. Such a multiplier pair `(u, w)`
  exists if and only if `d ∈ LinearMap.range C`.
* **Subspace form.** Whenever `C b₀ = d` and the subspaces `L₀ = map X (ker C)` and
  `K = L₀ᗮ ⊓ range X` admit orthogonal projections, the least constrained residual sum of squares
  equals `‖y - X bh‖² + ‖P_K (y - X b₀)‖²`, and in finite dimensions over `ℝ` the increase
  `⟪w, C bh - d⟫` equals `‖P_K (y - X b₀)‖²`. The constrained problem has a unique minimizer if and
  only if `d ∈ LinearMap.range C` and `Disjoint (LinearMap.ker X) (LinearMap.ker C)`. When
  `range X` is finite-dimensional and `ker X ≤ ker C` (each constraint component is estimable),
  `finrank K = finrank (range C)`.
* **Explicit form.** When `X` is injective between finite-dimensional inner product spaces, the
  operator `S = C ∘ₗ Ring.inverse (X† ∘ₗ X) ∘ₗ C†` is a unit if and only if `C` is surjective. When
  `C` is surjective, a vector `b` minimizes `‖y - X b‖²` subject to `C b = d` if and only if
  `b = bh - (X† X)⁻¹ (C† (S⁻¹ (C bh - d)))`, and over `ℝ` the least constrained residual sum of
  squares is `‖y - X bh‖² + ⟪C bh - d, S⁻¹ (C bh - d)⟫`.

## Main definitions

* `Submodule.coeffOfDetermination`: the coefficient of determination `R²` of `y` for `L` relative to
  a submodel `L₀`.

## Main statements

* `Submodule.coeffOfDetermination_eq_one_sub`, `Submodule.coeffOfDetermination_mem_Icc`,
  `Submodule.coeffOfDetermination_eq_one_iff`, `Submodule.coeffOfDetermination_eq_zero_iff`,
  `Submodule.coeffOfDetermination_eq_norm_inner_sq_div`,
  `Submodule.coeffOfDetermination_eq_sq_inner_div`: algebraic and geometric properties of `R²`.
* `LinearMap.sq_norm_sub_eq_add_norm_sq_add`, `LinearMap.sq_norm_sub_eq_add_inner_add`,
  `LinearMap.sq_norm_sub_sub_eq_add_inner`, `LinearMap.isMinOn_sq_norm_sub_of_adjoint_apply_eq`,
  `LinearMap.isLeast_image_sq_norm_sub_of_adjoint_apply_eq`,
  `LinearMap.exists_adjoint_apply_eq_iff_mem_range`: multiplier form, attainment, and existence of
  multipliers for linearly constrained least squares.
* `LinearMap.isLeast_image_sq_norm_sub_eq_norm_sq_sub_starProjection`,
  `LinearMap.isLeast_image_sq_norm_sub_eq_add_norm_sq_starProjection`,
  `LinearMap.existsUnique_apply_eq_and_isMinOn_sq_norm_sub_iff`,
  `LinearMap.inner_eq_norm_sq_starProjection_of_adjoint_apply_eq`,
  `LinearMap.finrank_orthogonal_map_ker_inf_range`: subspace form, uniqueness criterion, and
  dimension identity for linearly constrained least squares.
* `LinearMap.isUnit_comp_ringInverse_adjoint_comp_self_comp_adjoint_iff`,
  `LinearMap.apply_eq_and_isMinOn_sq_norm_sub_iff`,
  `LinearMap.isLeast_image_sq_norm_sub_of_injective_surjective`: explicit form under full-rank
  assumptions.

## References

* D. Chua, *Part IB Statistics*, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  Section 3.8.1, pp. 51–52.
* C. R. Shalizi, *The Truth About Linear Regression*, draft of 20 October 2025, Section 10.3,
  p. 180.
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Coefficient of determination `R²` -/

namespace Submodule

section CoeffOfDetermination

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The coefficient of determination `R²` of an observation `y` for a model subspace `L` relative
to a baseline submodel `L₀`, defined as `‖P_L y - P_{L₀} y‖² / ‖y - P_{L₀} y‖²`. -/
def coeffOfDetermination (L L₀ : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (y : F) : ℝ :=
  ‖L.starProjection y - L₀.starProjection y‖ ^ 2 / ‖y - L₀.starProjection y‖ ^ 2

/-- Unfolding lemma for `Submodule.coeffOfDetermination`. -/
theorem coeffOfDetermination_def (L L₀ : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (y : F) :
    L.coeffOfDetermination L₀ y =
      ‖L.starProjection y - L₀.starProjection y‖ ^ 2 / ‖y - L₀.starProjection y‖ ^ 2 :=
  (rfl)

/-- The coefficient of determination is nonnegative. -/
theorem coeffOfDetermination_nonneg (L L₀ : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (y : F) :
    0 ≤ L.coeffOfDetermination L₀ y :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- If `y ∈ L₀`, the denominator vanishes and the coefficient of determination is `0`. -/
theorem coeffOfDetermination_of_mem (L : Submodule 𝕜 F) {L₀ : Submodule 𝕜 F}
    [L.HasOrthogonalProjection] [L₀.HasOrthogonalProjection] {y : F} (hy : y ∈ L₀) :
    L.coeffOfDetermination L₀ y = 0 := by
  rw [coeffOfDetermination_def, L₀.starProjection_eq_self_iff.mpr hy, sub_self, norm_zero,
    zero_pow two_ne_zero, div_zero]

/-- The coefficient of determination at `y = 0` is `0`. -/
@[simp]
theorem coeffOfDetermination_zero (L L₀ : Submodule 𝕜 F) [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] :
    L.coeffOfDetermination L₀ 0 = 0 :=
  L.coeffOfDetermination_of_mem L₀.zero_mem

/-- The coefficient of determination of a model relative to itself is `0`. -/
@[simp]
theorem coeffOfDetermination_self (L : Submodule 𝕜 F) [L.HasOrthogonalProjection] (y : F) :
    L.coeffOfDetermination L y = 0 := by
  rw [coeffOfDetermination_def, sub_self, norm_zero, zero_pow two_ne_zero, zero_div]

/-- For `L₀ ≤ L` and `y ∉ L₀`, `R² = 1 - RSS / RSS₀`. -/
theorem coeffOfDetermination_eq_one_sub {L L₀ : Submodule 𝕜 F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) {y : F} (hy : y ∉ L₀) :
    L.coeffOfDetermination L₀ y =
      1 - ‖y - L.starProjection y‖ ^ 2 / ‖y - L₀.starProjection y‖ ^ 2 := by
  have hden : ‖y - L₀.starProjection y‖ ^ 2 ≠ 0 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero,
      sub_eq_zero]
    exact fun h ↦ hy (L₀.starProjection_eq_self_iff.mp h.symm)
  have hpyth := Submodule.norm_sub_starProjection_sq_of_le hL y
  have hnum : ‖L.starProjection y - L₀.starProjection y‖ ^ 2 =
      ‖y - L₀.starProjection y‖ ^ 2 - ‖y - L.starProjection y‖ ^ 2 := by linarith
  rw [coeffOfDetermination_def, hnum, sub_div, div_self hden]

/-- For `L₀ ≤ L`, the coefficient of determination lies in `[0, 1]`. -/
theorem coeffOfDetermination_mem_Icc {L L₀ : Submodule 𝕜 F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) (y : F) :
    L.coeffOfDetermination L₀ y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨L.coeffOfDetermination_nonneg L₀ y, div_le_one_of_le₀ ?_ (sq_nonneg _)⟩
  rw [Submodule.norm_sub_starProjection_sq_of_le hL y]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- For `L₀ ≤ L` and `y ∉ L₀`, `R² = 1` if and only if `y ∈ L`. -/
theorem coeffOfDetermination_eq_one_iff {L L₀ : Submodule 𝕜 F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) {y : F} (hy : y ∉ L₀) :
    L.coeffOfDetermination L₀ y = 1 ↔ y ∈ L := by
  have hden : ‖y - L₀.starProjection y‖ ^ 2 ≠ 0 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff, norm_eq_zero,
      sub_eq_zero]
    exact fun h ↦ hy (L₀.starProjection_eq_self_iff.mp h.symm)
  rw [coeffOfDetermination_eq_one_sub hL hy, sub_eq_self, div_eq_zero_iff,
    or_iff_left hden, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm,
    L.starProjection_eq_self_iff]

/-- For `L₀ ≤ L`, `R² = 0` if and only if `P_L y ∈ L₀`. -/
theorem coeffOfDetermination_eq_zero_iff {L L₀ : Submodule 𝕜 F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) (y : F) :
    L.coeffOfDetermination L₀ y = 0 ↔ L.starProjection y ∈ L₀ := by
  have hproj : L.starProjection y = L₀.starProjection y ↔ L.starProjection y ∈ L₀ := by
    refine ⟨fun h ↦ h ▸ L₀.starProjection_apply_mem y, fun h ↦ ?_⟩
    rw [← L₀.starProjection_eq_self_iff.mpr h, ← ContinuousLinearMap.comp_apply,
      L₀.starProjection_comp_starProjection_of_le hL]
  rw [coeffOfDetermination_def, div_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, hproj]
  refine ⟨fun h ↦ h.elim id fun hy ↦ ?_, Or.inl⟩
  have hy₀ : y ∈ L₀ := L₀.starProjection_eq_self_iff.mp hy.symm
  rwa [L.starProjection_eq_self_iff.mpr (hL hy₀)]

/-- For `L₀ ≤ L`, the coefficient of determination equals
`‖⟪y - P_{L₀} y, P_L y - P_{L₀} y⟫‖² / (‖y - P_{L₀} y‖² * ‖P_L y - P_{L₀} y‖²)`. -/
theorem coeffOfDetermination_eq_norm_inner_sq_div {L L₀ : Submodule 𝕜 F}
    [L.HasOrthogonalProjection] [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) (y : F) :
    L.coeffOfDetermination L₀ y =
      ‖⟪y - L₀.starProjection y, L.starProjection y - L₀.starProjection y⟫_𝕜‖ ^ 2 /
        (‖y - L₀.starProjection y‖ ^ 2 * ‖L.starProjection y - L₀.starProjection y‖ ^ 2) := by
  have hperp : ⟪y - L.starProjection y, L.starProjection y - L₀.starProjection y⟫_𝕜 = 0 :=
    L.starProjection_inner_eq_zero y _ <|
      L.sub_mem (L.starProjection_apply_mem y) (hL (L₀.starProjection_apply_mem y))
  have hinner : ⟪y - L₀.starProjection y, L.starProjection y - L₀.starProjection y⟫_𝕜 =
      (‖L.starProjection y - L₀.starProjection y‖ : 𝕜) ^ 2 := by
    rw [← sub_add_sub_cancel y (L.starProjection y), inner_add_left, hperp, zero_add,
      inner_self_eq_norm_sq_to_K]
  have hnorm : ‖⟪y - L₀.starProjection y, L.starProjection y - L₀.starProjection y⟫_𝕜‖ =
      ‖L.starProjection y - L₀.starProjection y‖ ^ 2 := by
    rw [hinner, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [coeffOfDetermination_def, hnorm]
  by_cases h : ‖L.starProjection y - L₀.starProjection y‖ ^ 2 = 0
  · simp [h]
  · rw [pow_two (‖L.starProjection y - L₀.starProjection y‖ ^ 2), mul_div_mul_right _ _ h]

end CoeffOfDetermination

section CoeffOfDeterminationReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Over `ℝ`, for `L₀ ≤ L`, the coefficient of determination equals the squared cosine of the angle
between `y - P_{L₀} y` and `P_L y - P_{L₀} y`. -/
theorem coeffOfDetermination_eq_sq_inner_div {L L₀ : Submodule ℝ F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) (y : F) :
    L.coeffOfDetermination L₀ y =
      ⟪y - L₀.starProjection y, L.starProjection y - L₀.starProjection y⟫ ^ 2 /
        (‖y - L₀.starProjection y‖ ^ 2 * ‖L.starProjection y - L₀.starProjection y‖ ^ 2) := by
  rw [coeffOfDetermination_eq_norm_inner_sq_div hL y, Real.norm_eq_abs, sq_abs]

end CoeffOfDeterminationReal

end Submodule

/-! ### Linearly constrained least squares -/

namespace LinearMap

section ConstrainedMultiplier

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- Exact Pythagorean decomposition for linearly constrained least squares over `ℝ` or `ℂ`. If `bh`
is an unconstrained least-squares solution for `y`, `X† (X u) = C† w`, and `C (bh - u - b) = 0`,
then `‖y - X b‖² = ‖y - X bh‖² + ‖X u‖² + ‖X (bh - u - b)‖²`. -/
theorem sq_norm_sub_eq_add_norm_sq_add (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G) (y : F)
    {bh u b : E} {w : G} (hbh : X.IsLeastSquares y bh)
    (hu : X.adjoint (X u) = C.adjoint w) (hC : C (bh - u - b) = 0) :
    ‖y - X b‖ ^ 2 = ‖y - X bh‖ ^ 2 + ‖X u‖ ^ 2 + ‖X (bh - u - b)‖ ^ 2 := by
  have hperp₁ : ⟪y - X bh, X (bh - b)⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal (mem_range_self X (bh - b))
      (isLeastSquares_iff_sub_mem_orthogonal_range.mp hbh)
  have hsplit₁ : ‖y - X b‖ ^ 2 = ‖y - X bh‖ ^ 2 + ‖X (bh - b)‖ ^ 2 := by
    have hEq : y - X b = (y - X bh) + X (bh - b) := by rw [map_sub]; abel
    rw [hEq, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp₁]
  have hperp₂ : ⟪X u, X (bh - u - b)⟫_𝕜 = 0 := by
    rw [← adjoint_inner_left, hu, adjoint_inner_left, hC, inner_zero_right]
  have hsplit₂ : ‖X (bh - b)‖ ^ 2 = ‖X u‖ ^ 2 + ‖X (bh - u - b)‖ ^ 2 := by
    have hEq : X (bh - b) = X u + X (bh - u - b) := by
      rw [← map_add]; congr 1; abel
    rw [hEq, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp₂]
  linarith

/-- Under the multiplier equations `X† (X u) = C† w` and `C u = C bh - d`, the feasible point
`bh - u` minimizes `‖y - X b‖²` over `{b | C b = d}`. -/
theorem isMinOn_sq_norm_sub_of_adjoint_apply_eq (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G) (d : G) (y : F)
    {bh u : E} {w : G} (hbh : X.IsLeastSquares y bh)
    (hu : X.adjoint (X u) = C.adjoint w) (hw : C u = C bh - d) :
    IsMinOn (fun b : E ↦ ‖y - X b‖ ^ 2) {b | C b = d} (bh - u) := by
  have h0 : ‖y - X (bh - u)‖ ^ 2 = ‖y - X bh‖ ^ 2 + ‖X u‖ ^ 2 := by
    have h := sq_norm_sub_eq_add_norm_sq_add X C y (b := bh - u) hbh hu (by simp)
    simpa using h
  rw [isMinOn_iff]
  intro b hb
  have hC : C (bh - u - b) = 0 := by rw [map_sub, map_sub, hw, Set.mem_ofPred.mp hb]; abel
  rw [h0, sq_norm_sub_eq_add_norm_sq_add X C y hbh hu hC]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Existence of multipliers.** A pair `(u, w)` solving `X† (X u) = C† w` and `C u = C bh - d`
exists if and only if the constraint `C b = d` is feasible (`d ∈ range C`). -/
theorem exists_adjoint_apply_eq_iff_mem_range (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G) (d : G) (bh : E) :
    (∃ (u : E) (w : G), X.adjoint (X u) = C.adjoint w ∧ C u = C bh - d) ↔
      d ∈ LinearMap.range C := by
  refine ⟨fun ⟨u, _, _, hw⟩ ↦ ⟨bh - u, by rw [map_sub, hw, sub_sub_cancel]⟩, ?_⟩
  rintro ⟨b₀, rfl⟩
  set M : Submodule 𝕜 F := Submodule.map X (LinearMap.ker C)
  obtain ⟨k, hk, hXk⟩ := M.starProjection_apply_mem (X (bh - b₀))
  refine ⟨bh - b₀ - k, ?_⟩
  have hXuM : X (bh - b₀ - k) ∈ Mᗮ := by
    rw [map_sub, hXk]
    exact M.sub_starProjection_mem_orthogonal (X (bh - b₀))
  have hmem : X.adjoint (X (bh - b₀ - k)) ∈ LinearMap.range C.adjoint := by
    rw [← LinearMap.orthogonal_ker, Submodule.mem_orthogonal]
    intro z hz
    rw [adjoint_inner_right]
    exact hXuM (X z) ⟨z, hz, rfl⟩
  obtain ⟨w, hw⟩ := hmem
  refine ⟨w, hw.symm, ?_⟩
  rw [map_sub, map_sub, LinearMap.mem_ker.mp hk, sub_zero]

end ConstrainedMultiplier

section ConstrainedMultiplierReal

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Exact Pythagorean decomposition for real linearly constrained least squares. If `bh` is an
unconstrained least-squares solution for `y` and `(u, w)` satisfies `X† (X u) = C† w` and
`C u = C bh - d`, then every feasible `b` with `C b = d` satisfies
`‖y - X b‖² = ‖y - X bh‖² + ⟪w, C bh - d⟫ + ‖X (bh - u - b)‖²`. -/
theorem sq_norm_sub_eq_add_inner_add (X : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (d : G) (y : F)
    {bh u b : E} {w : G} (hbh : X.IsLeastSquares y bh)
    (hu : X.adjoint (X u) = C.adjoint w) (hw : C u = C bh - d) (hb : C b = d) :
    ‖y - X b‖ ^ 2 = ‖y - X bh‖ ^ 2 + ⟪w, C bh - d⟫ + ‖X (bh - u - b)‖ ^ 2 := by
  have hC : C (bh - u - b) = 0 := by rw [map_sub, map_sub, hw, hb]; abel
  have hXu : ‖X u‖ ^ 2 = ⟪w, C bh - d⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, hu, adjoint_inner_left, hw]
  rw [← hXu]
  exact sq_norm_sub_eq_add_norm_sq_add X C y hbh hu hC

/-- Under the multiplier equations `X† (X u) = C† w` and `C u = C bh - d`, the feasible point
`bh - u` achieves residual sum of squares `‖y - X bh‖² + ⟪w, C bh - d⟫`. -/
theorem sq_norm_sub_sub_eq_add_inner (X : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (d : G) (y : F)
    {bh u : E} {w : G} (hbh : X.IsLeastSquares y bh)
    (hu : X.adjoint (X u) = C.adjoint w) (hw : C u = C bh - d) :
    ‖y - X (bh - u)‖ ^ 2 = ‖y - X bh‖ ^ 2 + ⟪w, C bh - d⟫ := by
  have hfeas : C (bh - u) = d := by rw [map_sub, hw, sub_sub_cancel]
  have h := sq_norm_sub_eq_add_inner_add X C d y hbh hu hw hfeas
  simpa using h

/-- **Linearly constrained least squares, multiplier form.** If `bh` is a least-squares solution
for `y` and `(u, w)` satisfies `X† (X u) = C† w` and `C u = C bh - d`, then the least constrained
residual sum of squares over `{b | C b = d}` is `‖y - X bh‖² + ⟪w, C bh - d⟫`, attained at
`bh - u`. No rank assumption is made on `X` or `C`. -/
theorem isLeast_image_sq_norm_sub_of_adjoint_apply_eq (X : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (d : G)
    (y : F) {bh u : E} {w : G} (hbh : X.IsLeastSquares y bh)
    (hu : X.adjoint (X u) = C.adjoint w) (hw : C u = C bh - d) :
    IsLeast ((fun b : E ↦ ‖y - X b‖ ^ 2) '' {b | C b = d})
      (‖y - X bh‖ ^ 2 + ⟪w, C bh - d⟫) := by
  have hfeas : C (bh - u) = d := by rw [map_sub, hw, sub_sub_cancel]
  have hval := sq_norm_sub_sub_eq_add_inner X C d y hbh hu hw
  refine ⟨⟨bh - u, hfeas, hval⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  rw [← hval]
  exact isMinOn_sq_norm_sub_of_adjoint_apply_eq X C d y hbh hu hw hb

end ConstrainedMultiplierReal

/-! ### Subspace form of linearly constrained least squares -/

section ConstrainedSubspace

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G]

/-- For any feasible point `b₀` with `C b₀ = d`, the least constrained residual sum of squares
over `{b | C b = d}` equals the squared distance from `y - X b₀` to `map X (ker C)`. -/
theorem isLeast_image_sq_norm_sub_eq_norm_sq_sub_starProjection (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G)
    (d : G) (y : F) {b₀ : E} [(Submodule.map X (LinearMap.ker C)).HasOrthogonalProjection]
    (hb₀ : C b₀ = d) :
    IsLeast ((fun b : E ↦ ‖y - X b‖ ^ 2) '' {b | C b = d})
      (‖(y - X b₀) - (Submodule.map X (LinearMap.ker C)).starProjection (y - X b₀)‖ ^ 2) := by
  set L₀ : Submodule 𝕜 F := Submodule.map X (LinearMap.ker C)
  obtain ⟨k, hk, hXk⟩ := L₀.starProjection_apply_mem (y - X b₀)
  refine ⟨⟨b₀ + k, Set.mem_ofPred.mpr (by rw [map_add, hb₀, LinearMap.mem_ker.mp hk, add_zero]),
    ?_⟩, ?_⟩
  · dsimp only
    rw [map_add, hXk, sub_add_eq_sub_sub]
  · rintro _ ⟨b, hb, rfl⟩
    have hmem : X (b - b₀) ∈ L₀ :=
      ⟨b - b₀, SetLike.mem_coe.mpr
        (by rw [LinearMap.mem_ker, map_sub, Set.mem_ofPred.mp hb, hb₀, sub_self]), rfl⟩
    have hdist : ‖(y - X b₀) - L₀.starProjection (y - X b₀)‖ ≤ ‖y - X b‖ := by
      have hEq : y - X b = (y - X b₀) - X (b - b₀) := by rw [map_sub]; abel
      rw [hEq, ← dist_eq_norm, ← dist_eq_norm, L₀.dist_starProjection_eq_infDist]
      exact Metric.infDist_le_dist_of_mem hmem
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2

/-- **Linearly constrained least squares, subspace form.** For any feasible point `b₀` with
`C b₀ = d` and any unconstrained least-squares solution `bh` for `y`, the least constrained
residual sum of squares equals `‖y - X bh‖² + ‖P_K (y - X b₀)‖²`, where
`K = (map X (ker C))ᗮ ⊓ range X`. -/
theorem isLeast_image_sq_norm_sub_eq_add_norm_sq_starProjection (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G)
    (d : G) (y : F) {bh b₀ : E}
    [(Submodule.map X (LinearMap.ker C)).HasOrthogonalProjection]
    [((Submodule.map X (LinearMap.ker C))ᗮ ⊓ LinearMap.range X).HasOrthogonalProjection]
    (hbh : X.IsLeastSquares y bh) (hb₀ : C b₀ = d) :
    IsLeast ((fun b : E ↦ ‖y - X b‖ ^ 2) '' {b | C b = d})
      (‖y - X bh‖ ^ 2 +
        ‖((Submodule.map X (LinearMap.ker C))ᗮ ⊓ LinearMap.range X).starProjection
          (y - X b₀)‖ ^ 2) := by
  set L : Submodule 𝕜 F := LinearMap.range X
  set L₀ : Submodule 𝕜 F := Submodule.map X (LinearMap.ker C)
  set K : Submodule 𝕜 F := L₀ᗮ ⊓ L
  set w : F := (X bh - X b₀) - L₀.starProjection (y - X b₀)
  have hbh_orth : y - X bh ∈ Lᗮ := isLeastSquares_iff_sub_mem_orthogonal_range.mp hbh
  have hwL : w ∈ L :=
    L.sub_mem (L.sub_mem (mem_range_self X bh) (mem_range_self X b₀))
      (LinearMap.map_le_range (L₀.starProjection_apply_mem (y - X b₀)))
  have hsplit : (y - X b₀) - L₀.starProjection (y - X b₀) = (y - X bh) + w := by
    simp only [w]; abel
  have hwK : w ∈ K := by
    refine ⟨?_, hwL⟩
    have hsub : w = ((y - X b₀) - L₀.starProjection (y - X b₀)) - (y - X bh) := by
      simp only [w]; abel
    rw [hsub]
    exact L₀ᗮ.sub_mem (L₀.sub_starProjection_mem_orthogonal (y - X b₀))
      (Submodule.orthogonal_le LinearMap.map_le_range hbh_orth)
  have hyw : (y - X b₀) - w ∈ Kᗮ := by
    have hEq : (y - X b₀) - w = (y - X bh) + L₀.starProjection (y - X b₀) := by
      simp only [w]; abel
    rw [hEq]
    exact Kᗮ.add_mem (Submodule.orthogonal_le inf_le_right hbh_orth)
      (Submodule.orthogonal_le inf_le_left
        (L₀.le_orthogonal_orthogonal (L₀.starProjection_apply_mem (y - X b₀))))
  have hmin : ‖(y - X b₀) - L₀.starProjection (y - X b₀)‖ ^ 2 =
      ‖y - X bh‖ ^ 2 + ‖K.starProjection (y - X b₀)‖ ^ 2 := by
    rw [hsplit, K.eq_starProjection_of_mem_orthogonal hwK hyw, sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (Submodule.inner_left_of_mem_orthogonal hwL hbh_orth)
  rw [← hmin]
  exact isLeast_image_sq_norm_sub_eq_norm_sq_sub_starProjection X C d y hb₀

/-- When `map X (ker C)` admits an orthogonal projection, the linearly constrained least-squares
problem has a unique minimizer if and only if the constraint is feasible (`d ∈ range C`) and
`ker X` and `ker C` are disjoint. -/
theorem existsUnique_apply_eq_and_isMinOn_sq_norm_sub_iff (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G)
    (d : G) (y : F) [(Submodule.map X (LinearMap.ker C)).HasOrthogonalProjection] :
    (∃! b : E, C b = d ∧ IsMinOn (fun b' : E ↦ ‖y - X b'‖ ^ 2) {b' | C b' = d} b) ↔
      d ∈ LinearMap.range C ∧ Disjoint (LinearMap.ker X) (LinearMap.ker C) := by
  constructor
  · rintro ⟨b₀, ⟨hb₀, hmin⟩, huniq⟩
    refine ⟨⟨b₀, hb₀⟩, Submodule.disjoint_def.mpr fun k hkX hkC ↦ ?_⟩
    have hC : C (b₀ + k) = d := by rw [map_add, hb₀, mem_ker.mp hkC, add_zero]
    have hX : X (b₀ + k) = X b₀ := by rw [map_add, mem_ker.mp hkX, add_zero]
    have hmin' : IsMinOn (fun b' : E ↦ ‖y - X b'‖ ^ 2) {b' | C b' = d} (b₀ + k) :=
      fun b' hb' ↦ by simpa [hX] using hmin hb'
    simpa using huniq (b₀ + k) ⟨hC, hmin'⟩
  · rintro ⟨⟨b₀, hb₀⟩, hdisj⟩
    set X₀ : LinearMap.ker C →ₗ[𝕜] F := X.domRestrict (LinearMap.ker C)
    have hrange : LinearMap.range X₀ = Submodule.map X (LinearMap.ker C) :=
      LinearMap.range_domRestrict (LinearMap.ker C) X
    have : (LinearMap.range X₀).HasOrthogonalProjection := by rwa [hrange]
    have hinj : Function.Injective X₀ :=
      (injective_iff_map_eq_zero X₀).mpr fun ⟨k, hk⟩ hXk ↦
        Subtype.ext (Submodule.disjoint_def.mp hdisj k hXk hk)
    obtain ⟨k, hk, hk_uniq⟩ := (X₀.existsUnique_isLeastSquares_iff_injective (y - X b₀)).mpr hinj
    have hiff (b : E) (hb : C b = d) :
        IsMinOn (fun b' : E ↦ ‖y - X b'‖ ^ 2) {b' | C b' = d} b ↔
          X₀.IsLeastSquares (y - X b₀)
            ⟨b - b₀, by rw [mem_ker, map_sub, hb, hb₀, sub_self]⟩ := by
      have hsub (b' : E) : y - X b' = (y - X b₀) - X (b' - b₀) := by rw [map_sub]; abel
      rw [isMinOn_iff, isLeastSquares_def]
      refine ⟨fun h k' ↦ ?_, fun h b' hb' ↦ ?_⟩
      · have hle := h (b₀ + k')
          (Set.mem_ofPred.mpr (by rw [map_add, hb₀, mem_ker.mp k'.property, add_zero]))
        rw [hsub b, hsub (b₀ + k'), add_sub_cancel_left] at hle
        exact le_of_sq_le_sq hle (norm_nonneg _)
      · have hk' : b' - b₀ ∈ ker C := by rw [mem_ker, map_sub, Set.mem_ofPred.mp hb', hb₀, sub_self]
        rw [hsub b, hsub b']
        exact pow_le_pow_left₀ (norm_nonneg _) (h ⟨b' - b₀, hk'⟩) 2
    have hCk : C (b₀ + k) = d := by rw [map_add, hb₀, mem_ker.mp k.property, add_zero]
    refine ⟨b₀ + k, ⟨hCk, (hiff (b₀ + k) hCk).mpr (by simpa using hk)⟩, fun b ⟨hb, hmin⟩ ↦ ?_⟩
    have hsub : (⟨b - b₀, by rw [mem_ker, map_sub, hb, hb₀, sub_self]⟩ : ker C) = k :=
      hk_uniq _ ((hiff b hb).mp hmin)
    exact eq_add_of_sub_eq' (congrArg Subtype.val hsub)

end ConstrainedSubspace

section ConstrainedSubspaceMultiplier

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- In finite dimensions, the multiplier increase `⟪w, C bh - d⟫` equals the squared norm of the
orthogonal projection of `y - X b₀` onto `(map X (ker C))ᗮ ⊓ range X`. -/
theorem inner_eq_norm_sq_starProjection_of_adjoint_apply_eq
    (X : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (d : G) (y : F) {bh u b₀ : E} {w : G}
    (hbh : X.IsLeastSquares y bh) (hu : X.adjoint (X u) = C.adjoint w)
    (hw : C u = C bh - d) (hb₀ : C b₀ = d) :
    ⟪w, C bh - d⟫ =
      ‖((Submodule.map X (LinearMap.ker C))ᗮ ⊓ LinearMap.range X).starProjection
        (y - X b₀)‖ ^ 2 := by
  have h1 := isLeast_image_sq_norm_sub_of_adjoint_apply_eq X C d y hbh hu hw
  have h2 := isLeast_image_sq_norm_sub_eq_add_norm_sq_starProjection X C d y hbh hb₀
  exact add_left_cancel (h1.unique h2)

end ConstrainedSubspaceMultiplier

section ConstrainedSubspaceDim

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G]

/-- When `range X` is finite-dimensional and every constraint component is estimable
(`ker X ≤ ker C`), the constraint subspace `(map X (ker C))ᗮ ⊓ range X` has dimension equal to the
rank of `C`. -/
theorem finrank_orthogonal_map_ker_inf_range (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G)
    [FiniteDimensional 𝕜 (LinearMap.range X)]
    (hker : LinearMap.ker X ≤ LinearMap.ker C) :
    Module.finrank 𝕜 ↥((Submodule.map X (LinearMap.ker C))ᗮ ⊓ LinearMap.range X) =
      Module.finrank 𝕜 (LinearMap.range C) := by
  let f : LinearMap.range X →ₗ[𝕜] G :=
    (LinearMap.ker X).liftQ C hker ∘ₗ X.quotKerEquivRange.symm.toLinearMap
  have hrange : LinearMap.range f = LinearMap.range C := by
    rw [LinearMap.range_comp_of_range_eq_top _ X.quotKerEquivRange.symm.range,
      Submodule.range_liftQ]
  have hker_map : Submodule.map (LinearMap.range X).subtype (LinearMap.ker f) =
      Submodule.map X (LinearMap.ker C) := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨e, rfl⟩, hf, rfl⟩
      refine ⟨e, ?_, rfl⟩
      simpa [f, LinearMap.quotKerEquivRange_symm_apply_image] using hf
    · rintro ⟨e, he, rfl⟩
      refine ⟨X e, mem_range_self X e, ?_, rfl⟩
      simpa [f, LinearMap.quotKerEquivRange_symm_apply_image] using he
  have hker_dim : Module.finrank 𝕜 (LinearMap.ker f) =
      Module.finrank 𝕜 (Submodule.map X (LinearMap.ker C)) := by
    rw [← hker_map, Submodule.finrank_map_subtype_eq]
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal
    (LinearMap.map_le_range : Submodule.map X (LinearMap.ker C) ≤ LinearMap.range X)
  have h2 := f.finrank_range_add_finrank_ker
  rw [hrange, hker_dim] at h2
  omega

end ConstrainedSubspaceDim

/-! ### Explicit form under full-rank assumptions -/

section ConstrainedExplicit

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- If `X` is injective, then `C ∘ₗ (X† ∘ₗ X)⁻¹ ∘ₗ C†` is a unit if and only if `C` is
surjective. -/
theorem isUnit_comp_ringInverse_adjoint_comp_self_comp_adjoint_iff {X : E →ₗ[𝕜] F}
    (hX : Function.Injective X) (C : E →ₗ[𝕜] G) :
    IsUnit (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint) ↔ Function.Surjective C := by
  refine ⟨fun hS ↦ ?_, fun hC ↦ ?_⟩
  · have hsurj := ((Module.End.isUnit_iff _).mp hS).surjective
    rw [LinearMap.coe_comp] at hsurj
    exact hsurj.of_comp
  · have hXtX : IsUnit (X.adjoint ∘ₗ X) :=
      (LinearMap.isUnit_iff_ker_eq_bot _).mpr
        (by rw [LinearMap.ker_adjoint_comp_self, LinearMap.ker_eq_bot.mpr hX])
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    set z : E := Ring.inverse (X.adjoint ∘ₗ X) (C.adjoint w)
    have hXz : X.adjoint (X z) = C.adjoint w := by
      simpa [mul_apply_eq_comp, z] using
        LinearMap.congr_fun (Ring.mul_inverse_cancel (X.adjoint ∘ₗ X) hXtX) (C.adjoint w)
    have hXz0 : X z = 0 := by
      refine (inner_self_eq_zero (𝕜 := 𝕜)).mp ?_
      rw [← adjoint_inner_right, hXz, adjoint_inner_right]
      have hCz : C z = 0 := by simpa [z] using hw
      rw [hCz, inner_zero_left]
    have hCw0 : w ∈ C.adjoint.ker := by rw [mem_ker, ← hXz, hXz0, map_zero]
    rwa [← orthogonal_range, range_eq_top.mpr hC, Submodule.top_orthogonal_eq_bot,
      Submodule.mem_bot] at hCw0

private theorem explicit_multiplier_eqs {X : E →ₗ[𝕜] F} {C : E →ₗ[𝕜] G}
    (hX : Function.Injective X) (hC : Function.Surjective C) (d : G) (bh : E) :
    let S : Module.End 𝕜 G := C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint
    let w : G := Ring.inverse S (C bh - d)
    let u : E := Ring.inverse (X.adjoint ∘ₗ X) (C.adjoint w)
    X.adjoint (X u) = C.adjoint w ∧ C u = C bh - d := by
  intro S w u
  have hXtX : IsUnit (X.adjoint ∘ₗ X) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mpr
      (by rw [LinearMap.ker_adjoint_comp_self, LinearMap.ker_eq_bot.mpr hX])
  have hS : IsUnit S :=
    (isUnit_comp_ringInverse_adjoint_comp_self_comp_adjoint_iff hX C).mpr hC
  refine ⟨?_, ?_⟩
  · simpa [mul_apply_eq_comp, u] using
      LinearMap.congr_fun (Ring.mul_inverse_cancel (X.adjoint ∘ₗ X) hXtX) (C.adjoint w)
  · simpa [mul_apply_eq_comp, S, w, u] using
      LinearMap.congr_fun (Ring.mul_inverse_cancel S hS) (C bh - d)

/-- **Linearly constrained least squares, explicit form (unique minimizer).** When `X` is injective
and `C` is surjective, a vector `b` minimizes `‖y - X b‖²` subject to `C b = d` if and only if
`b = bh - (X† X)⁻¹ (C† ((C (X† X)⁻¹ C†)⁻¹ (C bh - d)))`. -/
theorem apply_eq_and_isMinOn_sq_norm_sub_iff {X : E →ₗ[𝕜] F} {C : E →ₗ[𝕜] G}
    (hX : Function.Injective X) (hC : Function.Surjective C) (d : G) (y : F) {bh : E}
    (hbh : X.IsLeastSquares y bh) (b : E) :
    (C b = d ∧ IsMinOn (fun b' : E ↦ ‖y - X b'‖ ^ 2) {b' | C b' = d} b) ↔
      b = bh - Ring.inverse (X.adjoint ∘ₗ X)
        (C.adjoint (Ring.inverse (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint)
          (C bh - d))) := by
  set w : G := Ring.inverse (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint) (C bh - d)
  set u : E := Ring.inverse (X.adjoint ∘ₗ X) (C.adjoint w)
  obtain ⟨hu, hw⟩ : X.adjoint (X u) = C.adjoint w ∧ C u = C bh - d :=
    explicit_multiplier_eqs hX hC d bh
  have hfeas : C (bh - u) = d := by rw [map_sub, hw, sub_sub_cancel]
  have hmin0 := isMinOn_sq_norm_sub_of_adjoint_apply_eq X C d y hbh hu hw
  have huniq := (existsUnique_apply_eq_and_isMinOn_sq_norm_sub_iff X C d y).mpr
    ⟨hC d, by rw [LinearMap.ker_eq_bot.mpr hX]; exact disjoint_bot_left⟩
  exact ⟨fun h ↦ huniq.unique h ⟨hfeas, hmin0⟩, fun h ↦ h ▸ ⟨hfeas, hmin0⟩⟩

end ConstrainedExplicit

section ConstrainedExplicitReal

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- **Linearly constrained least squares, explicit form (minimum value).** When `X` is injective
and `C` is surjective, the least constrained residual sum of squares over `{b | C b = d}` is
`‖y - X bh‖² + ⟪C bh - d, (C (X† X)⁻¹ C†)⁻¹ (C bh - d)⟫`. -/
theorem isLeast_image_sq_norm_sub_of_injective_surjective {X : E →ₗ[ℝ] F} {C : E →ₗ[ℝ] G}
    (hX : Function.Injective X) (hC : Function.Surjective C) (d : G) (y : F) {bh : E}
    (hbh : X.IsLeastSquares y bh) :
    IsLeast ((fun b : E ↦ ‖y - X b‖ ^ 2) '' {b | C b = d})
      (‖y - X bh‖ ^ 2 +
        ⟪C bh - d,
          Ring.inverse (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint) (C bh - d)⟫) := by
  obtain ⟨hu, hw⟩ := explicit_multiplier_eqs hX hC d bh
  rw [real_inner_comm]
  exact isLeast_image_sq_norm_sub_of_adjoint_apply_eq X C d y hbh hu hw

end ConstrainedExplicitReal

end LinearMap

/-! ### Sharpness checks -/

section Sharpness

/-- Feasibility `d ∈ range C` is necessary: for `C = 0` and `d = 1`, the feasible set is empty
and no multiplier pair `(u, w)` exists. -/
example :
    let C : ℝ →ₗ[ℝ] ℝ := 0
    let X : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    let d : ℝ := 1
    {b : ℝ | C b = d} = ∅ ∧
      ¬ ∃ (u w : ℝ), X.adjoint (X u) = C.adjoint w ∧ C u = C (0 : ℝ) - d := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun b hb ↦ ?_, fun ⟨u, _, _, hw⟩ ↦ ?_⟩
  · simp at hb
  · norm_num at hw

/-- The condition `y ∉ L₀` is necessary in `Submodule.coeffOfDetermination_eq_one_sub` and
`Submodule.coeffOfDetermination_eq_one_iff`: at `y = 0 ∈ ⊥ ≤ ⊤`, `y ∈ ⊤` yet `R² = 0 ≠ 1`. -/
example :
    (0 : ℝ) ∈ (⊤ : Submodule ℝ ℝ) ∧
      (⊤ : Submodule ℝ ℝ).coeffOfDetermination (⊥ : Submodule ℝ ℝ) 0 ≠ 1 := by
  refine ⟨Submodule.mem_top, ?_⟩
  simp

/-- The estimability condition `ker X ≤ ker C` is necessary in
`LinearMap.finrank_orthogonal_map_ker_inf_range`: for `X = 0` and `C = id` on `ℝ`, the constraint
subspace has dimension `0` while `range C` has dimension `1`. -/
example :
    let X : ℝ →ₗ[ℝ] ℝ := 0
    let C : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    Module.finrank ℝ ↥((Submodule.map X (LinearMap.ker C))ᗮ ⊓ LinearMap.range X) ≠
      Module.finrank ℝ (LinearMap.range C) := by
  dsimp only
  rw [LinearMap.range_zero, inf_bot_eq, finrank_bot, LinearMap.range_id, finrank_top,
    Module.finrank_self]
  exact zero_ne_one

/-- Injectivity of `X` is necessary in
`LinearMap.isUnit_comp_ringInverse_adjoint_comp_self_comp_adjoint_iff`: for `X = 0` and `C = id`
on `ℝ`, `C` is surjective yet `C ∘ₗ (X† ∘ₗ X)⁻¹ ∘ₗ C† = 0` is not a unit. -/
example :
    let X : ℝ →ₗ[ℝ] ℝ := 0
    let C : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    Function.Surjective C ∧ ¬ IsUnit (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint) := by
  refine ⟨Function.surjective_id, ?_⟩
  simp

end Sharpness

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic

/-!
# Nested models, coefficient of determination, and linearly constrained least squares

This file develops the geometric theory of nested linear models, the coefficient of determination
`R²`, and linearly constrained least squares in inner product spaces.

## Nested models and `R²`

For nested subspaces `L₀ ≤ L` of an inner product space admitting orthogonal projections, the
difference of projections `P_L - P_{L₀}` is the orthogonal projection onto the orthogonal
complement `L ⊓ L₀ᗮ` of `L₀` inside `L`. When `L` is finite-dimensional, `L ⊓ L₀ᗮ` has dimension
`finrank L - finrank L₀`. By Pythagoras, the residual sum of squares for `L₀` splits into the
residual sum of squares for `L` and the extra sum of squares `‖P_L y - P_{L₀} y‖²`.

In a real inner product space, the coefficient of determination
`Submodule.coeffOfDetermination L L₀ y = ‖P_L y - P_{L₀} y‖² / ‖y - P_{L₀} y‖²` lies in `[0, 1]`,
equals `1 - ‖y - P_L y‖² / ‖y - P_{L₀} y‖²` when `y ∉ L₀`, attains `1` precisely when `y ∈ L`
(for `y ∉ L₀`), attains `0` precisely when `P_L y ∈ L₀`, and equals the squared cosine of the angle
between `y - P_{L₀} y` and `P_L y - P_{L₀} y`.

## Linearly constrained least squares

Let `X : E →ₗ[ℝ] F` be a design map, `C : E →ₗ[ℝ] G` a constraint map, `d : G`, and `y : F`,
between finite-dimensional real inner product spaces, with no rank assumptions on `X` or `C`.

* **Multiplier form.** Given an unconstrained least-squares solution `bh` for `y` and a multiplier
  pair `(u, w)` solving `X† (X u) = C† w` and `C u = C bh - d`, every feasible `b` with `C b = d`
  satisfies `‖y - X b‖² = ‖y - X bh‖² + ⟪w, C bh - d⟫ + ‖X (bh - u - b)‖²`. Consequently the least
  constrained residual sum of squares is `‖y - X bh‖² + ⟪w, C bh - d⟫`, attained at `bh - u`. Such
  a multiplier pair `(u, w)` exists if and only if `d ∈ LinearMap.range C`.
* **Subspace form.** Whenever `C b₀ = d`, the least constrained residual sum of squares equals
  `‖y - X bh‖² + ‖P_K (y - X b₀)‖²`, where `K = range X ⊓ (map X (ker C))ᗮ`, so the increase
  `⟪w, C bh - d⟫` equals `‖P_K (y - X b₀)‖²`. When `ker X ≤ ker C` (each constraint component is
  estimable), `finrank K = finrank (range C)`.
* **Explicit form.** When `X` is injective and `C` is surjective, both `X† X` and
  `S = C (X† X)⁻¹ C†` are bijective, the constrained minimizer is unique and equals
  `bh - (X† X)⁻¹ (C† (S⁻¹ (C bh - d)))`, and the increase in residual sum of squares is
  `⟪C bh - d, S⁻¹ (C bh - d)⟫`.

## Main definitions

* `Submodule.coeffOfDetermination`: the coefficient of determination `R²` of `y` for `L` relative to
  a submodel `L₀`.

## Main statements

* `Submodule.starProjection_sub_starProjection_eq_inf_orthogonal`,
  `Submodule.finrank_inf_orthogonal_eq_sub`, `Submodule.norm_sq_sub_starProjection_eq_add`:
  projection difference, codimension, and sum-of-squares decomposition for nested subspaces.
* `Submodule.coeffOfDetermination_eq_one_sub`, `Submodule.coeffOfDetermination_mem_Icc`,
  `Submodule.coeffOfDetermination_eq_one_iff`, `Submodule.coeffOfDetermination_eq_zero_iff`,
  `Submodule.coeffOfDetermination_eq_sq_inner_div`: algebraic and geometric properties of `R²`.
* `LinearMap.isLeast_image_sq_norm_sub_of_adjoint_apply_eq`,
  `LinearMap.exists_multiplier_iff_mem_range`: multiplier form and existence of multipliers for
  linearly constrained least squares.
* `LinearMap.isLeast_image_sq_norm_sub_eq_add_norm_sq_starProjection`,
  `LinearMap.inner_eq_norm_sq_starProjection_of_adjoint_apply_eq`,
  `LinearMap.finrank_range_inf_orthogonal_map_ker`: subspace form of linearly constrained least
  squares.
* `LinearMap.bijective_comp_ringInverse_adjoint_comp_self_comp_adjoint`,
  `LinearMap.isLeast_image_sq_norm_sub_of_injective_surjective`,
  `LinearMap.isMin_constrained_sq_norm_sub_iff_eq_sub_ringInverse`,
  `LinearMap.existsUnique_constrained_sq_norm_sub_min`: explicit form under full-rank assumptions.

## References

* D. Chua, *Part IB Statistics*, notes on the Cambridge lectures of D. Spiegelhalter, Lent 2015,
  Section 3.8.1, pp. 51–52.
* C. R. Shalizi, *Advanced Data Analysis from an Elementary Point of View*, Section 10.3, p. 180.
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Nested models -/

namespace Submodule

section Nested

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- For nested subspaces `L₀ ≤ L` admitting orthogonal projections, the difference of orthogonal
projections `P_L y - P_{L₀} y` equals the orthogonal projection of `y` onto `L ⊓ L₀ᗮ`. -/
theorem starProjection_sub_starProjection_eq_inf_orthogonal {L₀ L : Submodule 𝕜 F}
    [L₀.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    [(L ⊓ L₀ᗮ).HasOrthogonalProjection] (hL : L₀ ≤ L) (y : F) :
    L.starProjection y - L₀.starProjection y = (L ⊓ L₀ᗮ).starProjection y := by
  have huL : L.starProjection y - L₀.starProjection y ∈ L :=
    L.sub_mem (L.starProjection_apply_mem y) (hL (L₀.starProjection_apply_mem y))
  have huL₀ : L.starProjection y - L₀.starProjection y ∈ L₀ᗮ := by
    have hEq : L.starProjection y - L₀.starProjection y =
        (y - L₀.starProjection y) - (y - L.starProjection y) := by abel
    rw [hEq]
    exact L₀ᗮ.sub_mem (L₀.sub_starProjection_mem_orthogonal y)
      (Submodule.orthogonal_le hL (L.sub_starProjection_mem_orthogonal y))
  have hyu : y - (L.starProjection y - L₀.starProjection y) ∈ (L ⊓ L₀ᗮ)ᗮ := by
    have hEq : y - (L.starProjection y - L₀.starProjection y) =
        (y - L.starProjection y) + L₀.starProjection y := by abel
    rw [hEq]
    exact (L ⊓ L₀ᗮ)ᗮ.add_mem
      (Submodule.orthogonal_le inf_le_left (L.sub_starProjection_mem_orthogonal y))
      (Submodule.orthogonal_le inf_le_right
        (L₀.le_orthogonal_orthogonal (L₀.starProjection_apply_mem y)))
  exact ((L ⊓ L₀ᗮ).eq_starProjection_of_mem_orthogonal ⟨huL, huL₀⟩ hyu).symm

/-- For nested subspaces `L₀ ≤ L` with `L` finite-dimensional, the orthogonal complement of `L₀`
inside `L` has dimension `finrank L - finrank L₀`. -/
theorem finrank_inf_orthogonal_eq_sub {L₀ L : Submodule 𝕜 F} [FiniteDimensional 𝕜 L]
    (hL : L₀ ≤ L) :
    Module.finrank 𝕜 ↥(L ⊓ L₀ᗮ) = Module.finrank 𝕜 L - Module.finrank 𝕜 L₀ := by
  have : FiniteDimensional 𝕜 L₀ :=
    FiniteDimensional.of_injective (Submodule.inclusion hL) (Submodule.inclusion_injective hL)
  have : FiniteDimensional 𝕜 ↥(L ⊓ L₀ᗮ) :=
    FiniteDimensional.of_injective (Submodule.inclusion (inf_le_left : L ⊓ L₀ᗮ ≤ L))
      (Submodule.inclusion_injective inf_le_left)
  have hsup : L₀ ⊔ (L ⊓ L₀ᗮ) = L := by
    rw [inf_comm, Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hL]
  have hinf : L₀ ⊓ (L ⊓ L₀ᗮ) = ⊥ :=
    eq_bot_iff.mpr <| (inf_le_inf_left L₀ inf_le_right).trans L₀.orthogonal_disjoint.le_bot
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq L₀ (L ⊓ L₀ᗮ)
  rw [hsup, hinf, finrank_bot, add_zero] at hdim
  omega

/-- **Pythagorean decomposition for nested models.** For `L₀ ≤ L`, the squared residual norm for
`L₀` equals the squared residual norm for `L` plus `‖P_L y - P_{L₀} y‖²`. -/
theorem norm_sq_sub_starProjection_eq_add {L₀ L : Submodule 𝕜 F} [L₀.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hL : L₀ ≤ L) (y : F) :
    ‖y - L₀.starProjection y‖ ^ 2 =
      ‖y - L.starProjection y‖ ^ 2 + ‖L.starProjection y - L₀.starProjection y‖ ^ 2 := by
  have hperp : ⟪y - L.starProjection y, L.starProjection y - L₀.starProjection y⟫_𝕜 = 0 :=
    inner_eq_zero_symm.mp <| L.sub_starProjection_mem_orthogonal y _ <|
      L.sub_mem (L.starProjection_apply_mem y) (hL (L₀.starProjection_apply_mem y))
  rw [← sub_add_sub_cancel y (L.starProjection y), sq, sq, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp]

end Nested

/-! ### Coefficient of determination `R²` -/

section CoeffOfDetermination

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The coefficient of determination `R²` of an observation `y` for a model subspace `L` relative
to a baseline submodel `L₀`, defined as `‖P_L y - P_{L₀} y‖² / ‖y - P_{L₀} y‖²`. -/
def coeffOfDetermination (L L₀ : Submodule ℝ F) [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (y : F) : ℝ :=
  ‖L.starProjection y - L₀.starProjection y‖ ^ 2 / ‖y - L₀.starProjection y‖ ^ 2

private theorem sq_norm_sub_starProjection_ne_zero {L₀ : Submodule ℝ F}
    [L₀.HasOrthogonalProjection] {y : F} (hy : y ∉ L₀) :
    ‖y - L₀.starProjection y‖ ^ 2 ≠ 0 := by
  refine pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h ↦ hy ?_)
  exact L₀.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm

/-- For `L₀ ≤ L` and `y ∉ L₀`, `R² = 1 - RSS / RSS₀`. -/
theorem coeffOfDetermination_eq_one_sub {L L₀ : Submodule ℝ F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) {y : F} (hy : y ∉ L₀) :
    coeffOfDetermination L L₀ y =
      1 - ‖y - L.starProjection y‖ ^ 2 / ‖y - L₀.starProjection y‖ ^ 2 := by
  have hden := sq_norm_sub_starProjection_ne_zero hy
  have hpyth := norm_sq_sub_starProjection_eq_add hL y
  have hnum : ‖L.starProjection y - L₀.starProjection y‖ ^ 2 =
      ‖y - L₀.starProjection y‖ ^ 2 - ‖y - L.starProjection y‖ ^ 2 := by linarith
  rw [coeffOfDetermination, hnum, sub_div, div_self hden]

/-- For `L₀ ≤ L`, the coefficient of determination lies in `[0, 1]`. -/
theorem coeffOfDetermination_mem_Icc {L L₀ : Submodule ℝ F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) (y : F) :
    coeffOfDetermination L L₀ y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), div_le_one_of_le₀ ?_ (sq_nonneg _)⟩
  rw [norm_sq_sub_starProjection_eq_add hL y]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- For `L₀ ≤ L` and `y ∉ L₀`, `R² = 1` if and only if `y ∈ L`. -/
theorem coeffOfDetermination_eq_one_iff {L L₀ : Submodule ℝ F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) {y : F} (hy : y ∉ L₀) :
    coeffOfDetermination L L₀ y = 1 ↔ y ∈ L := by
  rw [coeffOfDetermination_eq_one_sub hL hy, sub_eq_self, div_eq_zero_iff,
    or_iff_left (sq_norm_sub_starProjection_ne_zero hy), sq_eq_zero_iff, norm_eq_zero,
    sub_eq_zero, eq_comm, L.starProjection_eq_self_iff]

/-- For `L₀ ≤ L`, `R² = 0` if and only if `P_L y ∈ L₀`. -/
theorem coeffOfDetermination_eq_zero_iff {L L₀ : Submodule ℝ F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) (y : F) :
    coeffOfDetermination L L₀ y = 0 ↔ L.starProjection y ∈ L₀ := by
  have hproj : L.starProjection y = L₀.starProjection y ↔ L.starProjection y ∈ L₀ := by
    refine ⟨fun h ↦ h ▸ L₀.starProjection_apply_mem y, fun h ↦ ?_⟩
    have hcomp := congrArg (fun f ↦ f y) (L₀.starProjection_comp_starProjection_of_le hL)
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [← hcomp, L₀.starProjection_eq_self_iff.mpr h]
  rw [coeffOfDetermination, div_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, hproj]
  refine ⟨fun h ↦ h.elim id fun hy ↦ ?_, Or.inl⟩
  have hy₀ : y ∈ L₀ := L₀.starProjection_eq_self_iff.mp hy.symm
  rwa [L.starProjection_eq_self_iff.mpr (hL hy₀)]

/-- For `L₀ ≤ L`, the coefficient of determination equals the squared cosine of the angle between
`y - P_{L₀} y` and `P_L y - P_{L₀} y`. -/
theorem coeffOfDetermination_eq_sq_inner_div {L L₀ : Submodule ℝ F} [L.HasOrthogonalProjection]
    [L₀.HasOrthogonalProjection] (hL : L₀ ≤ L) (y : F) :
    coeffOfDetermination L L₀ y =
      ⟪y - L₀.starProjection y, L.starProjection y - L₀.starProjection y⟫ ^ 2 /
        (‖y - L₀.starProjection y‖ ^ 2 * ‖L.starProjection y - L₀.starProjection y‖ ^ 2) := by
  have hperp : ⟪y - L.starProjection y, L.starProjection y - L₀.starProjection y⟫ = 0 :=
    inner_eq_zero_symm.mp <| L.sub_starProjection_mem_orthogonal y _ <|
      L.sub_mem (L.starProjection_apply_mem y) (hL (L₀.starProjection_apply_mem y))
  have hinner : ⟪y - L₀.starProjection y, L.starProjection y - L₀.starProjection y⟫ =
      ‖L.starProjection y - L₀.starProjection y‖ ^ 2 := by
    rw [← sub_add_sub_cancel y (L.starProjection y), inner_add_left, hperp, zero_add,
      real_inner_self_eq_norm_sq]
  rw [coeffOfDetermination, hinner]
  by_cases h : ‖L.starProjection y - L₀.starProjection y‖ ^ 2 = 0
  · simp [h]
  · rw [pow_two (‖L.starProjection y - L₀.starProjection y‖ ^ 2), mul_div_mul_right _ _ h]

end CoeffOfDetermination

end Submodule

/-! ### Linearly constrained least squares -/

namespace LinearMap

section ConstrainedMultiplier

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Exact Pythagorean decomposition for linearly constrained least squares. If `bh` is an
unconstrained least-squares solution for `y` and `(u, w)` satisfies `X† (X u) = C† w` and
`C u = C bh - d`, then every feasible `b` with `C b = d` satisfies
`‖y - X b‖² = ‖y - X bh‖² + ⟪w, C bh - d⟫ + ‖X (bh - u - b)‖²`. -/
theorem sq_norm_sub_eq_add_inner_add (X : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (d : G) (y : F)
    {bh u b : E} {w : G} (hbh : X.IsLeastSquares y bh)
    (hu : X.adjoint (X u) = C.adjoint w) (hw : C u = C bh - d) (hb : C b = d) :
    ‖y - X b‖ ^ 2 = ‖y - X bh‖ ^ 2 + ⟪w, C bh - d⟫ + ‖X (bh - u - b)‖ ^ 2 := by
  have hperp₁ : ⟪y - X bh, X (bh - b)⟫ = 0 :=
    inner_eq_zero_symm.mp <| (isLeastSquares_iff_sub_mem_orthogonal_range.mp hbh) _
      (mem_range_self X (bh - b))
  have hsplit₁ : ‖y - X b‖ ^ 2 = ‖y - X bh‖ ^ 2 + ‖X (bh - b)‖ ^ 2 := by
    have hEq : y - X b = (y - X bh) + X (bh - b) := by rw [map_sub]; abel
    rw [hEq, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp₁]
  have hCdiff : C (bh - u - b) = 0 := by rw [map_sub, map_sub, hw, hb]; abel
  have hperp₂ : ⟪X u, X (bh - u - b)⟫ = 0 := by
    rw [← adjoint_inner_left, hu, adjoint_inner_left, hCdiff, inner_zero_right]
  have hsplit₂ : ‖X (bh - b)‖ ^ 2 = ‖X u‖ ^ 2 + ‖X (bh - u - b)‖ ^ 2 := by
    have hEq : X (bh - b) = X u + X (bh - u - b) := by
      rw [← map_add]; congr 1; abel
    rw [hEq, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp₂]
  have hXu : ‖X u‖ ^ 2 = ⟪w, C bh - d⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_left, hu, adjoint_inner_left, hw]
  linarith

/-- Under the multiplier equations `X† (X u) = C† w` and `C u = C bh - d`, the point `bh - u` is
feasible (`C (bh - u) = d`) and achieves residual sum of squares
`‖y - X bh‖² + ⟪w, C bh - d⟫`. -/
theorem sq_norm_sub_sub_eq_add_inner (X : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (d : G) (y : F)
    {bh u : E} {w : G} (hbh : X.IsLeastSquares y bh)
    (hu : X.adjoint (X u) = C.adjoint w) (hw : C u = C bh - d) :
    C (bh - u) = d ∧ ‖y - X (bh - u)‖ ^ 2 = ‖y - X bh‖ ^ 2 + ⟪w, C bh - d⟫ := by
  have hfeas : C (bh - u) = d := by rw [map_sub, hw, sub_sub_cancel]
  refine ⟨hfeas, ?_⟩
  have h := sq_norm_sub_eq_add_inner_add X C d y hbh hu hw hfeas
  simp only [sub_self, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at h
  exact h

/-- **Linearly constrained least squares, multiplier form.** If `bh` is a least-squares solution
for `y` and `(u, w)` satisfies `X† (X u) = C† w` and `C u = C bh - d`, then the least constrained
residual sum of squares over `{b | C b = d}` is `‖y - X bh‖² + ⟪w, C bh - d⟫`, attained at
`bh - u`. No rank assumption is made on `X` or `C`. -/
theorem isLeast_image_sq_norm_sub_of_adjoint_apply_eq (X : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (d : G)
    (y : F) {bh u : E} {w : G} (hbh : X.IsLeastSquares y bh)
    (hu : X.adjoint (X u) = C.adjoint w) (hw : C u = C bh - d) :
    IsLeast ((fun b : E ↦ ‖y - X b‖ ^ 2) '' {b | C b = d})
      (‖y - X bh‖ ^ 2 + ⟪w, C bh - d⟫) := by
  obtain ⟨hfeas, hval⟩ := sq_norm_sub_sub_eq_add_inner X C d y hbh hu hw
  refine ⟨⟨bh - u, hfeas, hval⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  dsimp only
  rw [sq_norm_sub_eq_add_inner_add X C d y hbh hu hw hb]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Existence of multipliers.** A pair `(u, w)` solving `X† (X u) = C† w` and `C u = C bh - d`
exists if and only if the constraint `C b = d` is feasible (`d ∈ range C`). -/
theorem exists_multiplier_iff_mem_range (X : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (d : G) (bh : E) :
    (∃ (u : E) (w : G), X.adjoint (X u) = C.adjoint w ∧ C u = C bh - d) ↔
      d ∈ LinearMap.range C := by
  refine ⟨fun ⟨u, _, _, hw⟩ ↦ ⟨bh - u, by rw [map_sub, hw, sub_sub_cancel]⟩, ?_⟩
  rintro ⟨b₀, rfl⟩
  set M : Submodule ℝ F := Submodule.map X (LinearMap.ker C)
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

/-! ### Subspace form of linearly constrained least squares -/

section ConstrainedSubspace

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G]

private theorem isLeast_sq_norm_sub_map_ker (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G) (d : G) (y : F)
    {b₀ : E} [(Submodule.map X (LinearMap.ker C)).HasOrthogonalProjection] (hb₀ : C b₀ = d) :
    IsLeast ((fun b : E ↦ ‖y - X b‖ ^ 2) '' {b | C b = d})
      (‖(y - X b₀) - (Submodule.map X (LinearMap.ker C)).starProjection (y - X b₀)‖ ^ 2) := by
  set L₀ : Submodule 𝕜 F := Submodule.map X (LinearMap.ker C)
  obtain ⟨k, hk, hXk⟩ := L₀.starProjection_apply_mem (y - X b₀)
  refine ⟨⟨b₀ + k, show C (b₀ + k) = d by rw [map_add, hb₀, LinearMap.mem_ker.mp hk, add_zero],
    ?_⟩, ?_⟩
  · dsimp only
    have hEq : y - X (b₀ + k) = (y - X b₀) - L₀.starProjection (y - X b₀) := by
      rw [map_add, hXk]; abel
    rw [hEq]
  · rintro _ ⟨b, hb, rfl⟩
    dsimp only
    have hmem : X (b - b₀) ∈ L₀ :=
      ⟨b - b₀, SetLike.mem_coe.mpr (by rw [LinearMap.mem_ker, map_sub, hb, hb₀, sub_self]), rfl⟩
    have hperp : ⟪(y - X b₀) - L₀.starProjection (y - X b₀),
        L₀.starProjection (y - X b₀) - X (b - b₀)⟫_𝕜 = 0 :=
      inner_eq_zero_symm.mp <| L₀.sub_starProjection_mem_orthogonal (y - X b₀) _ <|
        L₀.sub_mem (L₀.starProjection_apply_mem (y - X b₀)) hmem
    have hEq : y - X b =
        ((y - X b₀) - L₀.starProjection (y - X b₀)) +
          (L₀.starProjection (y - X b₀) - X (b - b₀)) := by
      rw [map_sub X]; abel
    rw [hEq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp, ← sq, ← sq]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Linearly constrained least squares, subspace form.** For any feasible point `b₀` with
`C b₀ = d` and any unconstrained least-squares solution `bh` for `y`, the least constrained
residual sum of squares equals `‖y - X bh‖² + ‖P_K (y - X b₀)‖²`, where
`K = range X ⊓ (map X (ker C))ᗮ`. -/
theorem isLeast_image_sq_norm_sub_eq_add_norm_sq_starProjection (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G)
    (d : G) (y : F) {bh b₀ : E}
    [(LinearMap.range X).HasOrthogonalProjection]
    [(Submodule.map X (LinearMap.ker C)).HasOrthogonalProjection]
    [(LinearMap.range X ⊓ (Submodule.map X (LinearMap.ker C))ᗮ).HasOrthogonalProjection]
    (hbh : X.IsLeastSquares y bh) (hb₀ : C b₀ = d) :
    IsLeast ((fun b : E ↦ ‖y - X b‖ ^ 2) '' {b | C b = d})
      (‖y - X bh‖ ^ 2 +
        ‖(LinearMap.range X ⊓ (Submodule.map X (LinearMap.ker C))ᗮ).starProjection
          (y - X b₀)‖ ^ 2) := by
  set L : Submodule 𝕜 F := LinearMap.range X
  set L₀ : Submodule 𝕜 F := Submodule.map X (LinearMap.ker C)
  have hle : L₀ ≤ L := by
    rintro _ ⟨k, _, rfl⟩
    exact mem_range_self X k
  have hres : (y - X b₀) - L.starProjection (y - X b₀) = y - X bh := by
    rw [map_sub, L.starProjection_eq_self_iff.mpr (mem_range_self X b₀),
      ← isLeastSquares_iff_apply_eq_starProjection.mp hbh]
    abel
  have hmin : ‖(y - X b₀) - L₀.starProjection (y - X b₀)‖ ^ 2 =
      ‖y - X bh‖ ^ 2 + ‖(L ⊓ L₀ᗮ).starProjection (y - X b₀)‖ ^ 2 := by
    rw [Submodule.norm_sq_sub_starProjection_eq_add hle (y - X b₀),
      Submodule.starProjection_sub_starProjection_eq_inf_orthogonal hle (y - X b₀), hres]
  rw [← hmin]
  exact isLeast_sq_norm_sub_map_ker X C d y hb₀

end ConstrainedSubspace

section ConstrainedSubspaceMultiplier

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- In finite dimensions, the multiplier increase `⟪w, C bh - d⟫` equals the squared norm of the
orthogonal projection of `y - X b₀` onto `range X ⊓ (map X (ker C))ᗮ`. -/
theorem inner_eq_norm_sq_starProjection_of_adjoint_apply_eq
    (X : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] G) (d : G) (y : F) {bh u b₀ : E} {w : G}
    (hbh : X.IsLeastSquares y bh) (hu : X.adjoint (X u) = C.adjoint w)
    (hw : C u = C bh - d) (hb₀ : C b₀ = d) :
    ⟪w, C bh - d⟫ =
      ‖(LinearMap.range X ⊓ (Submodule.map X (LinearMap.ker C))ᗮ).starProjection
        (y - X b₀)‖ ^ 2 := by
  have h1 := isLeast_image_sq_norm_sub_of_adjoint_apply_eq X C d y hbh hu hw
  have h2 := isLeast_image_sq_norm_sub_eq_add_norm_sq_starProjection X C d y hbh hb₀
  exact add_left_cancel (h1.unique h2)

end ConstrainedSubspaceMultiplier

section ConstrainedSubspaceDim

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [AddCommGroup G] [Module 𝕜 G]

/-- When every constraint component is estimable (`ker X ≤ ker C`), the constraint subspace
`range X ⊓ (map X (ker C))ᗮ` has dimension equal to the rank of `C`. -/
theorem finrank_range_inf_orthogonal_map_ker (X : E →ₗ[𝕜] F) (C : E →ₗ[𝕜] G)
    (hker : LinearMap.ker X ≤ LinearMap.ker C) :
    Module.finrank 𝕜 ↥(LinearMap.range X ⊓ (Submodule.map X (LinearMap.ker C))ᗮ) =
      Module.finrank 𝕜 (LinearMap.range C) := by
  have : FiniteDimensional 𝕜 (LinearMap.range X) := Module.Finite.range X
  have hle : Submodule.map X (LinearMap.ker C) ≤ LinearMap.range X := by
    rintro _ ⟨k, _, rfl⟩
    exact mem_range_self X k
  rw [Submodule.finrank_inf_orthogonal_eq_sub hle]
  have hX := LinearMap.finrank_range_add_finrank_ker X
  have hC := LinearMap.finrank_range_add_finrank_ker C
  have hdom := LinearMap.finrank_range_add_finrank_ker (X.domRestrict (LinearMap.ker C))
  have hrange : LinearMap.range (X.domRestrict (LinearMap.ker C)) =
      Submodule.map X (LinearMap.ker C) := by
    ext v
    simp [Submodule.mem_map]
  have hker_eq : LinearMap.ker (X.domRestrict (LinearMap.ker C)) =
      (LinearMap.ker X).comap (LinearMap.ker C).subtype := by
    ext x
    simp [LinearMap.mem_ker]
  have hker_dim : Module.finrank 𝕜 (LinearMap.ker (X.domRestrict (LinearMap.ker C))) =
      Module.finrank 𝕜 (LinearMap.ker X) := by
    rw [hker_eq]
    exact (Submodule.comapSubtypeEquivOfLe hker).finrank_eq
  rw [hrange, hker_dim] at hdom
  omega

end ConstrainedSubspaceDim

/-! ### Explicit form under full-rank assumptions -/

section ConstrainedExplicit

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

private theorem isUnit_end_of_bijective {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {T : Module.End 𝕜 V} (hT : Function.Bijective T) : IsUnit T := by
  let e : V ≃ₗ[𝕜] V := LinearEquiv.ofBijective T hT
  exact ⟨⟨T, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
    LinearMap.ext e.symm_apply_apply⟩, rfl⟩

/-- If `X` is injective, the Gram operator `X† ∘ₗ X` is bijective. -/
theorem bijective_adjoint_comp_self_of_injective {X : E →ₗ[𝕜] F} (hX : Function.Injective X) :
    Function.Bijective (X.adjoint ∘ₗ X) := by
  have hinj : Function.Injective (X.adjoint ∘ₗ X) := fun x y hxy ↦ by
    have h0 : X.adjoint (X (x - y)) = 0 := by
      simpa [map_sub] using sub_eq_zero.mpr hxy
    have hnorm : ⟪X (x - y), X (x - y)⟫_𝕜 = 0 := by
      rw [← adjoint_inner_right, h0, inner_zero_right]
    exact sub_eq_zero.mp (hX (by rw [inner_self_eq_zero.mp hnorm, map_zero]))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- If `X` is injective and `C` is surjective, then `C ∘ₗ (X† ∘ₗ X)⁻¹ ∘ₗ C†` is bijective. -/
theorem bijective_comp_ringInverse_adjoint_comp_self_comp_adjoint {X : E →ₗ[𝕜] F}
    {C : E →ₗ[𝕜] G} (hX : Function.Injective X) (hC : Function.Surjective C) :
    Function.Bijective (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint) := by
  have hXtX : IsUnit (X.adjoint ∘ₗ X) :=
    isUnit_end_of_bijective (bijective_adjoint_comp_self_of_injective hX)
  have hinj : Function.Injective (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint) :=
    (injective_iff_map_eq_zero _).mpr fun w hw ↦ by
      set z : E := Ring.inverse (X.adjoint ∘ₗ X) (C.adjoint w)
      have hXz : X.adjoint (X z) = C.adjoint w := by
        have hmul := congrArg (fun f : Module.End 𝕜 E ↦ f (C.adjoint w))
          (Ring.mul_inverse_cancel (X.adjoint ∘ₗ X) hXtX)
        simpa [mul_apply_eq_comp, z] using hmul
      have hXz0 : X z = 0 := by
        apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
        rw [← adjoint_inner_right, hXz, adjoint_inner_right]
        have hCz : C z = 0 := by simpa [z] using hw
        rw [hCz, inner_zero_left]
      have hCw0 : C.adjoint w = 0 := by
        rw [← hXz, hXz0, map_zero]
      obtain ⟨v, rfl⟩ := hC w
      apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
      rw [← adjoint_inner_right, hCw0, inner_zero_right]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end ConstrainedExplicit

section ConstrainedExplicitReal

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

private theorem explicit_multiplier_eqs {X : E →ₗ[ℝ] F} {C : E →ₗ[ℝ] G}
    (hX : Function.Injective X) (hC : Function.Surjective C) (d : G) (bh : E) :
    let S : Module.End ℝ G := C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint
    let w : G := Ring.inverse S (C bh - d)
    let u : E := Ring.inverse (X.adjoint ∘ₗ X) (C.adjoint w)
    X.adjoint (X u) = C.adjoint w ∧ C u = C bh - d := by
  intro S w u
  have hXtX : IsUnit (X.adjoint ∘ₗ X) :=
    isUnit_end_of_bijective (bijective_adjoint_comp_self_of_injective hX)
  have hS : IsUnit S := isUnit_end_of_bijective
    (bijective_comp_ringInverse_adjoint_comp_self_comp_adjoint hX hC)
  have hu : X.adjoint (X u) = C.adjoint w := by
    have h := congrArg (fun f : Module.End ℝ E ↦ f (C.adjoint w))
      (Ring.mul_inverse_cancel (X.adjoint ∘ₗ X) hXtX)
    simpa [mul_apply_eq_comp, u] using h
  have hw : C u = C bh - d := by
    have h := congrArg (fun f : Module.End ℝ G ↦ f (C bh - d))
      (Ring.mul_inverse_cancel S hS)
    simpa [mul_apply_eq_comp, S, w, u] using h
  exact ⟨hu, hw⟩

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

/-- **Linearly constrained least squares, explicit form (unique minimizer).** When `X` is injective
and `C` is surjective, a vector `b` minimizes `‖y - X b‖²` subject to `C b = d` if and only if
`b = bh - (X† X)⁻¹ (C† ((C (X† X)⁻¹ C†)⁻¹ (C bh - d)))`. -/
theorem isMin_constrained_sq_norm_sub_iff_eq_sub_ringInverse {X : E →ₗ[ℝ] F} {C : E →ₗ[ℝ] G}
    (hX : Function.Injective X) (hC : Function.Surjective C) (d : G) (y : F) {bh : E}
    (hbh : X.IsLeastSquares y bh) (b : E) :
    (C b = d ∧ ∀ b' : E, C b' = d → ‖y - X b‖ ^ 2 ≤ ‖y - X b'‖ ^ 2) ↔
      b = bh - Ring.inverse (X.adjoint ∘ₗ X)
        (C.adjoint (Ring.inverse (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint)
          (C bh - d))) := by
  set w : G := Ring.inverse (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint) (C bh - d)
  set u : E := Ring.inverse (X.adjoint ∘ₗ X) (C.adjoint w)
  obtain ⟨hu, hw⟩ := explicit_multiplier_eqs hX hC d bh
  obtain ⟨hfeas, hval⟩ := sq_norm_sub_sub_eq_add_inner X C d y hbh hu hw
  constructor
  · rintro ⟨hb, hmin⟩
    have hle := hmin (bh - u) hfeas
    rw [sq_norm_sub_eq_add_inner_add X C d y hbh hu hw hb, hval] at hle
    have hX0 : X (bh - u - b) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    exact (sub_eq_zero.mp (hX (by rw [hX0, map_zero]))).symm
  · rintro rfl
    refine ⟨hfeas, fun b' hb' ↦ ?_⟩
    rw [hval, sq_norm_sub_eq_add_inner_add X C d y hbh hu hw hb']
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- When `X` is injective and `C` is surjective, the linearly constrained least-squares problem
has a unique minimizer. -/
theorem existsUnique_constrained_sq_norm_sub_min {X : E →ₗ[ℝ] F} {C : E →ₗ[ℝ] G}
    (hX : Function.Injective X) (hC : Function.Surjective C) (d : G) (y : F) :
    ∃! b : E, C b = d ∧ ∀ b' : E, C b' = d → ‖y - X b‖ ^ 2 ≤ ‖y - X b'‖ ^ 2 := by
  obtain ⟨bh, hbh⟩ := X.exists_isLeastSquares y
  refine ⟨_, (isMin_constrained_sq_norm_sub_iff_eq_sub_ringInverse hX hC d y hbh _).mpr rfl,
    fun b hb ↦ (isMin_constrained_sq_norm_sub_iff_eq_sub_ringInverse hX hC d y hbh b).mp hb⟩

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
      Submodule.coeffOfDetermination (⊤ : Submodule ℝ ℝ) (⊥ : Submodule ℝ ℝ) 0 ≠ 1 := by
  refine ⟨Submodule.mem_top, ?_⟩
  simp [Submodule.coeffOfDetermination]

/-- The estimability condition `ker X ≤ ker C` is necessary in
`LinearMap.finrank_range_inf_orthogonal_map_ker`: for `X = 0` and `C = id` on `ℝ`, the constraint
subspace has dimension `0` while `range C` has dimension `1`. -/
example :
    let X : ℝ →ₗ[ℝ] ℝ := 0
    let C : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    Module.finrank ℝ ↥(LinearMap.range X ⊓ (Submodule.map X (LinearMap.ker C))ᗮ) ≠
      Module.finrank ℝ (LinearMap.range C) := by
  dsimp only
  rw [LinearMap.range_zero, bot_inf_eq, finrank_bot, LinearMap.range_id, finrank_top,
    Module.finrank_self]
  exact zero_ne_one

/-- Surjectivity of `C` is necessary in
`LinearMap.bijective_comp_ringInverse_adjoint_comp_self_comp_adjoint`: for `X = id` and `C = 0`
on `ℝ`, `C ∘ₗ (X† ∘ₗ X)⁻¹ ∘ₗ C† = 0` is not bijective. -/
example :
    let X : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    let C : ℝ →ₗ[ℝ] ℝ := 0
    ¬ Function.Bijective (C ∘ₗ Ring.inverse (X.adjoint ∘ₗ X) ∘ₗ C.adjoint) := by
  dsimp only
  intro h
  have h0 := h.left (a₁ := (0 : ℝ)) (a₂ := (1 : ℝ)) (by simp)
  exact zero_ne_one h0

end Sharpness

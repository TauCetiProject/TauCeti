/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Operator.BilinFormSpace
import TauCeti.Analysis.InnerProductSpace.Projection.Nested

/-!
# Bilinear maps and orthogonal projections

Let `B` be a bilinear map on `E × F`, for inner product spaces `E` and `F`, with values in a vector
space. In orthonormal bases, `B v w = ∑ i, ∑ j, (⟪b i, v⟫ * ⟪c j, w⟫) • B (b i) (c j)`. If `b` and
`c` are orthonormal bases of finite-dimensional subspaces `U` and `V` only, the right-hand side is
the *compression* `B (P_U v) (P_V w)` of `B` to `U` and `V`.

For a bounded bilinear map, compressions to nested subspaces are close: if `‖B x y‖ ≤ C ‖x‖ ‖y‖`,
`U ≤ U'` and `V ≤ V'`, then
`‖B (P_{U'} x) (P_{V'} y) - B (P_U x) (P_V y)‖ ≤ C (‖x‖ ‖P_{Vᗮ} y‖ + ‖P_{Uᗮ} x‖ ‖y‖)`.
Summing over a finite family of vectors and using the Cauchy–Schwarz inequality, the compressions of
the sum of squares `∑ d, B d (z d) (z d)` to `V ≤ W` differ by at most
`2 C √(∑ ‖z d‖²) √(∑ ‖P_{Vᗮ} (z d)‖²)`. When the `z d` are the increments of a path along a
partition, the two sums are the quadratic variations of the path and of its component orthogonal to
`V` along that partition; the bound does not depend on the partition otherwise.

## Main results

* `OrthonormalBasis.apply_apply_eq_sum`: a bilinear map in orthonormal bases.
* `OrthonormalBasis.apply_starProjection_starProjection_eq_sum`: the compression of a bilinear map
  in orthonormal bases of the subspaces.
* `Submodule.norm_apply_starProjection_sub_le`: comparison of two compressions of a bounded bilinear
  map.
* `Submodule.norm_sum_apply_starProjection_sub_le`: comparison of two compressions of a sum of
  squares.
* `TauCeti.BilinFormSpace₂.sum_smul_evalL_eq_sum_evalL_starProjection`,
  `TauCeti.BilinFormSpace₂.norm_sum_evalL_starProjection_sub_le`: the same two facts for the
  evaluations of bilinear forms, in the dual of the space of bilinear forms.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, de Gruyter, 1982, Section 26.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Ito/TraceQuadVariation.lean` by Rémy Degenne, declarations
`sum_sum_evalL_mul_inner`, `sum_smul_evalL_apply` and `abs_sum_sub_apply_starProjection_le`. The
statements are generalized to vector-valued bilinear maps on two spaces, and the comparison bound is
improved: there it has the additional term `C ∑ ‖P_{Vᗮ} (z d)‖²`.
-/

public section

open scoped InnerProductSpace

variable {𝕜 E F G ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace OrthonormalBasis

variable [AddCommGroup G] [Module 𝕜 G] [Fintype ι] [Fintype κ]

/-- **A bilinear map in orthonormal bases**: `B v w` is the sum over `i` and `j` of the products
`⟪b i, v⟫ ⟪c j, w⟫` times the values `B (b i) (c j)`. -/
theorem apply_apply_eq_sum (b : OrthonormalBasis ι 𝕜 E) (c : OrthonormalBasis κ 𝕜 F)
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (v : E) (w : F) :
    B v w = ∑ i, ∑ j, (⟪b i, v⟫_𝕜 * ⟪c j, w⟫_𝕜) • B (b i) (c j) := by
  conv_lhs => rw [← b.sum_repr' v, ← c.sum_repr' w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- **The compression of a bilinear map in orthonormal bases**: for orthonormal bases `b` and `c` of
subspaces `U` and `V`, the sum over `i` and `j` of `⟪b i, v⟫ ⟪c j, w⟫` times `B (b i) (c j)` is the
value of `B` at the orthogonal projections of `v` onto `U` and of `w` onto `V`. -/
theorem apply_starProjection_starProjection_eq_sum {U : Submodule 𝕜 E} {V : Submodule 𝕜 F}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (b : OrthonormalBasis ι 𝕜 U)
    (c : OrthonormalBasis κ 𝕜 V) (B : E →ₗ[𝕜] F →ₗ[𝕜] G) (v : E) (w : F) :
    B (U.starProjection v) (V.starProjection w) =
      ∑ i, ∑ j, (⟪(b i : E), v⟫_𝕜 * ⟪(c j : F), w⟫_𝕜) • B (b i) (c j) := by
  simpa using b.apply_apply_eq_sum c (B.compl₁₂ U.subtype V.subtype)
    (U.orthogonalProjectionOnto v) (V.orthogonalProjectionOnto w)

end OrthonormalBasis

namespace Submodule

variable [SeminormedAddCommGroup G] [Module 𝕜 G]

/-- **Comparison of two compressions of a bilinear map**: if `‖B x y‖ ≤ C ‖x‖ ‖y‖`, the values of
`B` at the projections of `(x, y)` onto `U' × V'` and onto smaller subspaces `U × V` differ by at
most `C (‖x‖ ‖P_{Vᗮ} y‖ + ‖P_{Uᗮ} x‖ ‖y‖)`. -/
theorem norm_apply_starProjection_sub_le {U U' : Submodule 𝕜 E} {V V' : Submodule 𝕜 F}
    [U.HasOrthogonalProjection] [U'.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    [V'.HasOrthogonalProjection] (hU : U ≤ U') (hV : V ≤ V') {B : E →ₗ[𝕜] F →ₗ[𝕜] G} {C : ℝ}
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (x : E) (y : F) :
    ‖B (U'.starProjection x) (V'.starProjection y) - B (U.starProjection x) (V.starProjection y)‖ ≤
      C * (‖x‖ * ‖Vᗮ.starProjection y‖ + ‖Uᗮ.starProjection x‖ * ‖y‖) := by
  rcases le_total C 0 with hC | hC
  · -- If `C ≤ 0`, then `B` vanishes and the right-hand side is nonnegative.
    have hB0 (x : E) (y : F) : ‖B x y‖ ≤ 0 := (hB x y).trans <|
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC (norm_nonneg x))
        (norm_nonneg y)
    refine ((norm_sub_le _ _).trans (add_nonpos (hB0 _ _) (hB0 _ _))).trans ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc]
    exact add_nonneg ((norm_nonneg _).trans (hB _ _)) ((norm_nonneg _).trans (hB _ _))
  have hx : ‖U'.starProjection x - U.starProjection x‖ ≤ ‖Uᗮ.starProjection x‖ := by
    simpa [starProjection_orthogonal'] using norm_starProjection_sub_starProjection_le hU x
  have hy : ‖V'.starProjection y - V.starProjection y‖ ≤ ‖Vᗮ.starProjection y‖ := by
    simpa [starProjection_orthogonal'] using norm_starProjection_sub_starProjection_le hV y
  have key : B (U'.starProjection x) (V'.starProjection y) -
      B (U.starProjection x) (V.starProjection y) =
      B (U.starProjection x) (V'.starProjection y - V.starProjection y) +
        B (U'.starProjection x - U.starProjection x) (V'.starProjection y) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [key, mul_add, ← mul_assoc, ← mul_assoc]
  refine norm_add_le_of_le ((hB _ _).trans ?_) ((hB _ _).trans ?_)
  · gcongr
    exact U.norm_starProjection_apply_le x
  · gcongr
    exact V'.norm_starProjection_apply_le y

/-- **Comparison of two compressions of a sum of squares**: if `‖B d x y‖ ≤ C ‖x‖ ‖y‖` for all `d`
in a finite set `D`, the sums over `D` of the values of `B d` at the projections of `(z d, z d)`
onto `W` and onto a smaller subspace `V` differ by at most
`2 C √(∑ ‖z d‖²) √(∑ ‖P_{Vᗮ} (z d)‖²)`. -/
theorem norm_sum_apply_starProjection_sub_le {V W : Submodule 𝕜 E} [V.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (hVW : V ≤ W) (D : Finset κ) {B : κ → E →ₗ[𝕜] E →ₗ[𝕜] G} {C : ℝ}
    (hB : ∀ d ∈ D, ∀ x y, ‖B d x y‖ ≤ C * ‖x‖ * ‖y‖) (z : κ → E) :
    ‖∑ d ∈ D, (B d (W.starProjection (z d)) (W.starProjection (z d)) -
        B d (V.starProjection (z d)) (V.starProjection (z d)))‖ ≤
      2 * C * (√(∑ d ∈ D, ‖z d‖ ^ 2) * √(∑ d ∈ D, ‖Vᗮ.starProjection (z d)‖ ^ 2)) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · simp
  rcases lt_or_ge C 0 with hC | hC
  · -- If `C < 0`, the bound on `B d₀ x x` forces every vector `x` to vanish.
    have hE (x : E) : x = 0 := by
      have := (norm_nonneg _).trans (hB d₀ hd₀ x x)
      rw [mul_assoc] at this
      exact norm_eq_zero.1 <| mul_self_eq_zero.1 <|
        (nonpos_of_mul_nonneg_right this hC).antisymm (mul_self_nonneg _)
    simp [hE]
  calc _ ≤ ∑ d ∈ D, 2 * C * (‖z d‖ * ‖Vᗮ.starProjection (z d)‖) :=
        norm_sum_le_of_le D fun d hd ↦
          (norm_apply_starProjection_sub_le hVW hVW (hB d hd) (z d) (z d)).trans_eq (by ring)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        gcongr
        exact Real.sum_mul_le_sqrt_mul_sqrt D _ _

end Submodule

namespace TauCeti.BilinFormSpace₂

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F']

/-- For orthonormal bases `b` of `U` and `c` of `V`, the combination of the evaluations at the pairs
`(b i, c j)` with coefficients `∑ d ∈ D, ⟪b i, x d⟫ ⟪c j, y d⟫` is the sum over `d ∈ D` of the
evaluations at the projections of `(x d, y d)` onto `U × V`. -/
theorem sum_smul_evalL_eq_sum_evalL_starProjection [Fintype ι] [Fintype κ] {U : Submodule ℝ F}
    {V : Submodule ℝ F'} [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℝ U) (c : OrthonormalBasis κ ℝ V) {δ : Type*} (D : Finset δ)
    (x : δ → F) (y : δ → F') :
    ∑ i, ∑ j, (∑ d ∈ D, ⟪(b i : F), x d⟫_ℝ * ⟪(c j : F'), y d⟫_ℝ) • evalL F F' (b i) (c j) =
      ∑ d ∈ D, evalL F F' (U.starProjection (x d)) (V.starProjection (y d)) := by
  have h (d : δ) := b.apply_starProjection_starProjection_eq_sum c (evalL F F').toLinearMap₁₂
    (x d) (y d)
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] at h
  simp only [h, Finset.sum_smul]
  rw [Finset.sum_comm (s := D)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- For subspaces `V ≤ W`, the sums over `d ∈ D` of the evaluations of bilinear forms at the
projections of `(z d, z d)` onto `W` and onto `V` differ, in the norm of the dual of the space of
bilinear forms, by at most `2 √(∑ ‖z d‖²) √(∑ ‖P_{Vᗮ} (z d)‖²)`. -/
theorem norm_sum_evalL_starProjection_sub_le {V W : Submodule ℝ F} [V.HasOrthogonalProjection]
    [W.HasOrthogonalProjection] (hVW : V ≤ W) (D : Finset κ) (z : κ → F) :
    ‖∑ d ∈ D, (evalL F F (W.starProjection (z d)) (W.starProjection (z d)) -
        evalL F F (V.starProjection (z d)) (V.starProjection (z d)))‖ ≤
      2 * (√(∑ d ∈ D, ‖z d‖ ^ 2) * √(∑ d ∈ D, ‖Vᗮ.starProjection (z d)‖ ^ 2)) := by
  simpa using Submodule.norm_sum_apply_starProjection_sub_le hVW D
    (B := fun _ ↦ (evalL F F).toLinearMap₁₂) (C := 1) (fun _ _ x y ↦ by simp) z

end TauCeti.BilinFormSpace₂

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
public import TauCeti.Analysis.Matrix.ConditionNumber
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Perturbation of least-squares problems

Let `T : E →ₗ[𝕜] F` be bounded below, `σ ‖v‖ ≤ ‖T v‖` with `σ > 0`, and let `S` be a
perturbation of `T` with `‖S v - T v‖ ≤ δ ‖v‖` and `δ ≥ 0`. The directed gap from the range of
`T` to that of `S` is at most `δ / σ`, because a vector `T w` of the first range differs from the
vector `S w` of the second by at most `δ ‖w‖ ≤ δ / σ ‖T w‖`. When `E` is finite-dimensional and
`δ < σ`, both maps are injective, so their ranges have the same dimension, the two directed gaps
coincide, and the gap `‖P_{range T} - P_{range S}‖` is at most `δ / σ` as well. For `δ ≥ σ` this
holds because the gap is at most `1`.

From this bound we obtain the perturbation theory of least-squares solutions. If `x` solves the
problem for `(T, b)` and `y` solves it for `(S, b')`, the residual `r = b - T x` is orthogonal to
the range of `T`, so its projection onto the range of `S` is at most `δ / σ ‖r‖`, with the
factor `δ / σ` and not `δ / (σ - δ)`. This gives
`(σ - δ) ‖x - y‖ ≤ δ / σ ‖r‖ + ‖b' - b‖ + δ ‖x‖`, and the residuals differ by at most
`δ / σ ‖b‖ + ‖b' - b‖`.

For matrices, with `σ` the least singular value of a matrix `A` of full column rank,
`δ = ‖ΔA‖₂ ≤ ε ‖A‖₂` and `‖Δb‖₂ ≤ ε ‖b‖₂`, these bounds give Wedin's theorem as stated by Higham,
in terms of the condition number `κ₂(A) = ‖A‖₂ / σ` (`Matrix.condTwo`).

## Main results

* `LinearMap.directedProjectionGap_range_le`: the directed gap from the range of `T` to the
  range of its perturbation `S` is at most `δ / σ`.
* `LinearMap.projectionGap_range_le`: the gap between the ranges of `T` and of its perturbation
  `S` is at most `δ / σ`.
* `LinearMap.IsLeastSquares.sub_mul_norm_sub_le`: the perturbation bound for least-squares
  solutions, `(σ - δ) ‖x - y‖ ≤ δ / σ ‖b - T x‖ + ‖b' - b‖ + δ ‖x‖`.
* `LinearMap.IsLeastSquares.norm_residual_sub_residual_le`: the perturbation bound for the
  residuals, `‖(b - T x) - (b' - S y)‖ ≤ δ / σ ‖b‖ + ‖b' - b‖`.
* `Matrix.leastSquares_perturbation`: **Wedin's least-squares perturbation theorem**. If `A` has
  full column rank, `‖ΔA‖₂ ≤ ε ‖A‖₂`, `‖Δb‖₂ ≤ ε ‖b‖₂` and `κ₂(A) ε < 1`, then `A + ΔA` has full
  column rank, and the least-squares solutions and residuals satisfy
  `‖x - y‖₂ ≤ κ₂ε / (1 - κ₂ε) (2 + (κ₂ + 1) ‖r‖₂ / (‖A‖₂ ‖x‖₂)) ‖x‖₂` and
  `‖r - s‖₂ ≤ (1 + 2κ₂) ε ‖b‖₂`.

The residual bound proved for linear maps gives the sharper constant `1 + κ₂` in the last
inequality.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 1996, Theorem 19.1,
  p. 392.
* P.-Å. Wedin, *Perturbation theory for pseudo-inverses*, BIT **13** (1973), 217–232.
-/

public section

open Submodule

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {T S : E →ₗ[𝕜] F} {σ δ : ℝ}

/-- A perturbation `S` of a map `T` bounded below by `σ`, of size `δ`, is bounded below by
`σ - δ`. -/
private theorem sub_mul_norm_le_norm_apply (hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖)
    (hST : ∀ v, ‖S v - T v‖ ≤ δ * ‖v‖) (v : E) : (σ - δ) * ‖v‖ ≤ ‖S v‖ := by
  have h := norm_sub_le (S v) (S v - T v)
  rw [sub_sub_cancel] at h
  linarith [hT v, hST v, sub_mul σ δ ‖v‖]

/-- A map bounded below by a positive constant is injective. -/
private theorem injective_of_mul_norm_le {c : ℝ} (hc : 0 < c) {X : E →ₗ[𝕜] F}
    (hX : ∀ v, c * ‖v‖ ≤ ‖X v‖) : Function.Injective X := by
  refine (injective_iff_map_eq_zero X).2 fun v hv ↦ norm_le_zero_iff.1 ?_
  have := hX v
  rw [hv, norm_zero] at this
  exact nonpos_of_mul_nonpos_right this hc

/-- **The directed gap between the ranges of a map and of its perturbation.** If
`σ ‖v‖ ≤ ‖T v‖` with `σ > 0` and `‖S v - T v‖ ≤ δ ‖v‖` with `δ ≥ 0`, then every vector of the
range of `T` has its component orthogonal to the range of `S` bounded by `δ / σ` times its
norm. -/
theorem directedProjectionGap_range_le [(range T).HasOrthogonalProjection]
    [(range S).HasOrthogonalProjection] (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖) (hST : ∀ v, ‖S v - T v‖ ≤ δ * ‖v‖) :
    directedProjectionGap (range T) (range S) ≤ δ / σ := by
  refine (directedProjectionGap_le_iff _ _ (div_nonneg hδ hσ.le)).2 ?_
  rintro _ ⟨w, rfl⟩
  -- `T w = S w - (S w - T w)`, and `S w` lies in the range of `S`.
  have hw : (range S)ᗮ.starProjection (T w) = -(range S)ᗮ.starProjection (S w - T w) := by
    rw [map_sub, starProjection_orthogonal_apply_eq_zero (mem_range_self S w), zero_sub, neg_neg]
  rw [hw, norm_neg]
  calc ‖(range S)ᗮ.starProjection (S w - T w)‖ ≤ ‖S w - T w‖ :=
        (range S)ᗮ.norm_starProjection_apply_le _
    _ ≤ δ * ‖w‖ := hST w
    _ ≤ δ / σ * ‖T w‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hσ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith [hT w]) hδ

variable [FiniteDimensional 𝕜 E]

/-- **The gap between the ranges of a map and of its perturbation.** If `σ ‖v‖ ≤ ‖T v‖` with
`σ > 0` and `‖S v - T v‖ ≤ δ ‖v‖` with `δ ≥ 0`, then `‖P_{range T} - P_{range S}‖ ≤ δ / σ`. For
`δ < σ` both ranges have the dimension of `E`, so the gap is the directed gap from the range of
`T`; for `δ ≥ σ` the bound holds because the gap is at most `1`. -/
theorem projectionGap_range_le (hσ : 0 < σ) (hδ : 0 ≤ δ) (hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖)
    (hST : ∀ v, ‖S v - T v‖ ≤ δ * ‖v‖) : projectionGap (range T) (range S) ≤ δ / σ := by
  rcases lt_or_ge δ σ with hδσ | hσδ
  · have hTi := injective_of_mul_norm_le hσ hT
    have hSi := injective_of_mul_norm_le (sub_pos.2 hδσ) (sub_mul_norm_le_norm_apply hT hST)
    rw [projectionGap_eq_directedProjectionGap_of_finrank_eq _ _
      ((finrank_range_of_inj hTi).trans (finrank_range_of_inj hSi).symm)]
    exact directedProjectionGap_range_le hσ hδ hT hST
  · exact (projectionGap_le_one _ _).trans ((one_le_div₀ hσ).2 hσδ)

/-- The projections onto the ranges of `T` and of its perturbation `S` differ at `v` by at most
`δ / σ ‖v‖`. -/
private theorem norm_starProjection_range_sub_le (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖) (hST : ∀ v, ‖S v - T v‖ ≤ δ * ‖v‖) (v : F) :
    ‖(range S).starProjection v - (range T).starProjection v‖ ≤ δ / σ * ‖v‖ := by
  rw [← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ v).trans ?_
  rw [← projectionGap_def, projectionGap_comm]
  exact mul_le_mul_of_nonneg_right (projectionGap_range_le hσ hδ hT hST) (norm_nonneg _)

/-- **Perturbation of least-squares solutions.** Let `σ ‖v‖ ≤ ‖T v‖` with `σ > 0` and
`‖S v - T v‖ ≤ δ ‖v‖` with `δ ≥ 0`. If `x` is a least-squares solution for `(T, b)` and `y` one
for `(S, b')`, then `(σ - δ) ‖x - y‖ ≤ δ / σ ‖b - T x‖ + ‖b' - b‖ + δ ‖x‖`. The bound has content
only for `δ < σ`, where it bounds `‖x - y‖`. -/
theorem IsLeastSquares.sub_mul_norm_sub_le {b b' : F} {x y : E} (hx : T.IsLeastSquares b x)
    (hy : S.IsLeastSquares b' y) (hσ : 0 < σ) (hδ : 0 ≤ δ) (hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖)
    (hST : ∀ v, ‖S v - T v‖ ≤ δ * ‖v‖) :
    (σ - δ) * ‖x - y‖ ≤ δ / σ * ‖b - T x‖ + ‖b' - b‖ + δ * ‖x‖ := by
  set P := (range S).starProjection
  have hr : (range T).starProjection (b - T x) = 0 :=
    (starProjection_apply_eq_zero_iff _).2 (isLeastSquares_iff_sub_mem_orthogonal_range.1 hx)
  -- `S (y - x) = P (b' - S x)`, and `b' - S x = r + (b' - b) - (S x - T x)`.
  have hSyx : S (y - x) = P (b - T x) + P ((b' - b) - (S x - T x)) := by
    have hP : S (y - x) = P (b' - S x) := by
      rw [map_sub, map_sub, isLeastSquares_iff_apply_eq_starProjection.1 hy,
        starProjection_eq_self_iff.2 (mem_range_self S x)]
    rw [hP, ← map_add]
    congr 1
    abel
  -- The residual is orthogonal to the range of `T`, so `P r = P r - P_{range T} r`.
  have hPr : ‖P (b - T x)‖ ≤ δ / σ * ‖b - T x‖ := by
    simpa only [hr, sub_zero] using norm_starProjection_range_sub_le hσ hδ hT hST (b - T x)
  calc (σ - δ) * ‖x - y‖ ≤ ‖S (y - x)‖ :=
        norm_sub_rev x y ▸ sub_mul_norm_le_norm_apply hT hST _
    _ ≤ ‖P (b - T x)‖ + ‖(b' - b) - (S x - T x)‖ := by
        rw [hSyx]
        exact (norm_add_le _ _).trans (add_le_add le_rfl ((range S).norm_starProjection_apply_le _))
    _ ≤ δ / σ * ‖b - T x‖ + (‖b' - b‖ + δ * ‖x‖) :=
        add_le_add hPr ((norm_sub_le _ _).trans (add_le_add le_rfl (hST x)))
    _ = δ / σ * ‖b - T x‖ + ‖b' - b‖ + δ * ‖x‖ := (add_assoc _ _ _).symm

/-- **Perturbation of least-squares residuals.** Let `σ ‖v‖ ≤ ‖T v‖` with `σ > 0` and
`‖S v - T v‖ ≤ δ ‖v‖` with `δ ≥ 0`. If `x` is a least-squares solution for `(T, b)` and `y` one
for `(S, b')`, then the residuals satisfy `‖(b - T x) - (b' - S y)‖ ≤ δ / σ ‖b‖ + ‖b' - b‖`. -/
theorem IsLeastSquares.norm_residual_sub_residual_le {b b' : F} {x y : E}
    (hx : T.IsLeastSquares b x) (hy : S.IsLeastSquares b' y) (hσ : 0 < σ) (hδ : 0 ≤ δ)
    (hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖) (hST : ∀ v, ‖S v - T v‖ ≤ δ * ‖v‖) :
    ‖(b - T x) - (b' - S y)‖ ≤ δ / σ * ‖b‖ + ‖b' - b‖ := by
  set P := (range S).starProjection
  set Q := (range T).starProjection
  -- The residuals are `b - Q b` and `b' - P b'`, whose difference is
  -- `(P b - Q b) - ((b' - b) - P (b' - b))`.
  have h : (b - T x) - (b' - S y) = (P b - Q b) - ((b' - b) - P (b' - b)) := by
    rw [isLeastSquares_iff_apply_eq_starProjection.1 hx,
      isLeastSquares_iff_apply_eq_starProjection.1 hy, map_sub]
    abel
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add (norm_starProjection_range_sub_le hσ hδ hT hST b) ?_)
  rw [← starProjection_orthogonal_val]
  exact (range S)ᗮ.norm_starProjection_apply_le _

end LinearMap

namespace Matrix

open scoped Matrix.Norms.L2Operator

/-- The scalar step from the perturbation bound for least-squares solutions to Wedin's form:
with `δ ≤ κ ε σ`, `D ≤ ε B` and `B ≤ κ σ X + R`, the bound `(σ - δ) Z ≤ δ / σ R + D + δ X` gives
`Z ≤ κε / (1 - κε) (2 + (κ + 1) R / (κ σ X)) X`. -/
private theorem le_wedin_bound {σ κ ε δ R X B D Z : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hε : 0 ≤ ε)
    (hκε : κ * ε < 1) (hR : 0 ≤ R) (hX : 0 < X) (hZ : 0 ≤ Z) (hδ : δ ≤ κ * ε * σ)
    (hD : D ≤ ε * B) (hB : B ≤ κ * σ * X + R) (h : (σ - δ) * Z ≤ δ / σ * R + D + δ * X) :
    Z ≤ κ * ε / (1 - κ * ε) * (2 + (κ + 1) * R / (κ * σ * X)) * X := by
  have h1κε : 0 < 1 - κ * ε := sub_pos.2 hκε
  have hδσ : δ / σ ≤ κ * ε := by rwa [div_le_iff₀ hσ]
  have key : σ * (1 - κ * ε) * Z ≤ 2 * (κ * ε) * σ * X + ε * (κ + 1) * R := by
    have e1 : σ * (1 - κ * ε) * Z ≤ (σ - δ) * Z := mul_le_mul_of_nonneg_right (by nlinarith) hZ
    have e2 : δ / σ * R ≤ κ * ε * R := mul_le_mul_of_nonneg_right hδσ hR
    have e3 : δ * X ≤ κ * ε * σ * X := mul_le_mul_of_nonneg_right hδ hX.le
    have e4 : ε * B ≤ ε * (κ * σ * X + R) := mul_le_mul_of_nonneg_left hB hε
    nlinarith
  have hrhs : κ * ε / (1 - κ * ε) * (2 + (κ + 1) * R / (κ * σ * X)) * X =
      (2 * (κ * ε) * σ * X + ε * (κ + 1) * R) / (σ * (1 - κ * ε)) := by
    field_simp
  rw [hrhs, le_div_iff₀ (mul_pos hσ h1κε), mul_comm]
  exact key

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Wedin's least-squares perturbation theorem.** Let `A` be an `m × n` matrix of full column
rank, `x` a nonzero least-squares solution for `(A, b)` with residual `r = b - A x`, and `y` a
least-squares solution for `(A + ΔA, b + Δb)` with residual `s`. If `‖ΔA‖₂ ≤ ε ‖A‖₂`,
`‖Δb‖₂ ≤ ε ‖b‖₂` and `κ₂(A) ε < 1`, then `A + ΔA` has full column rank,
`‖x - y‖₂ ≤ κ₂ε / (1 - κ₂ε) (2 + (κ₂ + 1) ‖r‖₂ / (‖A‖₂ ‖x‖₂)) ‖x‖₂`, and
`‖r - s‖₂ ≤ (1 + 2κ₂) ε ‖b‖₂`. -/
theorem leastSquares_perturbation {A ΔA : Matrix m n 𝕜} {b Δb : EuclideanSpace 𝕜 m}
    {x y : EuclideanSpace 𝕜 n} {ε : ℝ} (hA : A.rank = Fintype.card n) (hΔA : ‖ΔA‖ ≤ ε * ‖A‖)
    (hΔb : ‖Δb‖ ≤ ε * ‖b‖) (hκ : A.condTwo * ε < 1) (hx : (toEuclideanLin A).IsLeastSquares b x)
    (hy : (toEuclideanLin (A + ΔA)).IsLeastSquares (b + Δb) y) (hx₀ : x ≠ 0) :
    (A + ΔA).rank = Fintype.card n ∧
      ‖x - y‖ ≤ A.condTwo * ε / (1 - A.condTwo * ε) *
          (2 + (A.condTwo + 1) * ‖b - toEuclideanLin A x‖ / (‖A‖ * ‖x‖)) * ‖x‖ ∧
      ‖(b - toEuclideanLin A x) - (b + Δb - toEuclideanLin (A + ΔA) y)‖ ≤
        (1 + 2 * A.condTwo) * ε * ‖b‖ := by
  have : Nontrivial (EuclideanSpace 𝕜 n) := ⟨⟨x, 0, hx₀⟩⟩
  set T := toEuclideanLin A
  set σ := T.minimalStretch
  set κ := A.condTwo
  have hM (M : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) : ‖toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ := by
    rw [← norm_toContinuousLinearMap_toEuclideanLin]
    exact (toEuclideanLin M).toContinuousLinearMap.le_opNorm v
  have hσ : 0 < σ := T.minimalStretch_pos_iff.2 <|
    (injective_toEuclideanLin_iff A).2 ((rank_eq_card_iff_mulVec_injective A).1 hA)
  have hT : ∀ v, σ * ‖v‖ ≤ ‖T v‖ := T.minimalStretch_mul_norm_le_norm_apply
  have hST (v) : ‖toEuclideanLin (A + ΔA) v - T v‖ ≤ ‖ΔA‖ * ‖v‖ := by
    simpa [T] using hM ΔA v
  have hAκ : ‖A‖ = κ * σ := by
    rw [show κ = ‖A‖ / σ from condTwo_eq_l2_opNorm_div A, div_mul_cancel₀ _ hσ.ne']
  have hApos : 0 < ‖A‖ :=
    hσ.trans_le ((T.minimalStretch_le_norm).trans_eq (norm_toContinuousLinearMap_toEuclideanLin A))
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hΔA) hApos
  have hκ₀ : 0 ≤ κ := condTwo_nonneg A
  have hδ : ‖ΔA‖ ≤ κ * ε * σ := by rw [mul_right_comm, ← hAκ, mul_comm]; exact hΔA
  have hb : b + Δb - b = Δb := add_sub_cancel_left b Δb
  refine ⟨?_, ?_, ?_⟩
  · rw [rank_eq_card_iff_mulVec_injective, ← injective_toEuclideanLin_iff]
    exact LinearMap.injective_of_mul_norm_le (by nlinarith)
      (LinearMap.sub_mul_norm_le_norm_apply hT hST)
  · have h := hx.sub_mul_norm_sub_le hy hσ (norm_nonneg _) hT hST
    rw [hb] at h
    -- `‖b‖ ≤ ‖A x‖ + ‖r‖ ≤ κ σ ‖x‖ + ‖r‖`.
    have hbX : ‖b‖ ≤ κ * σ * ‖x‖ + ‖b - T x‖ := by
      linarith [norm_le_insert' b (T x), hAκ ▸ hM A x]
    rw [hAκ]
    exact le_wedin_bound hσ (pos_of_mul_pos_left (hAκ ▸ hApos) hσ.le) hε hκ (norm_nonneg _)
      (norm_pos_iff.2 hx₀) (norm_nonneg _) hδ hΔb hbX h
  · have h := hx.norm_residual_sub_residual_le hy hσ (norm_nonneg _) hT hST
    rw [hb] at h
    have e1 : ‖ΔA‖ / σ * ‖b‖ ≤ κ * ε * ‖b‖ :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hσ).2 hδ) (norm_nonneg _)
    have e2 : 0 ≤ κ * ε * ‖b‖ := by positivity
    linarith

end Matrix

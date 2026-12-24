/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.RankOne
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RankOneUpdate

/-!
# Broyden's update

Broyden's method for a nonlinear equation `f x = 0` replaces the derivative in Newton's method by
an approximation `B` that is corrected after every step. For a step `s` and the difference
`y = f (x + s) - f x` of the function values, **Broyden's update** is

`broydenUpdate B s y = B + (y - B s) s* / ‖s‖²`,

where `s*` is the functional `⟪s, ·⟫`. It is the rank-one change of `B` that satisfies the secant
equation `B₊ s = y` and agrees with `B` on the orthogonal complement of `s`. For `s = 0` it is
`B`.

The update is defined for continuous linear maps `B : E →L[𝕜] F` from an inner product space
`E` over `𝕜 = ℝ` or `ℂ` into a normed space `F`, by means of `TauCeti.rankOneDivNormSq`.

## Main definitions

* `TauCeti.broydenUpdate B s y`: Broyden's update of `B` for the step `s` and the difference `y`.
* `TauCeti.broydenStep f`: one step of Broyden's method on a pair `(x, B)`: with
  `s = -B⁻¹ (f x)`, the new pair is `(x + s, broydenUpdate B s (f (x + s) - f x))`.
* `TauCeti.broydenSeq f x₀ B₀`: the sequence of Broyden iterates `(x_k, B_k)` from `(x₀, B₀)`.

## Main results

* `TauCeti.broydenUpdate_apply_self`: the secant equation `B₊ s = y` for `s ≠ 0`.
* `TauCeti.broydenUpdate_apply_of_inner_eq_zero`: `B₊ x = B x` for `x` orthogonal to `s`.
* `TauCeti.broydenUpdate_eq_comp_add`: `B₊` is `B` composed with the orthogonal projection onto
  `(𝕜 ∙ s)ᗮ`, plus `y s* / ‖s‖²`.
* `TauCeti.norm_broydenUpdate_sub`: `‖B₊ - B‖ = ‖y - B s‖ / ‖s‖`.
* `TauCeti.norm_broydenUpdate_sub_le`: the least-change property, `‖B₊ - B‖ ≤ ‖X - B‖` for every
  `X` with `X s = y`.
* `TauCeti.norm_broydenUpdate_le`: `‖B₊‖ ≤ ‖B‖ + ‖y‖ / ‖s‖`.
* `TauCeti.isInvertible_broydenUpdate_iff`: for invertible `B` and `s ≠ 0`, the update is
  invertible if and only if `⟪s, B⁻¹ y⟫ ≠ 0`.
* `TauCeti.broydenStep_snd_apply_sub`: the secant equation along a step of Broyden's method,
  `B₊ (x₊ - x) = f x₊ - f x`, which holds also when the step is zero.
* `TauCeti.apply_broydenStep_fst_sub`: the quasi-Newton equation `B (x₊ - x) = -f x` for an
  invertible `B`.
* `TauCeti.broydenStep_of_not_isInvertible`: a step from a non-invertible `B` changes nothing.

## References

* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, (11.24),
  (11.27), (11.28) and Lemma 11.4, pp. 279–280.
* C. T. Kelley, *Iterative Methods for Linear and Nonlinear Equations*, Frontiers in Applied
  Mathematics 16, SIAM, 1995, Proposition 7.3.1, p. 124.
-/

public section

noncomputable section

open InnerProductSpace

namespace TauCeti

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Broyden's update `B + (y - B s) s* / ‖s‖²` of a continuous linear map `B` for a step `s` and
a difference `y`, where `s*` is the functional `⟪s, ·⟫`. It is `B` when `s = 0`. -/
def broydenUpdate (B : E →L[𝕜] F) (s : E) (y : F) : E →L[𝕜] F :=
  B + rankOneDivNormSq 𝕜 (y - B s) s

/-- Broyden's update is `B` plus the normalized rank-one operator of `y - B s` and `s`. -/
theorem broydenUpdate_def (B : E →L[𝕜] F) (s : E) (y : F) :
    broydenUpdate B s y = B + rankOneDivNormSq 𝕜 (y - B s) s :=
  (rfl)

/-- Broyden's update in terms of `innerSL` and `smulRight`:
`B₊ = B + (‖s‖²)⁻¹ • ⟪s, ·⟫ (y - B s)`. -/
theorem broydenUpdate_eq_add_smul_smulRight (B : E →L[𝕜] F) (s : E) (y : F) :
    broydenUpdate B s y = B + ((‖s‖ : 𝕜) ^ 2)⁻¹ • (innerSL 𝕜 s).smulRight (y - B s) := by
  rw [broydenUpdate_def, rankOneDivNormSq_def, rankOne_def]

/-- The value of Broyden's update: `B₊ x = B x + (⟪s, x⟫ / ‖s‖²) (y - B s)`. -/
theorem broydenUpdate_apply (B : E →L[𝕜] F) (s : E) (y : F) (x : E) :
    broydenUpdate B s y x = B x + (((‖s‖ : 𝕜) ^ 2)⁻¹ * inner 𝕜 s x) • (y - B s) := by
  rw [broydenUpdate_def, add_apply, rankOneDivNormSq_apply]

/-- For the zero step, Broyden's update is `B`. -/
@[simp]
theorem broydenUpdate_zero (B : E →L[𝕜] F) (y : F) : broydenUpdate B 0 y = B := by
  rw [broydenUpdate_def, rankOneDivNormSq_zero_right, add_zero]

/-- If `B` already satisfies the secant equation, Broyden's update is `B`. -/
@[simp]
theorem broydenUpdate_eq_self (B : E →L[𝕜] F) (s : E) : broydenUpdate B s (B s) = B := by
  rw [broydenUpdate_def, sub_self, rankOneDivNormSq_zero_left, add_zero]

/-- **The secant equation**: `B₊ s = y` for a nonzero step `s`. -/
@[simp]
theorem broydenUpdate_apply_self (B : E →L[𝕜] F) {s : E} (y : F) (hs : s ≠ 0) :
    broydenUpdate B s y s = y := by
  rw [broydenUpdate_def, add_apply, rankOneDivNormSq_apply_self _ hs,
    add_sub_cancel]

/-- Broyden's update agrees with `B` on the vectors orthogonal to the step. -/
theorem broydenUpdate_apply_of_inner_eq_zero (B : E →L[𝕜] F) {s x : E} (y : F)
    (h : inner 𝕜 s x = 0) : broydenUpdate B s y x = B x := by
  rw [broydenUpdate_apply, h, mul_zero, zero_smul, add_zero]

/-- Broyden's update is `B` on the orthogonal complement of the step plus the normalized rank-one
operator of `y` and `s`: `B₊ = B ∘ pr_(sᗮ) + y s* / ‖s‖²`, where `pr_(sᗮ)` is the orthogonal
projection onto `(𝕜 ∙ s)ᗮ`. -/
theorem broydenUpdate_eq_comp_add (B : E →L[𝕜] F) (s : E) (y : F) :
    broydenUpdate B s y = B ∘L (𝕜 ∙ s)ᗮ.starProjection + rankOneDivNormSq 𝕜 y s := by
  ext v
  rw [broydenUpdate_apply, add_apply, ContinuousLinearMap.comp_apply,
    rankOneDivNormSq_apply,
    Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton, map_sub,
    map_smul, div_eq_inv_mul, RCLike.ofReal_pow, smul_sub]
  abel

/-- The change of Broyden's update is the normalized rank-one operator of `y - B s` and `s`. -/
@[simp]
theorem broydenUpdate_sub_self (B : E →L[𝕜] F) (s : E) (y : F) :
    broydenUpdate B s y - B = rankOneDivNormSq 𝕜 (y - B s) s := by
  rw [broydenUpdate_def, add_sub_cancel_left]

/-- The size of the change in Broyden's update: `‖B₊ - B‖ = ‖y - B s‖ / ‖s‖` in the operator
norm; both sides are `0` for `s = 0`. -/
theorem norm_broydenUpdate_sub (B : E →L[𝕜] F) (s : E) (y : F) :
    ‖broydenUpdate B s y - B‖ = ‖y - B s‖ / ‖s‖ := by
  rw [broydenUpdate_sub_self, norm_rankOneDivNormSq]

/-- **Least change.** Among all continuous linear maps `X` with `X s = y`, Broyden's update is
closest to `B` in the operator norm. -/
theorem norm_broydenUpdate_sub_le (B X : E →L[𝕜] F) (s : E) (y : F) (hX : X s = y) :
    ‖broydenUpdate B s y - B‖ ≤ ‖X - B‖ := by
  rw [broydenUpdate_sub_self, ← hX, ← sub_apply]
  exact ContinuousLinearMap.norm_rankOneDivNormSq_map_le (X - B) s

/-- Subtracting a continuous linear map `A` commutes with Broyden's update: `B₊ - A` is the update
of `B - A` for the same step `s` and the difference `y - A s`. -/
theorem broydenUpdate_sub (B A : E →L[𝕜] F) (s : E) (y : F) :
    broydenUpdate B s y - A = broydenUpdate (B - A) s (y - A s) := by
  rw [broydenUpdate_def, broydenUpdate_def, sub_apply, sub_sub_sub_cancel_right,
    add_sub_right_comm]

/-- Composing with a continuous linear map `L` on the left commutes with Broyden's update:
`L ∘ B₊` is the update of `L ∘ B` for the same step `s` and the difference `L y`. -/
theorem comp_broydenUpdate {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] (L : F →L[𝕜] G)
    (B : E →L[𝕜] F) (s : E) (y : F) :
    L ∘L broydenUpdate B s y = broydenUpdate (L ∘L B) s (L y) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, broydenUpdate_apply, map_add, map_smul, map_sub]

/-- The operator norm of Broyden's update is at most `‖B‖ + ‖y‖ / ‖s‖`: the update acts as `B` on
the orthogonal complement of `s` and sends `s` to `y`. For `s = 0` the bound is `‖B‖ ≤ ‖B‖`. -/
theorem norm_broydenUpdate_le (B : E →L[𝕜] F) (s : E) (y : F) :
    ‖broydenUpdate B s y‖ ≤ ‖B‖ + ‖y‖ / ‖s‖ := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  -- With `P` the orthogonal projection onto `𝕜 ∙ s`, `P v = c s` and `B₊ v = B (v - P v) + c y`.
  set c : 𝕜 := ((‖s‖ : 𝕜) ^ 2)⁻¹ * inner 𝕜 s v with hc_def
  have hP : (𝕜 ∙ s).starProjection v = c • s := by
    rw [Submodule.starProjection_singleton, div_eq_inv_mul, RCLike.ofReal_pow]
  have hv : broydenUpdate B s y v = B (((𝕜 ∙ s)ᗮ).starProjection v) + c • y := by
    rw [broydenUpdate_apply, ← hc_def, Submodule.starProjection_orthogonal_val, hP, map_sub,
      map_smul, smul_sub]
    abel
  have hc : ‖c‖ * ‖s‖ ≤ ‖v‖ := by
    rw [← norm_smul, ← hP]
    exact Submodule.norm_starProjection_apply_le _ v
  have hc' : ‖c‖ ≤ ‖v‖ / ‖s‖ := (le_div_iff₀ (norm_pos_iff.2 hs)).2 hc
  rw [hv]
  calc ‖B (((𝕜 ∙ s)ᗮ).starProjection v) + c • y‖ ≤ ‖B‖ * ‖v‖ + ‖v‖ / ‖s‖ * ‖y‖ := by
        refine norm_add_le_of_le ((B.le_opNorm _).trans ?_) ?_
        · gcongr
          exact Submodule.norm_starProjection_apply_le _ v
        · rw [norm_smul]
          gcongr
    _ = (‖B‖ + ‖y‖ / ‖s‖) * ‖v‖ := by ring

/-- **Invertibility of Broyden's update.** For an invertible `B` and a nonzero step `s`, the
update `B₊` is invertible if and only if `⟪s, B⁻¹ y⟫ ≠ 0`. -/
theorem isInvertible_broydenUpdate_iff {B : E →L[𝕜] F} (hB : B.IsInvertible) {s : E} (y : F)
    (hs : s ≠ 0) : (broydenUpdate B s y).IsInvertible ↔ inner 𝕜 s (B.inverse y) ≠ 0 := by
  have hc : ((‖s‖ : 𝕜) ^ 2) ≠ 0 := pow_ne_zero 2 (RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hs))
  have hupd : broydenUpdate B s y =
      B + (innerSL 𝕜 s).smulRight (((‖s‖ : 𝕜) ^ 2)⁻¹ • (y - B s)) := by
    rw [broydenUpdate_eq_add_smul_smulRight, ← (innerSL 𝕜 s).coe_smulRightₗ (T := 𝕜),
      map_smul]
  have hval : 1 + innerSL 𝕜 s (B.inverse (((‖s‖ : 𝕜) ^ 2)⁻¹ • (y - B s))) =
      ((‖s‖ : 𝕜) ^ 2)⁻¹ * inner 𝕜 s (B.inverse y) := by
    simp only [map_smul, map_sub, hB.inverse_apply_self, innerSL_apply_apply,
      inner_self_eq_norm_sq_to_K, smul_eq_mul]
    field_simp [RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs)]
    ring
  rw [hupd, hB.add_smulRight_iff, hval, mul_ne_zero_iff, and_iff_right (inv_ne_zero hc)]

/-- One step of Broyden's method for `f` on a pair `(x, B)`: with `s = -B⁻¹ (f x)`, the new point
is `x + s` and the new map is `broydenUpdate B s (f (x + s) - f x)`. For a map `B` that is not
invertible, `B⁻¹ = 0` and the pair is unchanged. -/
def broydenStep (f : E → F) (p : E × (E →L[𝕜] F)) : E × (E →L[𝕜] F) :=
  (p.1 - p.2.inverse (f p.1),
    broydenUpdate p.2 (-p.2.inverse (f p.1)) (f (p.1 - p.2.inverse (f p.1)) - f p.1))

/-- The formula for one step of Broyden's method. -/
theorem broydenStep_def (f : E → F) (p : E × (E →L[𝕜] F)) :
    broydenStep f p = (p.1 - p.2.inverse (f p.1),
      broydenUpdate p.2 (-p.2.inverse (f p.1)) (f (p.1 - p.2.inverse (f p.1)) - f p.1)) :=
  (rfl)

/-- The new point of a step of Broyden's method is `x - B⁻¹ (f x)`. -/
@[simp]
theorem broydenStep_fst (f : E → F) (p : E × (E →L[𝕜] F)) :
    (broydenStep f p).1 = p.1 - p.2.inverse (f p.1) := by
  rw [broydenStep_def]

/-- The new map of a step of Broyden's method is Broyden's update of `B` for the step
`s = -B⁻¹ (f x)` and the difference `f (x + s) - f x`. -/
@[simp]
theorem broydenStep_snd (f : E → F) (p : E × (E →L[𝕜] F)) :
    (broydenStep f p).2 =
      broydenUpdate p.2 (-p.2.inverse (f p.1)) (f (p.1 - p.2.inverse (f p.1)) - f p.1) := by
  rw [broydenStep_def]

/-- **The secant equation along a step of Broyden's method**: `B₊ (x₊ - x) = f x₊ - f x`. It
holds also when the step is zero, both sides being `0`. -/
theorem broydenStep_snd_apply_sub (f : E → F) (p : E × (E →L[𝕜] F)) :
    (broydenStep f p).2 ((broydenStep f p).1 - p.1) = f (broydenStep f p).1 - f p.1 := by
  rw [broydenStep_snd, broydenStep_fst, sub_sub_cancel_left]
  rcases eq_or_ne (p.2.inverse (f p.1)) 0 with h | h
  · rw [h, neg_zero, map_zero, sub_zero, sub_self]
  · rw [broydenUpdate_apply_self _ _ (neg_ne_zero.2 h)]

/-- The new map of a step of Broyden's method is Broyden's update of `B` for the step
`x₊ - x` and the difference `f x₊ - f x`. -/
theorem broydenStep_snd_eq_broydenUpdate (f : E → F) (p : E × (E →L[𝕜] F)) :
    (broydenStep f p).2 =
      broydenUpdate p.2 ((broydenStep f p).1 - p.1) (f (broydenStep f p).1 - f p.1) := by
  rw [broydenStep_snd, broydenStep_fst, sub_sub_cancel_left]

/-- **The quasi-Newton equation**: for an invertible `B`, the step of Broyden's method from
`(x, B)` solves `B (x₊ - x) = -f x`. -/
theorem apply_broydenStep_fst_sub (f : E → F) {p : E × (E →L[𝕜] F)} (hB : p.2.IsInvertible) :
    p.2 ((broydenStep f p).1 - p.1) = -f p.1 := by
  rw [broydenStep_fst, sub_sub_cancel_left, map_neg, hB.self_apply_inverse]

/-- A step of Broyden's method from a pair `(x, B)` with `B` not invertible leaves the pair
unchanged, since `B⁻¹ = 0`. -/
theorem broydenStep_of_not_isInvertible (f : E → F) {p : E × (E →L[𝕜] F)}
    (hB : ¬p.2.IsInvertible) : broydenStep f p = p := by
  rw [broydenStep_def, ContinuousLinearMap.inverse_of_not_isInvertible hB]
  simp

/-- The Broyden iterates `(x_k, B_k)` of `f` from the pair `(x₀, B₀)`. -/
def broydenSeq (f : E → F) (x₀ : E) (B₀ : E →L[𝕜] F) (k : ℕ) : E × (E →L[𝕜] F) :=
  (broydenStep f)^[k] (x₀, B₀)

/-- The `k`-th Broyden iterate is the `k`-th iterate of `broydenStep f` at `(x₀, B₀)`. -/
theorem broydenSeq_def (f : E → F) (x₀ : E) (B₀ : E →L[𝕜] F) (k : ℕ) :
    broydenSeq f x₀ B₀ k = (broydenStep f)^[k] (x₀, B₀) :=
  (rfl)

/-- The Broyden sequence starts at `(x₀, B₀)`. -/
@[simp]
theorem broydenSeq_zero (f : E → F) (x₀ : E) (B₀ : E →L[𝕜] F) :
    broydenSeq f x₀ B₀ 0 = (x₀, B₀) := by
  rw [broydenSeq_def, Function.iterate_zero_apply]

/-- The next Broyden iterate is one step of Broyden's method from the current one. -/
@[simp]
theorem broydenSeq_succ (f : E → F) (x₀ : E) (B₀ : E →L[𝕜] F) (k : ℕ) :
    broydenSeq f x₀ B₀ (k + 1) = broydenStep f (broydenSeq f x₀ B₀ k) := by
  rw [broydenSeq_def, Function.iterate_succ_apply', ← broydenSeq_def]

/-- The Broyden iterates from `(x₀, B₀)` after `m` steps are the Broyden iterates from the
`m`-th pair `(x_m, B_m)`. -/
theorem broydenSeq_add (f : E → F) (x₀ : E) (B₀ : E →L[𝕜] F) (k m : ℕ) :
    broydenSeq f x₀ B₀ (k + m) =
      broydenSeq f (broydenSeq f x₀ B₀ m).1 (broydenSeq f x₀ B₀ m).2 k := by
  rw [broydenSeq_def, broydenSeq_def, broydenSeq_def, Function.iterate_add_apply]

end TauCeti

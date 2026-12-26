/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The mean value inequality with a power majorant on a convex set

If the derivative of `f` on a convex set `s` is bounded by a power of the distance to a base point
`x₀ ∈ s`, `‖f' x‖ ≤ C ‖x - x₀‖ ^ n`, then the increment of `f` from `x₀` gains one power and the
factor `1 / (n + 1)`: `‖f y - f x₀‖ ≤ C ‖y - x₀‖ ^ (n + 1) / (n + 1)` for every `y ∈ s`
(`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le_mul_pow`, and
`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le_mul_pow` for functions of one variable). For
`n = 0` this is Mathlib's `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`.

Applied repeatedly, starting from `n = 0`, it yields bounds of the form
`C Lⁿ ‖y - x₀‖ ^ n / n!`. These are the estimates behind the convergence and uniqueness of Picard
iterates for differential equations in a complex time variable, whose time domain is a disc rather
than an interval.

The proof restricts `f` to the segment from `x₀` to `y`, as Mathlib does for
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`, and applies the one-variable estimate
`TauCeti.norm_image_sub_le_of_norm_deriv_le_mul_pow_sub_left`.
-/

public section

namespace Convex

/-- **The mean value inequality with a derivative bound growing like a power of the distance to a
base point.** If the derivative of `f` on a convex set `s` satisfies `‖f' x‖ ≤ C ‖x - x₀‖ ^ n` at
every point of `s`, where `x₀ ∈ s`, then `‖f y - f x₀‖ ≤ C ‖y - x₀‖ ^ (n + 1) / (n + 1)` for every
`y ∈ s`. -/
theorem norm_image_sub_le_of_norm_hasFDerivWithin_le_mul_pow
    {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {s : Set E} {f : E → G} {f' : E → E →L[𝕜] G} {x₀ y : E} {C : ℝ} {n : ℕ}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (bound : ∀ x ∈ s, ‖f' x‖ ≤ C * ‖x - x₀‖ ^ n) (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (hy : y ∈ s) :
    ‖f y - f x₀‖ ≤ C * ‖y - x₀‖ ^ (n + 1) / (n + 1) := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ G := .restrictScalars ℝ 𝕜 G
  -- Restrict `f` to the segment `t ↦ x₀ + t • (y - x₀)`, `t ∈ [0, 1]`.
  set g := (AffineMap.lineMap x₀ y : ℝ → E)
  have segm : Set.MapsTo g (Set.Icc 0 1 : Set ℝ) s := hs.mapsTo_lineMap hx₀ hy
  have hD : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ g) (f' (g t) (y - x₀)) (Set.Icc 0 1) t := fun t ht ↦ by
    simpa using ((hf (g t) (segm ht)).restrictScalars ℝ).comp_hasDerivWithinAt _
      AffineMap.hasDerivWithinAt_lineMap segm
  have key := TauCeti.norm_image_sub_le_of_norm_deriv_le_mul_pow_sub_left
    (C := C * ‖y - x₀‖ ^ (n + 1)) (n := n) zero_le_one hD fun t ht ↦ ?_
  · simpa [g] using key
  · have hgt : ‖g t - x₀‖ = t * ‖y - x₀‖ := by
      rw [show g t - x₀ = t • (y - x₀) by simp [g, AffineMap.lineMap_apply_module'], norm_smul,
        Real.norm_of_nonneg ht.1]
    calc ‖f' (g t) (y - x₀)‖ ≤ ‖f' (g t)‖ * ‖y - x₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖g t - x₀‖ ^ n * ‖y - x₀‖ :=
        mul_le_mul_of_nonneg_right (bound _ (segm (Set.Ico_subset_Icc_self ht))) (norm_nonneg _)
      _ = C * ‖y - x₀‖ ^ (n + 1) * (t - 0) ^ n := by
        rw [hgt]
        ring

/-- **The mean value inequality in dimension one with a derivative bound growing like a power of
the distance to a base point.** If the derivative of `f : 𝕜 → G` on a convex set `s` satisfies
`‖f' x‖ ≤ C ‖x - x₀‖ ^ n` at every point of `s`, where `x₀ ∈ s`, then
`‖f y - f x₀‖ ≤ C ‖y - x₀‖ ^ (n + 1) / (n + 1)` for every `y ∈ s`. -/
theorem norm_image_sub_le_of_norm_hasDerivWithin_le_mul_pow
    {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {s : Set 𝕜} {f f' : 𝕜 → G} {x₀ y : 𝕜} {C : ℝ} {n : ℕ}
    (hf : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (bound : ∀ x ∈ s, ‖f' x‖ ≤ C * ‖x - x₀‖ ^ n) (hs : Convex ℝ s) (hx₀ : x₀ ∈ s) (hy : y ∈ s) :
    ‖f y - f x₀‖ ≤ C * ‖y - x₀‖ ^ (n + 1) / (n + 1) :=
  norm_image_sub_le_of_norm_hasFDerivWithin_le_mul_pow (fun x hx ↦ (hf x hx).hasFDerivWithinAt)
    (fun x hx ↦ le_trans (by simp) (bound x hx)) hs hx₀ hy

end Convex

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import TauCeti.Analysis.Calculus.MeanValue

/-!
# The mean value inequality for a mixed second difference

Let `f x y` be a function of two scalar variables with partial derivative `D = ∂ₓ f`, and let
`r = ∂_y D`. If `r` is within `C` of a fixed vector `m` on a product of two convex sets, then the
mixed second difference of `f` over a rectangle with corners in that product is within
`C |b - b₀| |a - a₀|` of `(a - a₀) (b - b₀) m`
(`Convex.norm_sub_sub_sub_sub_smul_le_of_norm_hasDerivWithin_sub_le`). Only the existence of these
two iterated derivatives is assumed, not their continuity or the differentiability of `f` as a
function of two variables. If `f` vanishes for `x = a₀` and for `y = b₀`, the second difference is
`f a b`.
-/

public section

namespace Convex

variable {𝕜 G : Type*} [RCLike 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G] {f D r : 𝕜 → 𝕜 → G}
  {S T : Set 𝕜} {a₀ a b₀ b : 𝕜} {m : G} {C : ℝ}

/-- **Mean value inequality for a mixed second difference.** On a product `S × T` of convex sets let
`D` be the derivative of `f` in the first variable and `r` the derivative of `D` in the second one,
with `‖r x y - m‖ ≤ C`. Then the second difference of `f` over the rectangle with corners
`(a₀, b₀)` and `(a, b)` is `(a - a₀) (b - b₀) m`, up to an error at most `C ‖b - b₀‖ ‖a - a₀‖`. -/
theorem norm_sub_sub_sub_sub_smul_le_of_norm_hasDerivWithin_sub_le (hS : Convex ℝ S)
    (hT : Convex ℝ T) (hf : ∀ x ∈ S, ∀ y ∈ T, HasDerivWithinAt (fun x ↦ f x y) (D x y) S x)
    (hD : ∀ x ∈ S, ∀ y ∈ T, HasDerivWithinAt (D x) (r x y) T y)
    (hr : ∀ x ∈ S, ∀ y ∈ T, ‖r x y - m‖ ≤ C) (ha₀ : a₀ ∈ S) (ha : a ∈ S) (hb₀ : b₀ ∈ T)
    (hb : b ∈ T) :
    ‖f a b - f a b₀ - (f a₀ b - f a₀ b₀) - ((a - a₀) * (b - b₀)) • m‖ ≤
      C * ‖b - b₀‖ * ‖a - a₀‖ := by
  rw [mul_smul]
  exact norm_image_sub_le_of_norm_hasDerivWithin_le' (f := fun x ↦ f x b - f x b₀)
    (f' := fun x ↦ D x b - D x b₀) (fun x hx ↦ (hf x hx b hb).fun_sub (hf x hx b₀ hb₀))
    (fun x hx ↦ norm_image_sub_le_of_norm_hasDerivWithin_le' (hD x hx) (hr x hx) hT hb₀ hb)
    hS ha₀ ha

end Convex

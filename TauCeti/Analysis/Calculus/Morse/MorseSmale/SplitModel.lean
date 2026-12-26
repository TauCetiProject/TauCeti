/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Basic
public import TauCeti.Analysis.Calculus.Morse.SplitModel
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# The split quadratic model is Morse–Smale

On a product `Eₛ × Eᵤ` of real Hilbert spaces, the split quadratic function
`Q(x, y) = (‖x‖² - ‖y‖²) / 2` (`TauCeti.splitQuadratic`) has the origin as its only critical point.
Its negative gradient flow `(x, y) ↦ (e⁻ᵗ x, eᵗ y)` has the first factor `{y = 0}` as stable set
and the second factor `{x = 0}` as unstable set of the origin. Only the pair `p = q = 0` enters
the Morse–Smale condition, and there the two factors are linear subspaces which together span the
whole space, so `Q` is Morse–Smale (`TauCeti.isMorseSmale_splitQuadratic`). This is the local
model of the Morse–Smale condition at a single critical point; on the plane it is the saddle
`(x² - y²) / 2`, whose stable and unstable sets are the two coordinate axes.

## Main results

* `TauCeti.isMorseSmale_splitQuadratic`: the split quadratic function is Morse–Smale.
-/

public section

open Set
open scoped Gradient

namespace TauCeti

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ]
  [InnerProductSpace ℝ Eₛ] [InnerProductSpace ℝ Eᵤ] [CompleteSpace Eₛ] [CompleteSpace Eᵤ]

/-- **The split quadratic model is Morse–Smale.** The function `(‖x‖² - ‖y‖²) / 2` on a product of
real Hilbert spaces satisfies the Morse–Smale condition: its only critical point is the origin, and
there its stable set, the first factor, and its unstable set, the second factor, together span the
whole space. -/
theorem isMorseSmale_splitQuadratic :
    IsMorseSmale (splitQuadratic (Eₛ := Eₛ) (Eᵤ := Eᵤ)) lipschitzWith_gradient_splitQuadratic := by
  refine .of_forall fun p q y hp hq hy ↦ ?_
  -- The only critical point is the origin.
  have hzero : ∀ {z : WithLp 2 (Eₛ × Eᵤ)}, IsNondegenerateCriticalPoint splitQuadratic z →
      z = 0 := fun hz ↦
    (gradient_splitQuadratic_eq_zero_iff _).1 (gradient_eq_zero_iff.2 hz.fderiv_eq_zero)
  obtain rfl := hzero hp
  obtain rfl := hzero hq
  -- Its unstable and stable sets are the kernels of the two projections, closed subspaces equal to
  -- their own tangent cones.
  have hu : Flow.unstableSet (negativeGradientFlow splitQuadratic
      lipschitzWith_gradient_splitQuadratic) (0 : WithLp 2 (Eₛ × Eᵤ)) =
        SetLike.coe (LinearMap.ker (WithLp.fstL 2 ℝ Eₛ Eᵤ).toLinearMap) := by
    ext z
    simp [negativeGradientFlow_splitQuadratic]
  have hs : Flow.stableSet (negativeGradientFlow splitQuadratic
      lipschitzWith_gradient_splitQuadratic) (0 : WithLp 2 (Eₛ × Eᵤ)) =
        SetLike.coe (LinearMap.ker (WithLp.sndL 2 ℝ Eₛ Eᵤ).toLinearMap) := by
    ext z
    simp [negativeGradientFlow_splitQuadratic]
  rw [hu, hs] at hy ⊢
  rw [Submodule.tangentConeAt_eq _ (WithLp.fstL 2 ℝ Eₛ Eᵤ).isClosed_ker hy.1,
    Submodule.tangentConeAt_eq _ (WithLp.sndL 2 ℝ Eₛ Eᵤ).isClosed_ker hy.2, Submodule.span_eq,
    Submodule.span_eq, eq_top_iff]
  -- Every vector is the sum of its two components.
  intro z _
  rw [show z = WithLp.toLp 2 (0, z.snd) + WithLp.toLp 2 (z.fst, 0) by
    apply WithLp.ofLp_injective
    ext <;> simp]
  exact Submodule.add_mem_sup (by simp) (by simp)

end TauCeti

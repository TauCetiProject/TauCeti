/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine
public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Quotient.Prod
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The marked line through two points meets `H × {p} × {q}` with sign `+1`

A line of `ℙⁿ = ℙ 𝕜 (Fin (n + 1) → 𝕜)` with three marked points is given in homogeneous
coordinates by a linear map `A : 𝕜² → 𝕜ⁿ⁺¹`, marked at the images of `0 = [0 : 1]`, `1 = [1 : 1]`
and `∞ = [1 : 0]`, and `A` and its nonzero multiples give the same marked line. Let `H = ℙ(ker φ)`
be a hyperplane and `p = [v]`, `q = [w]` two distinct points off `H`. The marked line
`A₀ = TauCeti.markedLine φ v w`, the line through `p` and `q` marked at its point `h` on `H`, is the
one marked line that the evaluation at the marked points sends to `H × {p} × {q}`
(`TauCeti.existsUnique_markedLine`), and there the evaluation is transverse to `H × {p} × {q}`
(`TauCeti.range_markedPointsMFDeriv_markedLine_sup_eq_top`), the variations sent into its tangent
space being the multiples of `A₀` (`TauCeti.comap_markedPointsMFDeriv_markedLine`).

This file computes the local sign of that intersection at the level of tangent spaces. Variations
of `A₀` modulo the rescalings `𝕜 ∙ A₀` model the tangent space of the space of marked lines at
`[A₀]`, which has dimension `2 n + 1` (`TauCeti.finrank_quotient_span_eq_two_mul_add_one`). The
normal space of `H × {p} × {q}` at the image point is `(T_h ℙⁿ ⧸ T_h H) × T_p ℙⁿ × T_q ℙⁿ`, where
`T_h H` is the image of `ker φ` under the derivative of the projection at the marked point `0`,
as in `TauCeti.Geometry.Manifold.Projectivization.MarkedLine`. By transversality the derivative of
the evaluation induces an isomorphism between the two (`TauCeti.markedLineNormalEquiv`, built from
the general `Submodule.quotientComapEquivOfSupEqTop`).

Over `ℂ` this isomorphism is complex-linear, so it carries the canonical orientation of the
tangent space of marked lines to the canonical orientation of the normal space
(`LinearEquiv.map_complexOrientation`), which is the ordered product of the canonical orientations
of the three factors (`TauCeti.prod_complexOrientation`): the complex orientations of the normal
spaces of `H`, `{p}` and `{q}`. The intersection point therefore counts with sign `+1` for complex
orientations (`TauCeti.map_complexOrientation_markedLineNormalEquiv`). This is the local
contribution to the count of lines through two points meeting a hyperplane, the three-point
invariant `⟨x, xⁿ, xⁿ⟩_L = 1` of the hyperplane class `x` in the class `L` of a line. The smooth
structure on the space of marked lines, the evaluation map on it and the identification of its
orientation with the complex one are not treated here.

## Main definitions

* `TauCeti.markedLineNormalEquiv`: the isomorphism, induced by the derivative of the evaluation,
  from variations of the marked line modulo rescaling onto the normal space of `H × {p} × {q}`.

## Main results

* `TauCeti.finrank_quotient_span_eq_two_mul_add_one`: variations of a nonzero marked line modulo
  rescaling form a space of dimension `2 n + 1`.
* `TauCeti.map_complexOrientation_markedLineNormalEquiv`: over `ℂ`, the isomorphism carries the
  canonical orientation of its source to the product of the complex orientations of the normal
  spaces of `H`, `{p}` and `{q}`, so the intersection has sign `+1`.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  arXiv:alg-geom/9608011, §10, for the count of lines through two points meeting a hyperplane in
  the quantum cohomology of `ℙⁿ`.
-/

public section

namespace TauCeti

open Module Projectivization Submodule
open scoped LinearAlgebra.Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

/-- **The space of marked lines has dimension `2 n + 1`.** Variations of the homogeneous
coordinates `A₀ : 𝕜² → 𝕜ⁿ⁺¹` of a marked line of `ℙⁿ` modulo its rescalings form a space of
dimension `2 (n + 1) - 1 = 2 n + 1`. -/
theorem finrank_quotient_span_eq_two_mul_add_one {A₀ : (Fin 2 → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜}
    (hA₀ : A₀ ≠ 0) :
    finrank 𝕜 (((Fin 2 → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜) ⧸ (𝕜 ∙ A₀)) = 2 * n + 1 := by
  have h := (𝕜 ∙ A₀).finrank_quotient_add_finrank
  rw [finrank_span_singleton hA₀, finrank_linearMap, finrank_fin_fun, finrank_fin_fun] at h
  omega

variable {φ : Dual 𝕜 (Fin (n + 1) → 𝕜)} {v w : Fin (n + 1) → 𝕜}

/-- **The normal derivative of the evaluation of marked lines.** At the line through `[v]` and
`[w]` marked at its point `h = [u]` on `ker φ`, for `v` and `w` linearly independent and off
`ker φ`, the derivative of the evaluation at the marked points induces an isomorphism from the
variations of the marked line modulo its rescalings onto the normal space
`(T_h ℙⁿ ⧸ T_h ℙ(ker φ)) × T_[v] ℙⁿ × T_[w] ℙⁿ` of `ℙ(ker φ) × {[v]} × {[w]}`
(`TauCeti.markedLineNormalEquiv_mk`). Here `T_h ℙ(ker φ)` is taken to be the image of `ker φ`
under the derivative of the projection at `u`. -/
noncomputable def markedLineNormalEquiv (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) :
    (((Fin 2 → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜) ⧸ (𝕜 ∙ markedLine φ v w)) ≃ₗ[𝕜]
      ((Fin n → 𝕜) ⧸
        (LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap) ×
        (Fin n → 𝕜) × (Fin n → 𝕜) :=
  (quotEquivOfEq _ _ (comap_markedPointsMFDeriv_markedLine hvw hv hw).symm).trans <|
    (quotientComapEquivOfSupEqTop _ _
      (range_markedPointsMFDeriv_markedLine_sup_eq_top hvw hv hw)).trans <|
      (quotientProdEquiv _ ⊥).trans <| .prodCongr (.refl 𝕜 _) (quotEquivOfEqBot ⊥ rfl)

/-- The normal derivative of the evaluation sends the class of a variation `A` to the class of
the derivative of the projection at the marked point `0` along `A [0 : 1]`, and to the derivatives
of the projection at the marked points `1` and `∞` along `A [1 : 1]` and `A [1 : 0]`. -/
@[simp]
theorem markedLineNormalEquiv_mk (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) (A : (Fin 2 → 𝕜) →ₗ[𝕜] Fin (n + 1) → 𝕜) :
    markedLineNormalEquiv hvw hv hw (Submodule.Quotient.mk A) =
      (Submodule.Quotient.mk (mfderivMk (markedLine φ v w (Pi.single 1 1)) (A (Pi.single 1 1))),
        mfderivMk (markedLine φ v w 1) (A 1),
        mfderivMk (markedLine φ v w (Pi.single 0 1)) (A (Pi.single 0 1))) := by
  simp [markedLineNormalEquiv]

/-- **The marked line through two points meets `H × {p} × {q}` with sign `+1`.** At the line
through `[v]` and `[w]` marked at its point on the hyperplane `ℙ(ker φ)` of `ℂℙⁿ`, the
isomorphism induced by the derivative of the evaluation, from variations of the marked line modulo
rescaling onto the normal space of `ℙ(ker φ) × {[v]} × {[w]}`, carries the canonical orientation of
its source to the ordered product of the canonical orientations of the three normal factors
`T_h ℙⁿ ⧸ T_h ℙ(ker φ)`, `T_[v] ℙⁿ` and `T_[w] ℙⁿ`, with no sign. -/
theorem map_complexOrientation_markedLineNormalEquiv {φ : Dual ℂ (Fin (n + 1) → ℂ)}
    {v w : Fin (n + 1) → ℂ} (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0) :
    Orientation.map _ ((markedLineNormalEquiv hvw hv hw).restrictScalars ℝ)
        (complexOrientation _) =
      Orientation.reindex ℝ _
        (finCongr (by rw [(markedLineNormalEquiv hvw hv hw).finrank_eq, finrank_prod,
          finrank_prod]; ring))
        ((complexOrientation _).prod
          ((complexOrientation (Fin n → ℂ)).prod (complexOrientation (Fin n → ℂ))
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by rw [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) := by
  rw [(markedLineNormalEquiv hvw hv hw).map_complexOrientation, prod_complexOrientation,
    Orientation.prod_reindex_finCongr_right, prod_complexOrientation,
    ← Orientation.reindex_trans, ← Orientation.reindex_trans]
  exact congrArg (Orientation.reindex ℝ _ · _) (Equiv.ext fun _ ↦ by simp)

end TauCeti

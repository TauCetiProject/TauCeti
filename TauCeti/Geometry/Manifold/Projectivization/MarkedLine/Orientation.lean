/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation
public import TauCeti.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Quotient.Prod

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
`[A₀]`. The normal space of `H × {p} × {q}` at the image point is
`(T_h ℙⁿ ⧸ T_h H) × T_p ℙⁿ × T_q ℙⁿ`, where `T_h H` is the image of `ker φ` under the derivative of
the projection at the marked point `0`, as in
`TauCeti.Geometry.Manifold.Projectivization.MarkedLine`. By transversality the derivative of the
evaluation induces an isomorphism between the two (`TauCeti.markedLineNormalEquiv`, built from
the general `LinearMap.quotientComapEquivOfSupEqTop`).

Over `ℂ` this isomorphism is complex-linear, so it carries the canonical orientation of the
tangent space of marked lines to the canonical orientation of the normal space
(`LinearEquiv.map_complexOrientation`), which is the ordered product of the canonical orientations
of the three factors (`TauCeti.prod_complexOrientation`): the complex orientations of the normal
spaces of `H`, `{p}` and `{q}`. The intersection point therefore counts with sign `+1` for complex
orientations (`TauCeti.map_complexOrientation_markedLineNormalEquiv`). This is the local
contribution to the count of lines through two points meeting a hyperplane, the three-point
invariant `⟨x, xⁿ, xⁿ⟩_L = 1` of the hyperplane class `x` in the class `L` of a line.

The same holds for the evaluation `TauCeti.markedLineEval` as a map of manifolds, defined on the
open subset `TauCeti.markedLineSpace` of `ℙ²ⁿ⁺¹`. By the transversality of
`TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation`, its derivative at `[A₀]`,
followed by the projection onto the normal space of `H × {p} × {q}`, is an isomorphism from the
tangent space of `ℙ²ⁿ⁺¹` at `[A₀]` (`TauCeti.markedLineEvalNormalEquiv`). Along the derivative of
the projection `𝕜²ⁿ⁺² ∖ 0 → ℙ²ⁿ⁺¹` it is the isomorphism of homogeneous coordinates above
(`TauCeti.markedLineEvalNormalEquiv_mfderivMk`). Over `ℂ` it carries the canonical orientation of
the complex manifold `ℂℙ²ⁿ⁺¹` at `[A₀]` to the product of the complex orientations of the normal
factors (`TauCeti.map_orientationAt_complexManifoldOrientation_markedLineEvalNormalEquiv`): for the
complex orientations of the manifolds `ℂℙ²ⁿ⁺¹` and `ℂℙⁿ`, the evaluation meets `H × {p} × {q}` at
`[A₀]` with sign `+1`.

## Main definitions

* `TauCeti.markedLineNormalEquiv`: the isomorphism, induced by the derivative of the evaluation,
  from variations of the marked line modulo rescaling onto the normal space of `H × {p} × {q}`.
* `TauCeti.markedLineEvalNormalEquiv`: the isomorphism, induced by the derivative of the
  evaluation on `ℙ²ⁿ⁺¹`, from the tangent space at the marked line onto the same normal space.

## Main results

* `TauCeti.map_complexOrientation_markedLineNormalEquiv`: over `ℂ`, the isomorphism carries the
  canonical orientation of its source to the product of the complex orientations of the normal
  spaces of `H`, `{p}` and `{q}`, so the intersection has sign `+1`.
* `TauCeti.markedLineEvalNormalEquiv_mfderivMk`: the two isomorphisms agree along the derivative
  of the projection.
* `TauCeti.map_orientationAt_complexManifoldOrientation_markedLineEvalNormalEquiv`: over `ℂ`, the
  normal derivative on `ℂℙ²ⁿ⁺¹` carries its canonical orientation at the marked line to the product
  of the complex orientations of the normal factors.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*,
  arXiv:alg-geom/9608011, §10, for the count of lines through two points meeting a hyperplane in
  the quantum cohomology of `ℙⁿ`.
-/

public section

open scoped Manifold

namespace TauCeti

open Module Projectivization Submodule
open scoped LinearAlgebra.Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}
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
    (LinearMap.quotientComapEquivOfSupEqTop _ _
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
    Orientation.prod_reindex_finCongr_right, prod_complexOrientation]
  simp only [Orientation.reindex_finCongr_reindex_finCongr]

/-! ### The normal derivative of the evaluation on projective space -/

variable {v₀ : Fin (2 * n + 1 + 1) → 𝕜}

/-- **The normal derivative of the evaluation of marked lines on `ℙ²ⁿ⁺¹`.** At the point `[v₀]` of
the space of marked lines whose linear map is the line through `[v]` and `[w]` marked at its point
`h = [u]` on `ℙ(ker φ)`, for `v` and `w` linearly independent and off `ker φ`, the derivative of
the evaluation `TauCeti.markedLineEval` at `[v₀]`, followed by the projection onto the normal
space `(T_h ℙⁿ ⧸ T_h ℙ(ker φ)) × T_[v] ℙⁿ × T_[w] ℙⁿ` of `ℙ(ker φ) × {[v]} × {[w]}`, is an
isomorphism from the tangent space `𝕜²ⁿ⁺¹` of `ℙ²ⁿ⁺¹` at `[v₀]`
(`TauCeti.markedLineEvalNormalEquiv_apply`). Here `T_h ℙ(ker φ)` is the image of `ker φ` under
the derivative of the projection at `u`. -/
noncomputable def markedLineEvalNormalEquiv (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) (hv₀ : v₀ ≠ 0) (h₀ : markedLineCoords 𝕜 n v₀ = markedLine φ v w) :
    (Fin (2 * n + 1) → 𝕜) ≃ₗ[𝕜]
      ((Fin n → 𝕜) ⧸
        (LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap) ×
        (Fin n → 𝕜) × (Fin n → 𝕜) :=
  -- The tangent spaces of `ℙ²ⁿ⁺¹` and of `ℙⁿ × ℙⁿ × ℙⁿ` are their model spaces, so the derivative
  -- of the evaluation is read as a linear map between the model spaces.
  .ofBijective
    ((((LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap).mkQ.prodMap
      LinearMap.id) ∘ₗ ContinuousLinearMap.toLinearMap (R := 𝕜) (S := 𝕜)
        (M := Fin (2 * n + 1) → 𝕜) (M₂ := (Fin n → 𝕜) × (Fin n → 𝕜) × (Fin n → 𝕜))
        (mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
          (𝓘(𝕜, Fin n → 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜))) (markedLineEval 𝕜 n)
          (mk 𝕜 v₀ hv₀))) <| by
    refine ⟨?_, fun ⟨q, y⟩ ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, LinearMap.ker_prodMap, ker_mkQ,
        LinearMap.ker_id]
      exact comap_mfderiv_markedLineEval_eq_bot hvw hv hw hv₀ h₀
    · -- Lift `q` to `a`, and split `(a, y)` into a value of the derivative and a vector of
      -- `T_h ℙ(ker φ) × 0 × 0`, by transversality.
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hT : LinearMap.range (ContinuousLinearMap.toLinearMap (R := 𝕜) (S := 𝕜)
          (M := Fin (2 * n + 1) → 𝕜) (M₂ := (Fin n → 𝕜) × (Fin n → 𝕜) × (Fin n → 𝕜)) _) ⊔ _ = ⊤ :=
        range_mfderiv_markedLineEval_sup_eq_top hvw hv hw hv₀ h₀
      obtain ⟨_, ⟨x, rfl⟩, z, hz, hxz⟩ := mem_sup.1 (hT ▸ mem_top : (a, y) ∈ _)
      rw [mem_prod, mem_bot] at hz
      have h₁ := congrArg Prod.fst hxz
      have h₂ := congrArg Prod.snd hxz
      simp only [Prod.fst_add, Prod.snd_add, hz.2, add_zero] at h₁ h₂
      refine ⟨x, ?_⟩
      rw [LinearMap.comp_apply, LinearMap.prodMap_apply, mkQ_apply, LinearMap.id_apply, h₂,
        ← h₁, Prod.mk.injEq, Submodule.Quotient.eq, sub_add_cancel_left]
      exact ⟨neg_mem hz.1, rfl⟩

/-- The normal derivative of the evaluation sends a tangent vector `X` at `[v₀]` to the class of
the first component of the derivative of the evaluation along `X`, and to its other two
components. -/
@[simp]
theorem markedLineEvalNormalEquiv_apply (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) (hv₀ : v₀ ≠ 0) (h₀ : markedLineCoords 𝕜 n v₀ = markedLine φ v w)
    (X : Fin (2 * n + 1) → 𝕜) :
    markedLineEvalNormalEquiv hvw hv hw hv₀ h₀ X =
      (Submodule.Quotient.mk (mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
        (𝓘(𝕜, Fin n → 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜))) (markedLineEval 𝕜 n)
        (mk 𝕜 v₀ hv₀) X).1,
        (mfderiv 𝓘(𝕜, Fin (2 * n + 1) → 𝕜)
        (𝓘(𝕜, Fin n → 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜))) (markedLineEval 𝕜 n)
        (mk 𝕜 v₀ hv₀) X).2) :=
  (rfl)

/-- **The two normal derivatives agree.** Along the derivative of the projection
`𝕜²ⁿ⁺² ∖ 0 → ℙ²ⁿ⁺¹` at `v₀`, the normal derivative of the evaluation on `ℙ²ⁿ⁺¹` is the normal
derivative `TauCeti.markedLineNormalEquiv` of the evaluation in homogeneous coordinates, applied
to the class of the linear map with the same coordinates. -/
theorem markedLineEvalNormalEquiv_mfderivMk (hvw : LinearIndependent 𝕜 ![v, w]) (hv : φ v ≠ 0)
    (hw : φ w ≠ 0) (hv₀ : v₀ ≠ 0) (h₀ : markedLineCoords 𝕜 n v₀ = markedLine φ v w)
    (u : Fin (2 * n + 1 + 1) → 𝕜) :
    markedLineEvalNormalEquiv hvw hv hw hv₀ h₀ (mfderivMk v₀ u) =
      markedLineNormalEquiv hvw hv hw (Submodule.Quotient.mk (markedLineCoords 𝕜 n u)) := by
  have h := mfderiv_markedLineEval_mfderivMk hv₀
    (mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀) u
  rw [markedPointsMFDeriv_apply, h₀] at h
  rw [markedLineEvalNormalEquiv_apply, markedLineNormalEquiv_mk, h]

/-- **On `ℂℙ²ⁿ⁺¹`, the marked line through two points meets `H × {p} × {q}` with sign `+1`.** At the
line through `[v]` and `[w]` marked at its point on the hyperplane `ℙ(ker φ)` of `ℂℙⁿ`, the normal
derivative of the evaluation on `ℂℙ²ⁿ⁺¹` carries the canonical orientation of the complex manifold
`ℂℙ²ⁿ⁺¹` at that point to the ordered product of the canonical orientations of the three normal
factors `T_h ℂℙⁿ ⧸ T_h ℙ(ker φ)`, `T_[v] ℂℙⁿ` and `T_[w] ℂℙⁿ`, with no sign. The last two are the
canonical orientations of `ℂℙⁿ` at `[v]` and `[w]`
(`TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation`). -/
theorem map_orientationAt_complexManifoldOrientation_markedLineEvalNormalEquiv
    {φ : Dual ℂ (Fin (n + 1) → ℂ)} {v w : Fin (n + 1) → ℂ} {v₀ : Fin (2 * n + 1 + 1) → ℂ}
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0) (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ n v₀ = markedLine φ v w) :
    Orientation.map _ ((markedLineEvalNormalEquiv hvw hv hw hv₀ h₀).restrictScalars ℝ)
        ((complexManifoldOrientation (Fin (2 * n + 1) → ℂ)
          (ℙ ℂ (Fin (2 * n + 1 + 1) → ℂ))).orientationAt (mk ℂ v₀ hv₀)) =
      Orientation.reindex ℝ _
        (finCongr (by rw [(markedLineEvalNormalEquiv hvw hv hw hv₀ h₀).finrank_eq, finrank_prod,
          finrank_prod]; ring))
        ((complexOrientation _).prod
          ((complexOrientation (Fin n → ℂ)).prod (complexOrientation (Fin n → ℂ))
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by rw [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) := by
  rw [orientationAt_complexManifoldOrientation_eq_complexOrientation,
    (markedLineEvalNormalEquiv hvw hv hw hv₀ h₀).map_complexOrientation, prod_complexOrientation,
    Orientation.prod_reindex_finCongr_right, prod_complexOrientation]
  simp only [Orientation.reindex_finCongr_reindex_finCongr]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Submanifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Transverse
public import TauCeti.Geometry.Manifold.Projectivization.MarkedLine.Evaluation
public import TauCeti.LinearAlgebra.Quotient.Prod

/-!
# The evaluation of the pointed line incidence manifold

The pointed line incidence correspondence `TauCeti.ComplexProjectiveSpace.pointedLineIncidence n L`
of `CPⁿ⁺¹` is a compact complex submanifold of `Gr(2, n + 2) × (CPⁿ⁺¹)ᴸ`
(`TauCeti.ComplexProjectiveSpace.isMAnalyticSubmanifold_pointedLineIncidence`), so
`TauCeti.IsMAnalyticSubmanifold.exists_isSmoothEmbedding` gives it a complex manifold structure for
which the inclusion is an analytic embedding. For three labels, this file studies its evaluation
`TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEval` at the point over `H × {p} × {q}`, for a
hyperplane `H = ℙ(ker φ)` and two distinct points `p`, `q` off `H`: the line through `p` and `q`
marked at its point `h` on `H`
(`TauCeti.ComplexProjectiveSpace.existsUnique_mem_pointedLineIncidence`). The evaluation is
transverse to `H × {p} × {q}` there, and the intersection point is isolated
(`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineIncidenceEval_sup_eq_top`,
`TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineIncidenceEval_eq_bot`). This file computes
the sign of that point.

* **The stratum of three-pointed lines is smooth.** The map
  `TauCeti.ComplexProjectiveSpace.markedLinePoint` from the space of three-pointed lines
  `TauCeti.markedLineSpace ℂ (n + 1)`, an open subset of `ℙ²ⁿ⁺³`, to `Gr(2, n + 2) × (CPⁿ⁺¹)³` is
  analytic (`TauCeti.ComplexProjectiveSpace.contMDiffOn_markedLinePoint`, stated for any extension
  of it to `ℙ²ⁿ⁺³`).
* **The sign.** For every complex manifold structure of complex dimension `2 n + 3` whose
  inclusion is a `C^r` embedding, `r ≠ 0`, for instance the fixed atlas of the incidence
  correspondence (`TauCeti.ComplexProjectiveSpace.instChartedSpacePointedLineIncidence`), the
  derivative of the evaluation at the marked line followed by the projection onto the normal space
  `(T_h ℙⁿ⁺¹ ⧸ T_h H) × T_p ℙⁿ⁺¹ × T_q ℙⁿ⁺¹` of `H × {p} × {q}` is an isomorphism
  (`TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEvalNormalEquiv`). It is complex-linear, so
  it carries the complex orientation of the manifold at the marked line to the product of the
  complex orientations of the three normal factors
  (`LinearEquiv.map_complexOrientation_eq_prod_prod`): the intersection point counts with sign
  `+1`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEvalNormalEquiv`: the derivative of the
  evaluation at the marked line, followed by the projection onto the normal space of
  `H × {p} × {q}`.

## Main results

* `TauCeti.ComplexProjectiveSpace.contMDiffOn_markedLinePoint`: the point of a three-pointed line
  in `Gr(2, n + 2) × (CPⁿ⁺¹)³` depends analytically on the line.
* `map_orientationAt_complexManifoldOrientation_pointedLineIncidenceEvalNormalEquiv`, in the
  namespace `TauCeti.ComplexProjectiveSpace`: for every embedded complex structure of complex
  dimension `2 n + 3` on the incidence correspondence, such as its fixed atlas, the line through
  `p` and `q` meets `H × {p} × {q}` with sign `+1`.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, in *Algebraic
  geometry, Santa Cruz 1995*, Proc. Sympos. Pure Math. 62, Part 2 (1997), 45–96, §10 (the count of
  lines through two points meeting a hyperplane).
-/

public section

noncomputable section

open Function Module Set Topology Projectivization Manifold
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

/-! ### The stratum of three-pointed lines is smooth -/

/-- **The point of a three-pointed line depends analytically on the line.** Any map `g` from
`ℙ²ⁿ⁺³` to `Gr(2, n + 2) × (CPⁿ⁺¹)³` which agrees with
`TauCeti.ComplexProjectiveSpace.markedLinePoint` on the space of three-pointed lines is `C^r` there,
for every `r`, including the analytic order `ω`. -/
theorem contMDiffOn_markedLinePoint
    {g : ℙ ℂ (Fin (2 * (n + 1) + 1 + 1) → ℂ) →
      finiteGrassmannian ℂ 2 (n + 2) × (Fin 3 → ComplexProjectiveSpace (n + 1))}
    (hg : ∀ y (hy : y ∈ markedLineSpace ℂ (n + 1)), g y = markedLinePoint ⟨y, hy⟩) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℂ, Fin (2 * (n + 1) + 1) → ℂ)
      ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
        (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r g
      (markedLineSpace ℂ (n + 1)) := fun x hx ↦
  (contMDiffAt_of_eventually_eq_markedLinePoint (x₀ := ⟨x, hx⟩) (by
    filter_upwards [isOpen_markedLineSpace.mem_nhds hx] with y hy using ⟨hy, hg y hy⟩)
      r).contMDiffWithinAt

/-! ### The sign of the intersection point -/

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace H]
  {I : ModelWithCorners ℂ E H} [ChartedSpace H (pointedLineIncidence n (Fin 3))] {r : ℕ∞ω}
  {φ : Dual ℂ (Fin (n + 1 + 1) → ℂ)} {v w : Fin (n + 1 + 1) → ℂ}

/-- **The normal derivative of the evaluation of the incidence manifold.** In the setting of
`TauCeti.ComplexProjectiveSpace.comap_mfderiv_pointedLineIncidenceEval_eq_bot`, for a manifold
structure of complex dimension `2 n + 3` whose inclusion is a `C^r` embedding, `r ≠ 0`, at the point
of the line through `[v]` and `[w]` marked at its point `h` on `H = ℙ(ker φ)`, the derivative of the
evaluation followed by the projection onto the normal space
`(T_h ℙⁿ⁺¹ ⧸ T_h H) × T_p ℙⁿ⁺¹ × T_q ℙⁿ⁺¹` of `H × {[v]} × {[w]}` is an isomorphism from the
tangent space
(`TauCeti.ComplexProjectiveSpace.pointedLineIncidenceEvalNormalEquiv_apply`). Here `T_h H` is the
image of `ker φ` under the derivative of the projection at a representative of `h`, as in
`TauCeti.ComplexProjectiveSpace.range_mfderiv_pointedLineIncidenceEval_sup_eq_top`. The fixed atlas
`TauCeti.ComplexProjectiveSpace.instChartedSpacePointedLineIncidence` is one such structure, by
`TauCeti.ComplexProjectiveSpace.isSmoothEmbedding_subtypeVal_pointedLineIncidence`. -/
def pointedLineIncidenceEvalNormalEquiv (hE : finrank ℂ E = 2 * n + 3)
    (hs : IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hr : r ≠ 0)
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) :
    E ≃ₗ[ℂ]
      ((Fin (n + 1) → ℂ) ⧸
        (LinearMap.ker φ).map (mfderivMk (markedLine φ v w (Pi.single 1 1))).toLinearMap) ×
        (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) :=
  -- The tangent spaces are their model spaces, so the derivative of the evaluation is read as a
  -- linear map between the model spaces. The kernel is elaborated last (`by exact`), so that it is
  -- stated on the model spaces too.
  LinearMap.prodQuotientEquivOfSupEqTopOfComapEqBot
    (ContinuousLinearMap.toLinearMap (R := ℂ) (S := ℂ) (M := E)
      (M₂ := (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ))
      (mfderiv I ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ))) (pointedLineIncidenceEval n)
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩)) _
    (range_mfderiv_pointedLineIncidenceEval_sup_eq_top hs hr hvw hv hw hv₀ h₀)
    (by exact comap_mfderiv_pointedLineIncidenceEval_eq_bot hE hs hr hvw hv hw hv₀ h₀)

/-- The normal derivative of the evaluation sends a tangent vector `X` at the marked line to the
class of the first component of the derivative of the evaluation along `X`, and to its other two
components. -/
@[simp]
theorem pointedLineIncidenceEvalNormalEquiv_apply (hE : finrank ℂ E = 2 * n + 3)
    (hs : IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hr : r ≠ 0)
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) (X : E) :
    pointedLineIncidenceEvalNormalEquiv hE hs hr hvw hv hw hv₀ h₀ X =
      (Submodule.Quotient.mk (mfderiv I
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineIncidenceEval n)
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩ X).1,
        (mfderiv I
        ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod ((𝓘(ℂ, Fin (n + 1) → ℂ)).prod 𝓘(ℂ, Fin (n + 1) → ℂ)))
        (pointedLineIncidenceEval n)
        ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
          markedLinePoint_mem_pointedLineIncidence _⟩ X).2) := by
  -- The tangent spaces of the derivative are its model spaces only up to unfolding, so the
  -- computation rule is applied up to definitional unfolding.
  exact LinearMap.prodQuotientEquivOfSupEqTopOfComapEqBot_apply _ _ _ _ X

-- The tangent orientations are those of the underlying real manifold.
open scoped TauCeti.ComplexManifold in
/-- **In the incidence manifold, the line through two points meets `H × {p} × {q}` with sign
`+1`.** For a complex manifold structure on the pointed line incidence correspondence, modelled on
a boundaryless complex model `I` on `E` of complex dimension `2 n + 3`, whose inclusion is a `C^r`
embedding, `r ≠ 0` (for instance the fixed atlas
`TauCeti.ComplexProjectiveSpace.instChartedSpacePointedLineIncidence`, by
`TauCeti.ComplexProjectiveSpace.isSmoothEmbedding_subtypeVal_pointedLineIncidence`), at the point
of the line through `[v]` and `[w]` marked at its point on `H = ℙ(ker φ)`, the normal derivative of
the evaluation carries the canonical orientation of the complex manifold to the ordered product of
the canonical orientations of the three normal factors `T_h ℙⁿ⁺¹ ⧸ T_h H`, `T_p ℙⁿ⁺¹` and
`T_q ℙⁿ⁺¹`, with no sign. -/
theorem map_orientationAt_complexManifoldOrientation_pointedLineIncidenceEvalNormalEquiv
    [FiniteDimensional ℂ E] [I.Boundaryless] [IsManifold I 1 (pointedLineIncidence n (Fin 3))]
    (hE : finrank ℂ E = 2 * n + 3)
    (hs : IsSmoothEmbedding I ((𝓘(ℂ, Fin 2 → Fin (n + 2 - 2) → ℂ)).prod
      (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℂ, Fin (n + 1) → ℂ))) r
      (Subtype.val : pointedLineIncidence n (Fin 3) → _)) (hr : r ≠ 0)
    (hvw : LinearIndependent ℂ ![v, w]) (hv : φ v ≠ 0) (hw : φ w ≠ 0)
    {v₀ : Fin (2 * (n + 1) + 1 + 1) → ℂ} (hv₀ : v₀ ≠ 0)
    (h₀ : markedLineCoords ℂ (n + 1) v₀ = markedLine φ v w) :
    Orientation.map _
        ((pointedLineIncidenceEvalNormalEquiv hE hs hr hvw hv hw hv₀ h₀).restrictScalars ℝ)
        ((I.complexManifoldOrientation (pointedLineIncidence n (Fin 3))).orientationAt
          ⟨markedLinePoint ⟨_, mk_mem_markedLineSpace_of_eq_markedLine hvw hv hw hv₀ h₀⟩,
            markedLinePoint_mem_pointedLineIncidence _⟩) =
      Orientation.reindex ℝ _
        (finCongr (by
          rw [(pointedLineIncidenceEvalNormalEquiv hE hs hr hvw hv hw hv₀ h₀).finrank_eq,
            finrank_prod, finrank_prod]
          ring))
        ((complexOrientation _).prod
          ((complexOrientation (Fin (n + 1) → ℂ)).prod (complexOrientation (Fin (n + 1) → ℂ))
            finrank_real_eq_two_mul_finrank_complex finrank_real_eq_two_mul_finrank_complex)
          finrank_real_eq_two_mul_finrank_complex
          (by rw [finrank_prod, finrank_real_eq_two_mul_finrank_complex])) := by
  rw [I.orientationAt_complexManifoldOrientation_eq_complexOrientation]
  exact (pointedLineIncidenceEvalNormalEquiv hE hs hr hvw hv hw hv₀
    h₀).map_complexOrientation_eq_prod_prod

end TauCeti.ComplexProjectiveSpace

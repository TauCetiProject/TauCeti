/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.Determinant
public import TauCeti.Geometry.Lie.MaurerCartan.Circle

/-!
# The Maurer–Cartan form of `Spinᶜ(n)` along the central circle

For a smooth map `w : M → U(1)`, the pullback of the left Maurer–Cartan form of `Spinᶜ(n)` along
`y ↦ [1, w y]` is the logarithmic derivative `w⁻¹ dw = i λ_w` carried into the central direction:

`θ (d[1, w] (v)) = ζ_(λ_w (v))`

(`CliffordAlgebra.spinCGroup.leftMaurerCartanForm_apply_mfderiv_ofCircle`), where
`λ_w = ContMDiffMap.circleLogDeriv w` and `ζ_t` is the central lift
(`CliffordAlgebra.spinCGroup.realCentralLift`), the derivative at `0` of `t ↦ [1, exp (t i)]`.
It follows from the naturality of left-invariant forms under the smooth homomorphism
`z ↦ [1, z]` (`TauCeti.mpullback_leftInvariantSmoothForm`) and from the Maurer–Cartan form of the
circle (`ContMDiffMap.leftMaurerCartanForm_apply_mfderiv_circle`). This is the Maurer–Cartan term
of the action of circle-valued gauge transformations on `Spinᶜ` connection forms.

## Main results

* `CliffordAlgebra.spinCGroup.leftMaurerCartanForm_apply_mfderiv_ofCircle`:
  `θ (d[1, w] (v)) = ζ_(λ_w (v))`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §4 (the canonical one-form of a Lie group).
-/

public section

noncomputable section

open CliffordAlgebra Manifold TauCeti TauCeti.CliffordAlgebra
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace CliffordAlgebra.spinCGroup

variable (n : ℕ) (hQ : realCliffordForm n 0 ≠ 0)
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 2 M]

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)

/-- **The Maurer–Cartan form along the central circle.** For a smooth map `w : M → U(1)`, the left
Maurer–Cartan form of `Spinᶜ(n)` on the velocity of `y ↦ [1, w y]` is the central lift
`ζ_(λ_w (v))` of the real logarithmic derivative of `w`, where `w⁻¹ dw = i λ_w`. -/
theorem leftMaurerCartanForm_apply_mfderiv_ofCircle (w : C^∞⟮IM, M; 𝓡 1, Circle⟯) (y : M)
    (v : TangentSpace IM y) :
    (leftMaurerCartanForm IC (spinCGroup (realCliffordForm n 0) hQ)).val (ofCircle _ hQ (w y))
        ![mfderiv IM IC (fun y ↦ ofCircle _ hQ (w y)) y v] =
      realCentralLift n hQ (w.circleLogDeriv.val y ![v]) := by
  let φ : ContMDiffMonoidMorphism (𝓡 1) IC ∞ Circle (spinCGroup (realCliffordForm n 0) hQ) :=
    ⟨ofCircle _ hQ, contMDiff_realOfCircle n hQ⟩
  have hof : MDifferentiable (𝓡 1) IC (ofCircle (realCliffordForm n 0) hQ) :=
    (contMDiff_realOfCircle n hQ).mdifferentiable (by simp)
  have hw : MDifferentiableAt IM (𝓡 1) w y := (w.contMDiff y).mdifferentiableAt (by simp)
  -- `θ (d[1, ·] ξ) = d[1, ·]_1 (θ ξ)`: the naturality of left-invariant forms under `[1, ·]`.
  have h : (leftMaurerCartanForm IC (spinCGroup (realCliffordForm n 0) hQ)).val
      (ofCircle _ hQ (w y)) ![mfderiv (𝓡 1) IC (ofCircle _ hQ) (w y) (mfderiv IM (𝓡 1) w y v)] =
      φ.groupLieAlgebraMap (𝓡 1) IC
        ((leftMaurerCartanForm (𝓡 1) Circle).val (w y) ![mfderiv IM (𝓡 1) w y v]) := by
    have := DFunLike.congr_fun (congrFun (congrArg Subtype.val (mpullback_leftInvariantSmoothForm φ
      (ContinuousAlternatingMap.ofSubsingleton ℝ
        (GroupLieAlgebra IC (spinCGroup (realCliffordForm n 0) hQ))
        (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)) (0 : Fin 1)
        (ContinuousLinearMap.id ℝ (realSpinLieModel n × EuclideanSpace ℝ (Fin 1)))))) (w y))
      ![mfderiv IM (𝓡 1) w y v]
    rw [SmoothForm.mpullback_apply, leftInvariantSmoothForm_val, leftInvariantForm_apply,
      leftInvariantSmoothForm_val, leftInvariantForm_apply] at this
    rw [leftMaurerCartanForm_apply, leftMaurerCartanForm_apply]
    exact this
  -- `θ (dw v) = d(exp)_0 (λ_w v)` on the circle.
  rw [w.leftMaurerCartanForm_apply_mfderiv_circle y v] at h
  exact (congrArg (fun ξ ↦ (leftMaurerCartanForm IC (spinCGroup (realCliffordForm n 0) hQ)).val
    (ofCircle _ hQ (w y)) ![ξ]) (mfderiv_comp_apply y (hof _) hw v)).trans
    (h.trans ((MonoidHom.groupLieAlgebraMap_apply _ _ _).trans (realCentralLift_apply n hQ _).symm))

end CliffordAlgebra.spinCGroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# The covariant derivative read in the chart at the base point

On a manifold modelled on a complete normed space, a vector field `Y` has a coordinate
representative `Yₓ = mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm Y (range I)` in the extended
chart at any point `x`, and this is the representative with which Mathlib defines the Lie bracket
`mlieBracket I X Y x`. Differentiating `Yₓ` within `range I` at the chart image of `x`, separately
at each base point `x`, defines a covariant derivative `chartCovariantDerivative` on the tangent
bundle: additivity and the Leibniz rule only involve the base point, and there the representative
of `f • Y` is `(f ∘ (extChartAt I x).symm) • Yₓ`.

This derivative is in general not continuous in the base point, since the chart changes with it,
but it is torsion free, `∇_X Y - ∇_Y X = [X, Y]`, because both sides are computed from the same
chart representatives (`isTorsionFree_chartCovariantDerivative`). Adding a symmetric
endomorphism-valued one-form keeps it torsion free (`CovariantDerivative.isTorsionFree_addOneForm`),
so on a Banach manifold, where the finite-dimensional tensoriality criterion is not available, it
is the reference connection from which connections with prescribed Christoffel maps in the chart at
each point are built, such as the Levi-Civita connection of a strong nondegenerate metric.

No finite dimensionality is assumed, and the model may have boundary or corners: all derivatives
are taken within `range I`, as in `mlieBracketWithin`.

## Main definitions and results

* `TauCeti.Manifold.chartCovariantDerivative`: the derivative of the chart representative of a
  vector field in the chart at the base point.
* `TauCeti.Manifold.chartCovariantDerivative_apply`: its defining formula.
* `TauCeti.Manifold.mpullbackWithin_extChartAt_symm_apply_self`: at the chart image of the base
  point, the chart representative of a vector field is its value.
* `TauCeti.Manifold.isTorsionFree_chartCovariantDerivative`: the derivative is torsion free.
-/

public section

open Bundle Set VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- At the chart image of the base point, the representative of a vector field in the extended
chart at that point is the value of the field. -/
theorem mpullbackWithin_extChartAt_symm_apply_self [IsManifold I 1 M]
    (Y : Π x : M, TangentSpace I x) (x : M) :
    mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm Y (range I) (extChartAt I x x) = Y x := by
  rw [mpullbackWithin_apply, extChartAt_to_inv]
  exact mfderivWithin_extChartAt_symm_inverse_apply (Y x)

variable [CompleteSpace E] [IsManifold I 2 M]

/-- A vector field differentiable at `x` has a chart representative differentiable within
`range I` at the chart image of `x`. -/
theorem differentiableWithinAt_mpullbackWithin_extChartAt_symm
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    DifferentiableWithinAt 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm Y (range I))
      (range I) (extChartAt I x x) := by
  simpa only [preimage_univ, univ_inter] using
    (mdifferentiableWithinAt_univ.2 hY).differentiableWithinAt_mpullbackWithin_vectorField

variable (I M) in
/-- **The covariant derivative in the chart at the base point.** At each point `x`, `∇Y x` is the
derivative within `range I`, at the chart image of `x`, of the representative of `Y` in the
extended chart at `x`. It is a covariant derivative on the tangent bundle of any manifold modelled
on a complete normed space, and it is torsion free; it need not depend continuously on the base
point. -/
def chartCovariantDerivative : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) where
  toFun Y x := (fderivWithin 𝕜
    (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm Y (range I) : E → E)
    (range I) (extChartAt I x x) : E →L[𝕜] E)
  isCovariantDerivativeOnUniv := {
    add := by
      intro σ σ' x hσ hσ' _
      rw [mpullbackWithin_add]
      exact fderivWithin_add (I.uniqueDiffWithinAt_image)
        (differentiableWithinAt_mpullbackWithin_extChartAt_symm hσ)
        (differentiableWithinAt_mpullbackWithin_extChartAt_symm hσ')
    leibniz := by
      intro σ f x hσ hf _
      have hc : DifferentiableWithinAt 𝕜 (f ∘ (extChartAt I x).symm) (range I)
          (extChartAt I x x) := by
        simpa [writtenInExtChartAt, extChartAt_model_space_eq_id] using
          hf.differentiableWithinAt_writtenInExtChartAt
      have hV := differentiableWithinAt_mpullbackWithin_extChartAt_symm hσ
      have hfun : (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (f • σ) (range I) : E → E) =
          fun z ↦ f ((extChartAt I x).symm z) •
            (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm σ (range I) z : E) :=
        funext fun z ↦ mpullbackWithin_smul_apply
      rw [hfun]
      refine ((hc.hasFDerivWithinAt.smul hV.hasFDerivWithinAt).fderivWithin
        I.uniqueDiffWithinAt_image).trans ?_
      simp only [Function.comp_apply, extChartAt_to_inv, mpullbackWithin_extChartAt_symm_apply_self]
      congr 2
      ext v
      simp only [mvfderiv, hf.mfderiv]
      rfl }

/-- The covariant derivative in the chart at the base point differentiates the chart
representative of the field. -/
theorem chartCovariantDerivative_apply (Y : Π x : M, TangentSpace I x) (x : M) :
    chartCovariantDerivative I M Y x =
      (fderivWithin 𝕜 (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm Y (range I) : E → E)
        (range I) (extChartAt I x x) : E →L[𝕜] E) :=
  (rfl)

/-- **The covariant derivative in the chart at the base point is torsion free**: both
`∇_X Y - ∇_Y X` and the Lie bracket `[X, Y]` at `x` are computed from the representatives of `X`
and `Y` in the chart at `x`. -/
theorem isTorsionFree_chartCovariantDerivative :
    (chartCovariantDerivative I M).IsTorsionFree := by
  refine (CovariantDerivative.isTorsionFree_iff _).2 fun {X Y x} _ _ ↦ ?_
  rw [← mlieBracketWithin_univ, mlieBracketWithin_apply, preimage_univ, univ_inter]
  refine ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).inverse_apply_eq.2 ?_).symm
  rw [mfderiv_extChartAt_self]
  simp only [lieBracketWithin, chartCovariantDerivative_apply,
    mpullbackWithin_extChartAt_symm_apply_self]
  rfl

end TauCeti.Manifold

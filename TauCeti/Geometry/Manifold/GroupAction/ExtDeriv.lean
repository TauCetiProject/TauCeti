/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.DifferentialForm.VectorField

/-!
# The exterior derivative of a one-form on fundamental vector fields

Let a Lie group `G` act smoothly on the left on a manifold `M`, with fundamental vector fields
`ξ ↦ ξ_M`. If a one-form `α` on `M` pairs every fundamental vector field with a constant, so that
`α(ξ_M) = a(ξ)` for a linear functional `a` on the Lie algebra `𝔤`, then on two fundamental
vector fields its exterior derivative is

`dα(ξ_M, η_M) = a ⁅ξ, η⁆`

(`TauCeti.mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField`). Indeed, in the
invariant formula `dα(X, Y) = X(α Y) - Y(α X) - α [X, Y]` the first two terms differentiate
constants, and `[ξ_M, η_M] = -⁅ξ, η⁆_M` for a left action
(`TauCeti.mlieBracket_fundamentalVectorField`).

No invariance of `α` is assumed. When `α` is moreover invariant under all of `G`, its exterior
derivative vanishes on every fundamental vector field
(`TauCeti.mextDerivₗ_apply_fundamentalVectorField_eq_zero`), so `a` then vanishes on brackets.
When `α` is only invariant under a subgroup, as for the pairing `⟨c, A⟩` of a value `c ∈ 𝔤*` with a
connection form `A`, invariant under the coadjoint stabilizer of `c`, the identity computes `dα`
along the orbits: with `a = -c` it is minus the Kirillov–Kostant–Souriau form `c ⁅ξ, η⁆`.

## Main results

* `TauCeti.mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField`:
  `dα(ξ_M, η_M) = a ⁅ξ, η⁆` when `α(ζ_M) = a(ζ)` for every `ζ`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Proposition 14.29 (the invariant formula for the exterior
  derivative of a one-form) and Theorem 20.18 (brackets of fundamental vector fields).
-/

public section

open Manifold VectorField
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

/-- **The exterior derivative of a one-form on two fundamental vector fields.** If a one-form `α`
pairs every fundamental vector field with a constant, `α(ζ_M) = a(ζ)` for a linear functional `a`
on the Lie algebra, then `dα(ξ_M, η_M) = a ⁅ξ, η⁆` at every point. -/
theorem mextDerivₗ_apply_fundamentalVectorField_fundamentalVectorField {α : SmoothForm I' M ℝ 1}
    {a : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hα : ∀ x ζ, α.val x ![fundamentalVectorField I' ζ x] = a ζ) (ξ η : GroupLieAlgebra I G)
    (x : M) :
    (mextDerivₗ I' 1 α).val x ![fundamentalVectorField I' ξ x, fundamentalVectorField I' η x] =
      a ⁅ξ, η⁆ := by
  have : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : ContMDiffSMul I I' (minSmoothness ℝ 2) G M := ContMDiffSMul.of_le (m := ∞) (by simp)
  have hX (ζ : GroupLieAlgebra I G) : MDifferentiableAt I' I'.tangent
      (fun y ↦ (⟨y, fundamentalVectorField I' ζ y⟩ : TangentBundle I' M)) x :=
    ((contMDiff_fundamentalVectorField (m := 1) (n := ∞) (by simp) ζ).mdifferentiable
      one_ne_zero) x
  -- In the invariant formula both derivative terms differentiate constants.
  have hconst (ζ : GroupLieAlgebra I G) :
      (fun y ↦ α.val y ![fundamentalVectorField I' ζ y]) = fun _ ↦ a ζ :=
    funext fun y ↦ hα y ζ
  rw [mextDerivₗ_apply, SmoothForm.mextDeriv_apply_one (hX ξ) (hX η), hconst, hconst,
    mvfderiv_const, mvfderiv_const, mlieBracket_fundamentalVectorField,
    ← fundamentalVectorField_neg, hα, map_neg]
  simp

end TauCeti

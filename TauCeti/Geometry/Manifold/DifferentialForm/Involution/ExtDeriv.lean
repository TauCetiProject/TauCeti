/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Involution
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# The exterior derivative of the invariant and anti-invariant parts

For a self-map `τ` of a `C²` manifold, the averaging operators
`φ ↦ (φ + τ⁎φ) / 2` (`TauCeti.invariantPart`) and `φ ↦ (φ - τ⁎φ) / 2`
(`TauCeti.antiInvariantPart`) commute with the exterior derivative on `C¹` forms with values in
a normed space, as soon as `τ` is `C²`:

`d (invariantPart τ φ) = invariantPart τ (dφ)`,
`d (antiInvariantPart τ φ) = antiInvariantPart τ (dφ)`.

This follows from the linearity of `d` on differentiable forms and its naturality
`d (τ⁎φ) = τ⁎(dφ)` (`TauCeti.mpullback_mextDeriv_at`). Involutivity of `τ` is not needed. When
`τ` is a differentiable involution, so that the two operators are the projectors onto the forms
fixed and negated by `τ⁎`, this says that `d` preserves both eigenspaces of `τ⁎`. For the deck
involution of the orientation double cover, it splits the complex of smooth forms on the cover
into the subcomplexes of deck-invariant and deck-anti-invariant forms, the decomposition used to
compare the de Rham cohomology of a manifold with that of its orientation cover.

The statements are pointwise, with hypotheses at the point `x` and at its image `τ x` only, and
global, for a `C²` map `τ` and a `C¹` form `φ`.

## Main results

* `TauCeti.mextDeriv_invariantPart_at`, `TauCeti.mextDeriv_antiInvariantPart_at`: the pointwise
  commutation at a point `x`.
* `TauCeti.mextDeriv_invariantPart`, `TauCeti.mextDeriv_antiInvariantPart`: the global commutation
  for a `C²` self-map and a `C¹` form.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012, the proof of
  Theorem 17.34 (top cohomology of a nonorientable manifold through its orientation covering).
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Chapter I, Section 7.
-/

public section

noncomputable section

open Bundle
open scoped Manifold

namespace TauCeti

variable {E H X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 2 X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {τ : X → X} {φ : RoughForm I X F k} {x : X}

/-- **The exterior derivative commutes with the invariant part at a point.** Let `τ` be a `C²`
self-map at `x`, and let `φ` be a form differentiable at `x` and `C¹` at `τ x`. Then
`d (invariantPart τ φ) = invariantPart τ (dφ)` at `x`. No involutivity of `τ` is needed. -/
theorem mextDeriv_invariantPart_at (hτ : ContMDiffAt I I 2 τ x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x)
    (hφτ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) (τ x)) :
    mextDeriv (invariantPart τ φ) x = invariantPart τ (mextDeriv φ) x := by
  have hpull := (hφτ.mpullback_form hτ (by norm_num)).mdifferentiableAt one_ne_zero
  rw [invariantPart_def, invariantPart_def, mextDeriv_smul, Pi.smul_apply, Pi.smul_apply,
    mextDeriv_add (φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ)
      ((mpullback I I τ φ).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hpull),
    Pi.add_apply, mpullback_mextDeriv_at hτ hφτ]

/-- **The exterior derivative commutes with the anti-invariant part at a point.** Let `τ` be a
`C²` self-map at `x`, and let `φ` be a form differentiable at `x` and `C¹` at `τ x`. Then
`d (antiInvariantPart τ φ) = antiInvariantPart τ (dφ)` at `x`. No involutivity of `τ` is
needed. -/
theorem mextDeriv_antiInvariantPart_at (hτ : ContMDiffAt I I 2 τ x)
    (hφ : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F))
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) x)
    (hφτ : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (φ y)) (τ x)) :
    mextDeriv (antiInvariantPart τ φ) x = antiInvariantPart τ (mextDeriv φ) x := by
  have hpull := (hφτ.mpullback_form hτ (by norm_num)).mdifferentiableAt one_ne_zero
  rw [antiInvariantPart_def, antiInvariantPart_def, mextDeriv_smul, Pi.smul_apply, Pi.smul_apply,
    ← mextDerivWithin_univ,
    mextDerivWithin_sub (uniqueMDiffWithinAt_univ I)
      (by simpa using φ.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hφ)
      (by simpa using
        (mpullback I I τ φ).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt hpull),
    mextDerivWithin_univ, mextDerivWithin_univ, Pi.sub_apply, mpullback_mextDeriv_at hτ hφτ]

/-- **The exterior derivative commutes with the invariant part.** For a `C²` self-map `τ` and a
`C¹` form `φ`, `d (invariantPart τ φ) = invariantPart τ (dφ)`. No involutivity of `τ` is
needed. -/
theorem mextDeriv_invariantPart (hτ : ContMDiff I I 2 τ) (hφ : IsSmoothForm I 1 φ) :
    mextDeriv (invariantPart τ φ) = invariantPart τ (mextDeriv φ) :=
  funext fun _ ↦ mextDeriv_invariantPart_at hτ.contMDiffAt
    (hφ.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero) hφ.contMDiff.contMDiffAt

/-- **The exterior derivative commutes with the anti-invariant part.** For a `C²` self-map `τ`
and a `C¹` form `φ`, `d (antiInvariantPart τ φ) = antiInvariantPart τ (dφ)`. No involutivity of
`τ` is needed. -/
theorem mextDeriv_antiInvariantPart (hτ : ContMDiff I I 2 τ) (hφ : IsSmoothForm I 1 φ) :
    mextDeriv (antiInvariantPart τ φ) = antiInvariantPart τ (mextDeriv φ) :=
  funext fun _ ↦ mextDeriv_antiInvariantPart_at hτ.contMDiffAt
    (hφ.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero) hφ.contMDiff.contMDiffAt

end TauCeti

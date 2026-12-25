/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.MFDeriv.OfCompLeft

/-!
# Inverse of an orientation-reversing diffeomorphism

The forward orientation-reversing derivative is invertible, so the continuous inverse is
differentiable at the image point. Negating the forward map's target orientation reduces reversal
for the inverse to orientation preservation under composition.
-/

public section

open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [FiniteDimensional ℝ E']
  {ι : Type*} [Fintype ι]

/-- The inverse of a `C^n` diffeomorphism `e` reverses orientations at `y` when `e` reverses them
at `e.symm y`. -/
theorem IsOrientationReversingAt.diffeomorph_symm [IsManifold I 1 M] [IsManifold I' 1 M']
    {o : Manifold.Orientation I M ι} {o' : Manifold.Orientation I' M' ι} {n : WithTop ℕ∞}
    {e : M ≃ₘ^n⟮I, I'⟯ M'} {y : M'} (h : IsOrientationReversingAt o o' e (e.symm y)) :
    IsOrientationReversingAt o' o e.symm y := by
  have hinv := h.isInvertible_mfderiv
  have he := (mdifferentiableAt_of_isInvertible_mfderiv hinv).hasMFDerivAt
  obtain ⟨D, hD⟩ := hinv
  rw [← hD] at he
  have hid : ⇑e ∘ ⇑e.symm = id := funext e.apply_symm_apply
  have hcomp : HasMFDerivWithinAt I' I' (⇑e ∘ ⇑e.symm) Set.univ y
      (ContinuousLinearMap.id ℝ (TangentSpace I' y)) := by
    rw [hid]
    exact hasMFDerivWithinAt_id Set.univ y
  have hsymm : MDifferentiableAt I' I e.symm y :=
    (hasMFDerivWithinAt_univ.mp (HasMFDerivWithinAt.of_comp_of_leftInverse
      (L := D.symm.toContinuousLinearMap) he e.symm.continuous.continuousAt.continuousWithinAt
      hcomp D.left_inv)).mdifferentiableAt
  have hp := (isOrientationPreservingAt_neg_right o o' e (e.symm y)).mpr h
  refine (isOrientationPreservingAt_neg_left o' o e.symm y).mp (hp.of_comp ?_ hsymm)
  rw [hid]
  exact isOrientationPreservingAt_id (-o') y

end TauCeti.Manifold.Orientation

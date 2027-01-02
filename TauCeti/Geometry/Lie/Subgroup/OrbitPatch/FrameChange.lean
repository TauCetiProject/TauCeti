/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.OrbitPatch
public import TauCeti.Geometry.Lie.Subgroup.TangentFrame.FrameChange

/-!
# Translation of exponential patches

Suppose that conjugation by `g` maps `H` into `K` and the representation is injective.
In the target coordinates, the image of each parameter set defines the translate
by `g` of the original exponential patch.
-/

public section

open Set TauCeti

attribute [local instance] TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G R X : Type*}

namespace Subgroup.IsTangentFrame

variable [Group G] {k m : ℕ} [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  [TopologicalSpace G] {ρ : G →* Rˣ} {H K : Subgroup G}
  {B : (Fin k → ℝ) →L[ℝ] R} {P : R →L[ℝ] (Fin k → ℝ)}
  {D : (Fin m → ℝ) →L[ℝ] R} {Q : R →L[ℝ] (Fin m → ℝ)}
  (h : IsTangentFrame ρ H B P) {g : G}
  (h' : IsTangentFrame ρ K D Q) (hle : H.map (MulAut.conj g).toMonoidHom ≤ K)

include h h' hle

/-- A change of coordinates sends each exponential patch to its translate. -/
theorem expPatch_frameChange [MulAction G X] (hρ : Function.Injective ρ)
    (x : X) (A : Set (Fin k → ℝ)) :
    ρ.expPatch D (g • x) (ρ.frameChange B.toLinearMap g Q.toLinearMap '' A) =
      (g • ·) '' ρ.expPatch B x A := by
  rw [MonoidHom.expPatch_def, MonoidHom.expPatch_def, image_image, image_image]
  simp only [h.linearExp_frameChange h' hle hρ, mul_smul, inv_smul_smul]

end Subgroup.IsTangentFrame

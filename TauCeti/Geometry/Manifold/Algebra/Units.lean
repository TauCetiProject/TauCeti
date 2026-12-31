/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Units of the algebra of `C^n` functions

Let `R` be a normed algebra in which geometric series converge, for example a complete one or a
normed field. Its units form an open subset on which inversion is smooth, so a `C^n` function
`f : M → R` is a unit of the algebra of `C^n` functions exactly when all its values are units. If
`R` is complete, then `Rˣ` is a Lie group, and the units of the algebra of `C^n` functions `M → R`
are the `C^n` maps from `M` to `Rˣ`.

## Main declarations

* `ContMDiffMap.isUnit_iff_forall_isUnit`: a `C^n` function is a unit exactly when its values are.
* `ContMDiffMap.unitsLift`: the group isomorphism
  `C^n⟮I, M; 𝓘(𝕜, R), Rˣ⟯ ≃* C^n⟮I, M; 𝓘(𝕜, R), R⟯ˣ`, the `C^n` analogue of
  `ContinuousMap.unitsLift`.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [ContMDiffRing 𝓘(𝕜, R) n R]

/-- A `C^n` function is a unit of the algebra of `C^n` functions exactly when all its values are
units. -/
theorem isUnit_iff_forall_isUnit [HasSummableGeomSeries R] {f : C^n⟮I, M; 𝓘(𝕜, R), R⟯} :
    IsUnit f ↔ ∀ x, IsUnit (f x) := by
  refine ⟨fun hf x ↦ ?_, fun hf ↦ ?_⟩
  · simpa only [evalAlgHom_apply] using hf.map (evalAlgHom x)
  let g : C^n⟮I, M; 𝓘(𝕜, R), R⟯ := ⟨fun x ↦ Ring.inverse (f x), fun x ↦
    (contDiffAt_ringInverse 𝕜 (hf x).unit).contMDiffAt.comp x (f.contMDiff x)⟩
  exact ⟨⟨f, g, ext fun x ↦ Ring.mul_inverse_cancel _ (hf x),
    ext fun x ↦ Ring.inverse_mul_cancel _ (hf x)⟩, rfl⟩

variable [CompleteSpace R]

/-- The `C^n` maps from `M` to the Lie group `Rˣ` are the invertible elements of the algebra of
`C^n` functions `M → R`. -/
def unitsLift : C^n⟮I, M; 𝓘(𝕜, R), Rˣ⟯ ≃* (C^n⟮I, M; 𝓘(𝕜, R), R⟯)ˣ where
  toFun g :=
    { val := ⟨fun x ↦ g x, Units.contMDiff_val.comp g.contMDiff⟩
      inv := ⟨fun x ↦ (g⁻¹) x, Units.contMDiff_val.comp (g⁻¹).contMDiff⟩
      val_inv := ext fun x ↦ (g x).mul_inv
      inv_val := ext fun x ↦ (g x).inv_mul }
  invFun u := ⟨fun x ↦ evalUnitsHom x u,
    .of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      (u.val.contMDiff.congr fun x ↦ coe_evalUnitsHom_apply x u)⟩
  left_inv _ := ext fun x ↦ Units.ext <| coe_evalUnitsHom_apply x _
  right_inv u := Units.ext <| ext fun x ↦ coe_evalUnitsHom_apply x u
  map_mul' _ _ := Units.ext <| ext fun _ ↦ rfl

/-- The `C^n` map `M → Rˣ` given by a unit takes the value of the unit at each point. -/
@[simp]
theorem unitsLift_symm_apply (u : (C^n⟮I, M; 𝓘(𝕜, R), R⟯)ˣ) (x : M) :
    unitsLift.symm u x = evalUnitsHom x u :=
  (rfl)

/-- The unit given by a `C^n` map `g : M → Rˣ` is the function `x ↦ g x`. -/
@[simp]
theorem val_unitsLift_apply (g : C^n⟮I, M; 𝓘(𝕜, R), Rˣ⟯) (x : M) :
    (unitsLift g : C^n⟮I, M; 𝓘(𝕜, R), R⟯) x = g x :=
  (rfl)

end ContMDiffMap

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Units of the algebra of `C^n` functions

Let `R` be a complete normed algebra. Its group of units `Rˣ` is an open subset of `R` and a Lie
group. A `C^n` function `f : M → R` whose values are units is therefore a `C^n` map `M → Rˣ`, and
its pointwise inverse is again `C^n`. So the units of the algebra of `C^n` functions `M → R` are the
`C^n` maps from `M` to `Rˣ`.

## Main declarations

* `ContMDiffMap.unitsMulEquiv`: the group isomorphism
  `C^n⟮I, M; 𝓘(𝕜, R), R⟯ˣ ≃* C^n⟮I, M; 𝓘(𝕜, R), Rˣ⟯`.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]
  [ContMDiffRing 𝓘(𝕜, R) n R]

/-- The invertible elements of the algebra of `C^n` functions `M → R` are the `C^n` maps from `M` to
the Lie group `Rˣ`. -/
def unitsMulEquiv : (C^n⟮I, M; 𝓘(𝕜, R), R⟯)ˣ ≃* C^n⟮I, M; 𝓘(𝕜, R), Rˣ⟯ where
  toFun u := ⟨fun x ↦ evalUnitsHom x u,
    .of_comp_isOpenEmbedding Units.isOpenEmbedding_val
      (u.val.contMDiff.congr fun x ↦ coe_evalUnitsHom_apply x u)⟩
  invFun g :=
    { val := ⟨fun x ↦ g x, Units.contMDiff_val.comp g.contMDiff⟩
      inv := ⟨fun x ↦ (g⁻¹) x, Units.contMDiff_val.comp (g⁻¹).contMDiff⟩
      val_inv := ext fun x ↦ (g x).mul_inv
      inv_val := ext fun x ↦ (g x).inv_mul }
  left_inv u := Units.ext <| ext fun x ↦ coe_evalUnitsHom_apply x u
  right_inv _ := ext fun x ↦ Units.ext <| coe_evalUnitsHom_apply x _
  map_mul' u v := ext fun x ↦ map_mul (evalUnitsHom x) u v

/-- The `C^n` map `M → Rˣ` given by a unit takes the value of the unit at each point. -/
@[simp]
theorem unitsMulEquiv_apply (u : (C^n⟮I, M; 𝓘(𝕜, R), R⟯)ˣ) (x : M) :
    unitsMulEquiv u x = evalUnitsHom x u :=
  (rfl)

/-- The unit given by a `C^n` map `g : M → Rˣ` is the function `x ↦ g x`. -/
@[simp]
theorem val_unitsMulEquiv_symm_apply (g : C^n⟮I, M; 𝓘(𝕜, R), Rˣ⟯) (x : M) :
    (unitsMulEquiv.symm g : C^n⟮I, M; 𝓘(𝕜, R), R⟯) x = g x :=
  (rfl)

end ContMDiffMap

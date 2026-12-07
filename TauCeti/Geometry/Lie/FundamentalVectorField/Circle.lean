/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
public import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# The fundamental vector fields of the circle acting on complex vector spaces

Mathlib's unit circle `Circle ⊆ ℂ` is a Lie group, and it acts smoothly on every complex normed
space `V` by scalar multiplication, `z • v = (z : ℂ) • v` (`Circle.smul_def`,
`Circle.instContMDiffSMul`). This file computes the fundamental vector fields of this action: an
element `ξ` of the Lie algebra of the circle acts on `V` by multiplication by the complex number
`ι_* ξ`, its image under the derivative at `1` of the inclusion `ι : Circle → ℂ`
(`TauCeti.fundamentalLinearMap_circle_apply`). Since the generator of the rotations
`t ↦ exp (t i)` has image `i` (`TauCeti.mvfderiv_coe_mfderiv_circleExp`), this generator acts by
`v ↦ i • v`. The same holds on the unit sphere of `V`, when its norm comes from a real inner
product (`TauCeti.mvfderiv_coe_fundamentalVectorField_sphere`). The functional `ξ ↦ Im (ι_* ξ)` on
the Lie algebra of the circle (`TauCeti.imCircleLieAlgebra`) takes the value `1` on this
generator, so it is nonzero; the moment maps of circle actions on complex vector spaces are its
multiples.

These are the inputs for the moment maps of circle actions on complex vector spaces, such as the
rotations of the phase space of a planar mechanical system.

## Main results

* `TauCeti.re_mvfderiv_coe_circle`: the image `ι_* ξ` of an element of the Lie algebra of the
  circle is purely imaginary.
* `TauCeti.fundamentalLinearMap_circle_apply`: the fundamental vector field of `ξ` is
  `v ↦ (ι_* ξ) • v`.
* `TauCeti.mvfderiv_coe_fundamentalVectorField_sphere`: on the unit sphere, read in the ambient
  space, it is again `z ↦ (ι_* ξ) • z`.
* `TauCeti.mvfderiv_coe_mfderiv_circleExp_apply`: read in `ℂ`, the velocity of `Circle.exp` at `0`
  sends `t` to `t i`.
* `TauCeti.imCircleLieAlgebra`, `TauCeti.imCircleLieAlgebra_mfderiv_circleExp`,
  `TauCeti.imCircleLieAlgebra_ne_zero`: the functional `ξ ↦ Im (ι_* ξ)`, which is `1` on the
  generator of `t ↦ exp (t i)`.
-/

public section

noncomputable section

open scoped Manifold ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

attribute [local instance] finrank_real_complex_fact'

namespace TauCeti

/-- **The Lie algebra of the circle is imaginary.** Read in `ℂ` by the derivative at `1` of the
inclusion `ι : Circle → ℂ`, every element `ξ` of the Lie algebra of the circle is purely imaginary:
`ι_* ξ` is a real multiple of the generator `i` of the rotations `t ↦ exp (t i)`. -/
theorem re_mvfderiv_coe_circle (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ).re = 0 := by
  -- Tangent vectors to the unit sphere at `1` are orthogonal to `1`, and `⟪1, z⟫_ℝ = Re z`. The
  -- inclusion `Circle → ℂ` is the inclusion of the unit sphere by definition.
  have h := inner_coe_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) (1 : Circle) ξ
  rwa [Complex.inner, Circle.coe_one, map_one, mul_one] at h

/-- **The fundamental vector fields of the circle action.** An element `ξ` of the Lie algebra of
the circle acts on a complex normed space by multiplication by its image `ι_* ξ ∈ ℂ` under the
derivative at `1` of the inclusion `ι : Circle → ℂ`. -/
theorem fundamentalLinearMap_circle_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) (v : V) :
    fundamentalLinearMap (𝓡 1) Circle V ξ v =
      mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ • v := by
  -- The orbit map of `v` is the inclusion followed by the real-linear map `c ↦ c • v`.
  let L : ℂ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℂ).smulRight v
  have horbit : (fun g : Circle ↦ g • v) = L ∘ (fun z : Circle ↦ (z : ℂ)) := by
    ext g
    simp [L, Circle.smul_def]
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) 1 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  rw [fundamentalLinearMap_apply, horbit,
    mvfderiv_comp_apply_of_differentiableAt L.differentiableAt hcoe, L.fderiv,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]

/-- **The fundamental vector fields of the circle action on a sphere.** Read in the ambient space,
the fundamental vector field of `ξ` for the circle acting by scalar multiplication on the unit
sphere of a complex normed space whose norm comes from a real inner product is `z ↦ (ι_* ξ) • z`,
where `ι_* ξ` is the image of `ξ` under the derivative at `1` of the inclusion `ι : Circle → ℂ`. -/
theorem mvfderiv_coe_fundamentalVectorField_sphere {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] {d : ℕ}
    [Fact (Module.finrank ℝ W = d + 1)] (ξ : GroupLieAlgebra (𝓡 1) Circle)
    (z : Metric.sphere (0 : W) 1) :
    mvfderiv (𝓡 d) ((↑) : Metric.sphere (0 : W) 1 → W) z (fundamentalVectorField (𝓡 d) ξ z) =
      mvfderiv (𝓡 1) (fun u : Circle ↦ (u : ℂ)) 1 ξ • (z : W) := by
  have hι : MDifferentiable (𝓡 d) 𝓘(ℝ, W) ((↑) : Metric.sphere (0 : W) 1 → W) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero
  have horbit : MDifferentiable (𝓡 1) (𝓡 d) fun u : Circle ↦ u • z :=
    (ContMDiffSMul.contMDiff_smul_const (I := 𝓡 1) (I' := 𝓡 d) (n := ∞) z).mdifferentiable
      (by simp)
  have hcoe : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun u : Circle ↦ (u : ℂ)) 1 :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt one_ne_zero
  -- Read in `W`, the orbit map of `z` is the inclusion of the circle followed by `c ↦ c • z`.
  let L : ℂ →L[ℝ] W := (ContinuousLinearMap.id ℝ ℂ).smulRight (z : W)
  have hcomp : ((↑) : Metric.sphere (0 : W) 1 → W) ∘ (fun u : Circle ↦ u • z) =
      L ∘ fun u : Circle ↦ (u : ℂ) := by
    funext u
    simp [L]
  rw [fundamentalVectorField_apply, ← mvfderiv_comp_apply_of_eq 1 (hι _) (horbit 1) (one_smul _ z),
    hcomp, mvfderiv_comp_apply_of_differentiableAt L.differentiableAt hcoe, L.fderiv,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]

/-- Read in `ℂ`, the velocity of `Circle.exp` at `0` sends `t` to `t i`: the scaled form of the
generator lemma `TauCeti.mvfderiv_coe_mfderiv_circleExp`. -/
theorem mvfderiv_coe_mfderiv_circleExp_apply (t : ℝ) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 t) =
      (t : ℂ) * Complex.I := by
  have h := (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1).map_smul t
    (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ))
  rw [mvfderiv_coe_mfderiv_circleExp, Complex.real_smul] at h
  -- The tangent spaces are type synonyms, so `t = t • 1` is passed by congruence.
  refine (congrArg (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1) ?_).trans h
  exact (congrArg (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0) (mul_one t).symm).trans
    ((mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0).map_smul t (1 : ℝ))

/-- The functional `ξ ↦ Im (ι_* ξ)` on the Lie algebra of the circle, where `ι_* ξ ∈ ℂ` is the
image of `ξ` under the derivative at `1` of the inclusion `ι : Circle → ℂ`. It is the dual of the
generator of `t ↦ exp (t i)` (`TauCeti.imCircleLieAlgebra_mfderiv_circleExp`). -/
def imCircleLieAlgebra : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (Complex.imCLM ∘L mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1).toLinearMap

/-- The functional `TauCeti.imCircleLieAlgebra` sends `ξ` to the imaginary part of `ι_* ξ`. -/
theorem imCircleLieAlgebra_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    imCircleLieAlgebra ξ = (mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ).im :=
  (rfl)

/-- The functional `ξ ↦ Im (ι_* ξ)` takes the value `1` on the generator of `t ↦ exp (t i)`, whose
image under `ι_*` is `i`. -/
theorem imCircleLieAlgebra_mfderiv_circleExp :
    imCircleLieAlgebra (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) = 1 :=
  -- `rw [imCircleLieAlgebra_apply]` fails here: the generator is typed as a tangent vector of
  -- `ℝ` rather than as an element of `ℝ`, so the goal is not syntactically an application of the
  -- lemma. Chaining the equations as terms applies them up to that definitional identification.
  (imCircleLieAlgebra_apply _).trans <|
    (congrArg Complex.im mvfderiv_coe_mfderiv_circleExp).trans Complex.I_im

/-- The functional `ξ ↦ Im (ι_* ξ)` on the Lie algebra of the circle is nonzero. -/
theorem imCircleLieAlgebra_ne_zero : imCircleLieAlgebra ≠ 0 := fun h ↦ by
  have h1 := imCircleLieAlgebra_mfderiv_circleExp
  rw [h] at h1
  -- `rw [LinearMap.zero_apply]` fails here: the generator is typed as a tangent vector of `ℝ`.
  exact zero_ne_one ((LinearMap.zero_apply _).symm.trans h1)

end TauCeti

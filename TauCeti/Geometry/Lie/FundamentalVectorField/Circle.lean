/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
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
* `TauCeti.realToCircleLieAlgebra`, `TauCeti.mvfderiv_coe_realToCircleLieAlgebra`: the real line
  `t ↦ t ξ` in the Lie algebra of the circle, read in `ℂ` as `t ↦ t i`.
* `TauCeti.imCircleLieAlgebra`, `TauCeti.imCircleLieAlgebra_mfderiv_circleExp`,
  `TauCeti.imCircleLieAlgebra_ne_zero`: the functional `ξ ↦ Im (ι_* ξ)`, which is `1` on the
  generator of `t ↦ exp (t i)`.
* `TauCeti.mvfderiv_coe_circle_eq_smul_I`, `TauCeti.InfinitesimalAction.fundamental_circle_apply`:
  `ι_* ξ = Im (ι_* ξ) i`, so `ξ` generates the vector field `v ↦ Im (ι_* ξ) • i v`.
* `TauCeti.InfinitesimalAction.orbitTangent_fundamental_circle`,
  `TauCeti.InfinitesimalAction.finrank_orbitTangent_fundamental_circle`: the orbit tangent space
  at `v` is the real span of `i v`, a line when `v ≠ 0`.
* `ContinuousMonoidHom.groupLieAlgebraWeight`: the real weight `ξ ↦ Im (ι_* (dχ ξ))` of a
  continuous character `χ : G → U(1)` on the tangent Lie algebra of `G`.
* `ContinuousMonoidHom.groupLieAlgebraWeight_leftInvariantDerivationEquivGroupLieAlgebra`,
  `ContinuousMonoidHom.groupLieAlgebraWeight_apply_eq_lieWeight`: on a Lie group, this weight is
  the real weight `ContinuousMonoidHom.lieWeight χ`, read on `T₁G`.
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
  -- The inclusion is equivariant, so it sends the fundamental vector field of the sphere to that
  -- of the linear action on `W`.
  rw [← fundamentalLinearMap_circle_apply, fundamentalLinearMap_apply_eq_fundamentalVectorField,
    ← mfderiv_fundamentalVectorField_of_map_smul (hι z) (horbit 1)
      (fun u ↦ by simp [Circle.smul_def]) ξ]
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply]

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

/-- The real line read in the Lie algebra `u(1)` of the circle, modelled on `ℝ¹`: `t ↦ t ξ` for
the generator `ξ` of `t ↦ exp (t i)`. It is the velocity of `Circle.exp` at `0`, typed as a map
`ℝ →L[ℝ] ℝ¹` rather than between tangent spaces. -/
def realToCircleLieAlgebra : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0

/-- `TauCeti.realToCircleLieAlgebra` sends `t` to the velocity of `Circle.exp` at `0` applied to
`t`. -/
theorem realToCircleLieAlgebra_apply (t : ℝ) :
    realToCircleLieAlgebra t = mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 t :=
  (rfl)

/-- Read in `ℂ`, the element `t ξ` of the Lie algebra of the circle is `t i`. -/
theorem mvfderiv_coe_realToCircleLieAlgebra (t : ℝ) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 (realToCircleLieAlgebra t) =
      (t : ℂ) * Complex.I :=
  mvfderiv_coe_mfderiv_circleExp_apply t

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

/-- **The Lie algebra of the circle is the line `ℝ i`.** Read in `ℂ`, every element `ξ` of the Lie
algebra of the circle is `ι_* ξ = Im (ι_* ξ) i`. -/
theorem mvfderiv_coe_circle_eq_smul_I (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mvfderiv (𝓡 1) (fun z : Circle ↦ (z : ℂ)) 1 ξ = imCircleLieAlgebra ξ • Complex.I := by
  rw [← Complex.re_add_im (mvfderiv _ _ _ ξ), re_mvfderiv_coe_circle, imCircleLieAlgebra_apply]
  simp

/-- **The fundamental vector fields of the circle are rotations.** The element `ξ` of the Lie
algebra of the circle generates the vector field `v ↦ Im (ι_* ξ) • i v` on a complex normed
space. -/
theorem InfinitesimalAction.fundamental_circle_apply [CompleteSpace V]
    (ξ : GroupLieAlgebra (𝓡 1) Circle) (v : V) :
    (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, V) V ξ v : V) =
      imCircleLieAlgebra ξ • Complex.I • v := by
  have h := fundamentalLinearMap_apply_eq_fundamentalVectorField (I := 𝓡 1) (G := Circle) ξ v
  rw [fundamentalLinearMap_circle_apply, mvfderiv_coe_circle_eq_smul_I, smul_assoc] at h
  rw [InfinitesimalAction.fundamental_apply]
  exact (NormedSpace.fromTangentSpace_apply v _).symm.trans h.symm

/-- The generator of the rotations `t ↦ exp (t i)` moves `v` with velocity `i v`. -/
theorem InfinitesimalAction.fundamental_circle_mfderiv_circleExp_apply [CompleteSpace V] (v : V) :
    (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, V) V
      (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) v : V) = Complex.I • v :=
  -- Chained as terms: the generator is a tangent vector of `ℝ` only up to unfolding, so `rw`
  -- does not find it.
  (fundamental_circle_apply _ v).trans <|
    (congrArg (· • Complex.I • v) imCircleLieAlgebra_mfderiv_circleExp).trans (one_smul ℝ _)

/-- **The orbit tangent space of the circle action** at `v` is the real span of the velocity `i v`
of the generator of the rotations `t ↦ exp (t i)`. -/
theorem InfinitesimalAction.orbitTangent_fundamental_circle [CompleteSpace V] (v : V) :
    (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, V) V).orbitTangent v =
      ℝ ∙ InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, V) V
        (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)) v := by
  -- The generator is abstracted to `g` because its argument `1 : ℝ` is a tangent vector of `ℝ`
  -- only up to definitional unfolding, which `rw` rejects.
  suffices h : ∀ g, imCircleLieAlgebra g = 1 →
      (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, V) V).orbitTangent v =
        ℝ ∙ InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, V) V g v from
    h _ imCircleLieAlgebra_mfderiv_circleExp
  intro g hg
  have hg0 : g ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hg
    exact zero_ne_one hg
  -- The Lie algebra of the circle is a line, so `g` spans it.
  have htop : ℝ ∙ g = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero g hg0).1 (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
  rw [orbitTangent_eq_range, LinearMap.range_eq_map, ← eval_apply, ← Set.image_singleton,
    ← Submodule.map_span, htop]

/-- The orbit tangent space of the circle action at a nonzero vector is a line. -/
theorem InfinitesimalAction.finrank_orbitTangent_fundamental_circle [CompleteSpace V] {v : V}
    (hv : v ≠ 0) :
    Module.finrank ℝ ((InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, V) V).orbitTangent v) =
      1 := by
  rw [orbitTangent_fundamental_circle]
  exact finrank_span_singleton fun h0 ↦ smul_ne_zero Complex.I_ne_zero hv
    ((fundamental_circle_mfderiv_circleExp_apply v).symm.trans h0)

end TauCeti

namespace ContinuousMonoidHom

open TauCeti

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

variable (IG : ModelWithCorners ℝ EG HG) in
/-- The **real weight** `ξ ↦ Im (ι_* (dχ ξ))` of a continuous character `χ : G → U(1)` on the
tangent Lie algebra of `G`: the differential of `χ` at the identity, followed by the functional
`TauCeti.imCircleLieAlgebra` that reads the Lie algebra of the circle as `ℝ`, with value `1` on
the generator of `t ↦ exp (t i)`. -/
def groupLieAlgebraWeight (χ : G →ₜ* Circle) : EG →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap imCircleLieAlgebra ∘L
    (χ : G →* Circle).groupLieAlgebraMap IG (𝓡 1)

/-- The real weight of `χ` is the imaginary part of `ι_* (dχ ξ)`. -/
theorem groupLieAlgebraWeight_apply {IG : ModelWithCorners ℝ EG HG} (χ : G →ₜ* Circle)
    (ξ : GroupLieAlgebra IG G) :
    χ.groupLieAlgebraWeight IG ξ =
      imCircleLieAlgebra ((χ : G →* Circle).groupLieAlgebraMap IG (𝓡 1) ξ) :=
  (rfl)

variable [FiniteDimensional ℝ EG] {IG : ModelWithCorners ℝ EG HG} [LieGroup IG ∞ G]
  [T2Space G] [BoundarylessManifold IG G]

/-- **The real weight on `T₁G` is the real weight on left-invariant derivations.** Read through
the identification of left-invariant derivations with `T₁G`, the weight `ξ ↦ Im (ι_* (dχ ξ))` of a
continuous character `χ : G → U(1)` is its weight `ContinuousMonoidHom.lieWeight χ`, normalized by
`χ (exp X) = Circle.exp (α_χ X)`. So the API of `ContinuousMonoidHom.lieWeight` (additivity in
`χ`, naturality, invariance under `Ad`) applies to `ContinuousMonoidHom.groupLieAlgebraWeight`. -/
theorem groupLieAlgebraWeight_leftInvariantDerivationEquivGroupLieAlgebra (χ : G →ₜ* Circle)
    (X : LeftInvariantDerivation IG G) :
    χ.groupLieAlgebraWeight IG (leftInvariantDerivationEquivGroupLieAlgebra (I := IG) (G := G)
      BoundarylessManifold.isInteriorPoint X) = lieWeight χ X := by
  -- The differential of `χ` at `1` is its Lie map, read in `T₁G` and `T₁ Circle`.
  have h := leftInvariantDerivationLieEquivGroupLieAlgebra_symm_groupLieAlgebraMap
    (χ.toContMDiffMonoidMorphism IG (𝓡 1)) X
  have hχ : (χ.toContMDiffMonoidMorphism IG (𝓡 1)).toMonoidHom = (χ : G →* Circle) :=
    MonoidHom.ext fun x ↦ by simp
  rw [hχ, LieEquiv.symm_apply_eq, leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply] at h
  rw [groupLieAlgebraWeight_apply, h, lieWeight_apply, lieMap_def]
  -- On the circle, both functionals send `t ξ₀` to `t`, for the generator `ξ₀` of `Circle.exp`.
  set Y := _root_.lieMap (χ.toContMDiffMonoidMorphism IG (𝓡 1)) X
  set t := circleLieAlgebraEquiv Y
  have hY : Y = circleLieAlgebraEquiv.symm t := (circleLieAlgebraEquiv.symm_apply_apply Y).symm
  have hξ :=
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace_circleLieAlgebraEquiv_symm t
  rw [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply, ← hY] at hξ
  -- Chained as terms: the generator is a tangent vector of `ℝ` only up to unfolding, so `rw`
  -- does not find it.
  have ht : mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 t =
      t • mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ) :=
    (congrArg (mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp 0) (mul_one t).symm).trans (map_smul _ t _)
  exact (congrArg imCircleLieAlgebra (hξ.trans ht)).trans <|
    (map_smul imCircleLieAlgebra t _).trans <|
      (congrArg (t • ·) imCircleLieAlgebra_mfderiv_circleExp).trans (mul_one t)

/-- **The real weight on `T₁G` is the real weight on left-invariant derivations**: the weight of
`ξ ∈ T₁G` is `ContinuousMonoidHom.lieWeight χ` at the left-invariant derivation `ξ` generates. -/
theorem groupLieAlgebraWeight_apply_eq_lieWeight (χ : G →ₜ* Circle)
    (ξ : GroupLieAlgebra IG G) :
    χ.groupLieAlgebraWeight IG ξ = lieWeight χ ((leftInvariantDerivationEquivGroupLieAlgebra
      (I := IG) (G := G) BoundarylessManifold.isInteriorPoint).symm ξ) := by
  rw [← groupLieAlgebraWeight_leftInvariantDerivationEquivGroupLieAlgebra,
    LinearEquiv.apply_symm_apply]

end ContinuousMonoidHom

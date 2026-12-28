/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Character
public import TauCeti.Geometry.Lie.FundamentalVectorField.Circle
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character

/-!
# The infinitesimal action on the line of a character

Let `χ : G → U(1)` be a continuous character of a finite-dimensional Lie group `G`, and let `G`
act on the line `ℂ_χ = TauCeti.CharacterLine χ` by `g • w = χ(g) w`. A continuous homomorphism of
Lie groups is smooth (`TauCeti.Lie.contMDiff_of_continuous_monoidHom`), so this action is smooth,
jointly in the group element and the vector (`TauCeti.CharacterLine.instContMDiffSMul`). It is
linear over `ℂ` and isometric, so it commutes with the complex structure `w ↦ i w`, which is
skew-adjoint with square `-1`.

This file computes its infinitesimal action. The element `ξ` of the Lie algebra of `G` acts by

`ξ_ℂ w = Im (ι_* (dχ ξ)) • i w`

(`TauCeti.fundamentalLinearMap_characterLine_apply`), where `dχ` is the differential of `χ` at the
identity and `ι_* η ∈ ℂ` is the image of an element `η` of the Lie algebra of the circle under the
derivative of the inclusion `ι : Circle → ℂ`, read as a real number by
`TauCeti.imCircleLieAlgebra`. So the infinitesimal action is `L(ξ) J₀` for the complex structure
`J₀ = i` and the *real weight* `L(ξ) = Im (ι_* (dχ ξ))` of `χ`
(`ContinuousMonoidHom.groupLieAlgebraWeight`, defined in
`TauCeti.Geometry.Lie.FundamentalVectorField.Circle`), which is therefore invariant under the
adjoint action (`ContinuousMonoidHom.groupLieAlgebraWeight_adjointContinuousLinearMap`). These are
the hypotheses under which a connection on a principal `G`-bundle `P` induces a Hermitian
connection on the line bundle `P ×_G ℂ_χ`, whose curvature is the image of the curvature of the
connection under `L`. The formula holds on every complex normed space on which `G` acts through `χ`
(`ContinuousMonoidHom.fundamentalLinearMap_apply_eq_groupLieAlgebraWeight_smul`).

## Main results

* `TauCeti.CharacterLine.instContMDiffSMul`: the action of a Lie group on the line of a continuous
  character is smooth.
* `ContinuousMonoidHom.fundamentalLinearMap_apply_eq_groupLieAlgebraWeight_smul`: if `G` acts on a
  complex normed space through `χ`, the infinitesimal action is `ξ ↦ Im (ι_* (dχ ξ)) • i`.
* `TauCeti.fundamentalLinearMap_characterLine_apply`: the case of the line of `χ`.
* `ContinuousMonoidHom.groupLieAlgebraWeight_leftInvariantDerivationEquivGroupLieAlgebra`,
  `ContinuousMonoidHom.groupLieAlgebraWeight_apply_eq_lieWeight`: on a Lie group, the real weight
  `ξ ↦ Im (ι_* (dχ ξ))` of a character `χ` is its weight `ContinuousMonoidHom.lieWeight χ`, read on
  `T₁G`.
* `ContinuousMonoidHom.groupLieAlgebraWeight_id_apply`: the weight of the identity character of the
  circle is `ξ ↦ Im (ι_* ξ)`.
* `ContinuousMonoidHom.groupLieAlgebraWeight_id_circleExpGenerator`: the weight of the identity
  character of the circle is one at the generator of `Circle.exp`.
* `ContinuousMonoidHom.groupLieAlgebraWeight_adjointContinuousLinearMap`: the real weight
  `ξ ↦ Im (ι_* (dχ ξ))` of a character is invariant under the adjoint action.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience,
  1969, Chapter XII (line bundles associated to characters, and their Chern classes).
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance] finrank_real_complex_fact'

namespace ContinuousMonoidHom

open TauCeti

section Action

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContMDiffSMul IG 𝓘(ℝ, V) 1 G V]

/-- **The infinitesimal action through a character.** Let `G` act on a complex normed space `V`
through a continuous character `χ : G → U(1)`, `g • v = χ(g) v`. The element `ξ` of the Lie algebra
of `G` acts by `v ↦ Im (ι_* (dχ ξ)) • i v`, where `dχ ξ` is its image under the differential of `χ`
at the identity and `ι_*` reads the Lie algebra of the circle in `ℂ`. -/
theorem fundamentalLinearMap_apply_eq_groupLieAlgebraWeight_smul (χ : G →ₜ* Circle)
    (hsmul : ∀ (g : G) (v : V), g • v = χ g • v) (ξ : GroupLieAlgebra IG G) (v : V) :
    fundamentalLinearMap IG G V ξ v = χ.groupLieAlgebraWeight IG ξ • (Complex.I • v) := by
  -- `G` acts through `χ` and the circle acts on `V` by complex multiplication, so `ξ` acts as
  -- `dχ ξ` does, by multiplication by `ι_* (dχ ξ) = Im (ι_* (dχ ξ)) i`.
  have hχ : MDifferentiableAt IG (𝓡 1) χ 1 :=
    (Lie.contMDiff_of_continuous_monoidHom χ (map_continuous χ)).mdifferentiableAt (by simp)
  rw [← MonoidHom.fundamentalLinearMap_groupLieAlgebraMap (χ : G →* Circle) hχ hsmul,
    fundamentalLinearMap_circle_apply, mvfderiv_coe_circle_eq_smul_I, smul_assoc,
    groupLieAlgebraWeight_apply]

end Action

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G] [T2Space G] [BoundarylessManifold IG G]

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
  rw [groupLieAlgebraWeight_apply, ← leftInvariantDerivationEquivGroupLieAlgebra_lieMap
    (h₁' := BoundarylessManifold.isInteriorPoint), lieWeight_apply, lieMap_def]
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

/-- The real weight of the identity character of the circle is `ξ ↦ Im (ι_* ξ)`. -/
@[simp]
theorem groupLieAlgebraWeight_id_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    (ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1) ξ = imCircleLieAlgebra ξ :=
  (groupLieAlgebraWeight_apply _ ξ).trans (congrArg imCircleLieAlgebra
    (DFunLike.congr_fun (MonoidHom.groupLieAlgebraMap_id (I := 𝓡 1) (G := Circle)) ξ))

/-- **The weight of the identity character of the circle is one at the generator**: the real
weight of `ContinuousMonoidHom.id Circle` takes the value `1` at the generator `circleExpGenerator`
of `t ↦ Circle.exp t`, read in `T₁S¹`. -/
theorem groupLieAlgebraWeight_id_circleExpGenerator :
    (ContinuousMonoidHom.id Circle).groupLieAlgebraWeight (𝓡 1)
      (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 1) (G := Circle)
        BoundarylessManifold.isInteriorPoint circleExpGenerator) = 1 := by
  rw [groupLieAlgebraWeight_leftInvariantDerivationEquivGroupLieAlgebra, lieWeight_id_circle,
    LinearEquiv.coe_toLinearMap, circleLieAlgebraEquiv_apply_generator]

end ContinuousMonoidHom

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

namespace TauCeti

variable {χ : G →ₜ* Circle}

namespace CharacterLine

/-- **The action of a Lie group on the line of a continuous character is smooth**: it is the
smooth action of the circle on `ℂ` (`Circle.instContMDiffSMul`) pulled back along the character,
which is smooth (`TauCeti.Lie.contMDiff_of_continuous_monoidHom`). -/
instance instContMDiffSMul [FiniteDimensional ℝ EG] [LieGroup IG ∞ G] :
    ContMDiffSMul IG 𝓘(ℝ, CharacterLine χ) ∞ G (CharacterLine χ) :=
  MulAction.contMDiffSMul_compHom (I := 𝓡 1) (f := (χ : G →* Circle))
    (Lie.contMDiff_of_continuous_monoidHom χ (map_continuous χ))

instance instContMDiffSMulOne [FiniteDimensional ℝ EG] [LieGroup IG ∞ G] :
    ContMDiffSMul IG 𝓘(ℝ, CharacterLine χ) 1 G (CharacterLine χ) :=
  ContMDiffSMul.of_le (M := CharacterLine χ) (show (1 : ℕ∞ω) ≤ ∞ by norm_cast)

end CharacterLine

/-- **The infinitesimal action on the line of a character.** The element `ξ` of the Lie algebra of
`G` acts on the line of `χ` by `w ↦ Im (ι_* (dχ ξ)) • i w`, where `dχ ξ` is its image under the
differential of `χ` at the identity and `ι_*` reads the Lie algebra of the circle in `ℂ`. -/
theorem fundamentalLinearMap_characterLine_apply [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]
    (ξ : GroupLieAlgebra IG G) (w : CharacterLine χ) :
    fundamentalLinearMap IG G (CharacterLine χ) ξ w =
      χ.groupLieAlgebraWeight IG ξ • (Complex.I • w) :=
  χ.fundamentalLinearMap_apply_eq_groupLieAlgebraWeight_smul CharacterLine.smul_eq_circle_smul ξ w

end TauCeti

namespace ContinuousMonoidHom

open TauCeti

/-- **The real weight of a character is invariant under the adjoint action**: for a continuous
character `χ : G → U(1)` of a finite-dimensional Lie group, `ξ ↦ Im (ι_* (dχ ξ))` is unchanged by
`Ad_g`. This weight is `ContinuousMonoidHom.lieWeight χ` read on `T₁G`
(`ContinuousMonoidHom.groupLieAlgebraWeight_apply_eq_lieWeight`), so this is the counterpart on
`T₁G` of `ContinuousMonoidHom.lieWeight_Ad`; it is proved here from the infinitesimal action on the
line of `χ`. -/
@[simp]
theorem groupLieAlgebraWeight_adjointContinuousLinearMap [FiniteDimensional ℝ EG]
    [LieGroup IG ∞ G] (χ : G →ₜ* Circle) (g : G) (ξ : EG) :
    χ.groupLieAlgebraWeight IG (Lie.adjointContinuousLinearMap (I := IG) g ξ) =
      χ.groupLieAlgebraWeight IG ξ :=
  -- The line of `χ` is acted on infinitesimally by multiples of `i`, which commutes with `G`.
  haveI : Nontrivial (CharacterLine χ) := (CharacterLine.toComplex χ).toEquiv.nontrivial
  apply_adjointContinuousLinearMap_eq_of_fundamentalLinearMap_eq_smul (I := IG)
    (V := CharacterLine χ) (J₀ := ContinuousLinearMap.lsmul ℝ ℂ Complex.I)
    (fun g w ↦ (smul_comm g Complex.I w).symm) (fun w ↦ by simp [smul_smul])
    (fun ξ w ↦ fundamentalLinearMap_characterLine_apply ξ w) g ξ

end ContinuousMonoidHom

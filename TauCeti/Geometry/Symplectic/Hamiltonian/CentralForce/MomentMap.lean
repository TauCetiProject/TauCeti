/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.Cylinder
public import TauCeti.Geometry.Symplectic.Cotangent.Rotation.SpecialOrthogonal


/-!
# Angular momentum as the moment map of the rotations of the punctured plane

The configuration space of a particle in a central force field, kept away from the centre, is the
punctured space `Q = V ∖ {0}` (`TauCeti.puncturedSpace`), an open subset of `V`. A group acting
linearly on `V` preserves it (`TauCeti.coe_smul_puncturedSpace`), and acts smoothly on it when it
acts smoothly on `V`. In particular the special orthogonal group
`SO(n)` rotates `ℝⁿ ∖ {0}`, and its cotangent lift to the manifold `T*(ℝⁿ ∖ {0})` is Hamiltonian
for the canonical symplectic form, with the coadjoint-equivariant moment map
`⟨μ(q, p), ξ⟩ = p(ξ_Q(q))` (`TauCeti.CotangentBundle.momentMap`,
`TauCeti.CotangentBundle.isEquivariantMomentMap_momentMap`).

This file identifies that moment map. On the invariant open subset `Q ⊆ ℝⁿ` it is the moment map
of `T*ℝⁿ` along the cotangent inclusion (`TauCeti.CotangentBundle.momentMap_openInclusion`),
hence the rotation moment map `A ↦ p(A q)` of `so(n)`
(`momentMap_specialOrthogonalGroup_puncturedSpace_eq_rotationMomentMap_comp`, in the namespace
`TauCeti.CotangentBundle`). In the plane every element of `so(2)` is a multiple `A₁₀ J` of the
quarter turn `J`, so

`⟨μ(q, p), ξ⟩ = A₁₀ (q₀ p₁ - q₁ p₀)`, where `A` is the matrix of `ξ` and `pᵢ = p eᵢ`

(`momentMap_specialOrthogonalGroup_puncturedSpace_apply_eq_mul_cotangentPlanarAngularMomentum`,
in the namespace `TauCeti.CotangentBundle`). That is, the angular momentum `L = q₀ p₁ - q₁ p₀`
(`TauCeti.cotangentPlanarAngularMomentum`), times the coordinate `ξ ↦ A₁₀` of the Lie algebra of
`SO(2)`, is the coadjoint-equivariant moment map of the cotangent lift to `T*(ℝ² ∖ {0})` of the
rotations of the punctured plane (`isEquivariantMomentMap_cotangentPlanarAngularMomentum_smul`, in
the namespace `TauCeti.CotangentBundle`): `dL = -ι_X ω` for the generator `X` of the lifted
rotations with `A = J`. The sign is that of the conventions `d⟨μ, ξ⟩ = -ι_(ξ_{T*Q}) ω` and
`ω = dλ`.

## Main results

* `momentMap_specialOrthogonalGroup_puncturedSpace_eq_rotationMomentMap_comp`, in the namespace
  `TauCeti.CotangentBundle`: the moment map of the cotangent-lifted action of `SO(n)` on
  `ℝⁿ ∖ {0}` is the rotation moment map.
* `momentMap_specialOrthogonalGroup_puncturedSpace_apply_eq_mul_cotangentPlanarAngularMomentum`,
  in the namespace `TauCeti.CotangentBundle`: for `SO(2)`, `⟨μ(q, p), ξ⟩ = A₁₀ (q₀ p₁ - q₁ p₀)`.
* `isEquivariantMomentMap_cotangentPlanarAngularMomentum_smul`, in the namespace
  `TauCeti.CotangentBundle`: the planar angular momentum is the moment map of the cotangent-lifted
  rotations of `ℝ² ∖ {0}`.

## References

* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 11.4 and 12.1 (the angular momentum as the momentum
  map of cotangent-lifted rotations).
* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 8 and 20 (planar central forces and Noether's theorem
  for the rotations of the plane).
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-! ### The moment map of the rotations of the punctured space -/

section SpecialOrthogonal

open LieAlgebra.Orthogonal
open scoped _root_.Matrix _root_.Matrix.Norms.L2Operator

attribute [local instance] _root_.Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField ContMDiffMul.boundarylessManifold
attribute [local instance 100] LieRing.ofAssociativeRing

namespace CotangentBundle

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The moment map of the cotangent-lifted rotations of `ℝⁿ ∖ {0}`.** The special orthogonal
group `SO(n)` rotates the punctured space `ℝⁿ ∖ {0}`. The moment map `⟨μ(q, p), ξ⟩ = p(ξ_Q(q))`
of its cotangent lift to `T*(ℝⁿ ∖ {0})` is the rotation moment map `A ↦ p(A q)`
(`TauCeti.rotationMomentMap`), read through the identification of the Lie algebra of `SO(n)` with
`so(n)` (`TauCeti.specialOrthogonalLieAlgebraEquiv`). -/
theorem momentMap_specialOrthogonalGroup_puncturedSpace_eq_rotationMomentMap_comp
    (z : CotangentBundle 𝓘(ℝ, n → ℝ) (puncturedSpace (n → ℝ))) :
    momentMap (Matrix.specialUnitaryGroup.model n ℝ) (Matrix.specialOrthogonalGroup n ℝ) z =
      (rotationMomentMap n ((z.proj : n → ℝ), z.snd)).comp
        (specialOrthogonalLieAlgebraEquiv n).toLinearMap := by
  -- On `T*ℝⁿ` the moment map is the rotation moment map, and in the coordinates of `T*ℝⁿ` the
  -- cotangent inclusion keeps the base point and the covector.
  rw [← momentMap_openInclusion _ coe_smul_puncturedSpace,
    momentMap_specialOrthogonalGroup_eq_rotationMomentMap_comp,
    modelSpaceDiffeomorph_openInclusion]
  -- The two sides differ only in the type ascribed to the covector `z.snd`, the tangent dual
  -- `TangentSpace 𝓘(ℝ, ℝⁿ) q →L[ℝ] ℝ` or `StrongDual ℝ ℝⁿ`, which agree by definition.
  rfl

/-- **The moment map of the cotangent-lifted rotations of the punctured plane is the angular
momentum.** For the element `ξ` of the Lie algebra of `SO(2)` with matrix `A`, the moment map of
the cotangent lift to `T*(ℝ² ∖ {0})` is `⟨μ(q, p), ξ⟩ = A₁₀ (q₀ p₁ - q₁ p₀)`
(`TauCeti.cotangentPlanarAngularMomentum`), where `pᵢ = p eᵢ`. -/
theorem momentMap_specialOrthogonalGroup_puncturedSpace_apply_eq_mul_cotangentPlanarAngularMomentum
    (z : CotangentBundle 𝓘(ℝ, Fin 2 → ℝ) (puncturedSpace (Fin 2 → ℝ)))
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 2) ℝ)
      (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) :
    momentMap (Matrix.specialUnitaryGroup.model (Fin 2) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 2) ℝ) z ξ =
      (specialOrthogonalLieAlgebraEquiv (Fin 2) ξ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
        cotangentPlanarAngularMomentum ((z.proj : Fin 2 → ℝ), z.snd) := by
  rw [momentMap_specialOrthogonalGroup_puncturedSpace_eq_rotationMomentMap_comp,
    LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom, rotationMomentMap_fin_two]

/-- **The angular momentum is the moment map of the rotations of the punctured plane.** The
planar angular momentum `L = q₀ p₁ - q₁ p₀` (`TauCeti.cotangentPlanarAngularMomentum`), times the
coordinate `ξ ↦ A₁₀` of the Lie algebra of `SO(2)`, where `A` is the matrix of `ξ`, is a
coadjoint-equivariant moment map of the cotangent lift to `T*(ℝ² ∖ {0})` of the rotations of
`ℝ² ∖ {0}`, for the canonical symplectic form. -/
theorem isEquivariantMomentMap_cotangentPlanarAngularMomentum_smul :
    (symplecticForm 𝓘(ℝ, Fin 2 → ℝ)
        (puncturedSpace (Fin 2 → ℝ))).IsEquivariantMomentMap fun z ↦
      cotangentPlanarAngularMomentum ((z.proj : Fin 2 → ℝ), z.snd) •
        ((Matrix.entryLinearMap ℝ ℝ (1 : Fin 2) (0 : Fin 2)).comp
          ((so (Fin 2) ℝ).incl.toLinearMap.comp
            (specialOrthogonalLieAlgebraEquiv (Fin 2)).toLinearMap)) := by
  convert isEquivariantMomentMap_momentMap (IG := Matrix.specialUnitaryGroup.model (Fin 2) ℝ)
    (G := Matrix.specialOrthogonalGroup (Fin 2) ℝ) (I := 𝓘(ℝ, Fin 2 → ℝ))
    (M := puncturedSpace (Fin 2 → ℝ)) using 1
  funext z
  ext ξ
  rw [momentMap_specialOrthogonalGroup_puncturedSpace_apply_eq_mul_cotangentPlanarAngularMomentum,
    mul_comm]
  -- Both sides are `L · A₁₀`, with the coordinate `A₁₀` unfolded on the left.
  rfl

end CotangentBundle

end SpecialOrthogonal

end TauCeti

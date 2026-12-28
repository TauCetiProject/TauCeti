/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Exponential.OneParameter
public import TauCeti.Geometry.Manifold.Instances.Unitary.Special

public import TauCeti.Algebra.Lie.Orthogonal.CoadjointOrbit
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Orbit

import TauCeti.Geometry.Lie.Adjoint.Units.Basic
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

/-!
# The Lie algebra of the special orthogonal group

The special orthogonal group `SO(n) = Matrix.specialOrthogonalGroup n ℝ` is a Lie group, with the
native structure of the special unitary group `Matrix.specialUnitaryGroup n ℝ`
(`TauCeti.Geometry.Manifold.Instances.Unitary.Special`), embedded in the matrices. This file
identifies its Lie algebra with the orthogonal Lie algebra `so(n) = LieAlgebra.Orthogonal.so n ℝ`
of skew-symmetric matrices: the differential at the identity of the inclusion
`SO(n) → Matrix n n ℝ` is a linear isomorphism onto `so(n)`
(`TauCeti.specialOrthogonalLieAlgebraEquiv`).

* It takes values in `so(n)`, because `SO(n)` lies in the orthogonal group, whose Lie algebra
  consists of skew-adjoint elements
  (`Unitary.tangentSpaceCastModel_mfderiv_val_mem_skewAdjoint`): differentiating `Aᵀ A = 1` at
  `A = 1` gives `Xᵀ + X = 0`.
* It is injective, because the inclusion is an immersion
  (`Matrix.specialUnitaryGroup.isImmersion_val`).
* It is surjective: a skew-symmetric matrix `X` is the velocity at `t = 0` of the smooth curve
  `t ↦ exp (t X)`, which stays in `SO(n)` (`Matrix.exp_mem_specialOrthogonalGroup_of_mem_so`).

It preserves the Lie brackets, so it is an isomorphism of Lie algebras: the inclusion is the
differential of the smooth homomorphism from `SO(n)` into the invertible matrices
(`Matrix.specialUnitaryGroup.toUnitsSmoothHom`), whose Lie algebra is the matrices with the
commutator bracket (`TauCeti.Lie.groupLieAlgebra_units_ad_apply`), and the differential of a smooth
homomorphism preserves brackets (`ContMDiffMonoidMorphism.groupLieAlgebraMap_lie`).

Under this isomorphism the adjoint action of the Lie group `SO(n)` is conjugation,
`Ad_g A = g A g⁻¹ = g A gᵀ` (`TauCeti.specialOrthogonalLieAlgebraEquiv_adjointRepresentation`),
as it is on the invertible matrices (`TauCeti.Lie.tangentAd_units`). Dually, its coadjoint action
is the coadjoint representation `TauCeti.specialOrthogonalCoadjointRepresentation` of `SO(n)` on
`so(n)*` (`TauCeti.coadjointRepresentation_comp_specialOrthogonalLieAlgebraEquiv`).

For `n = 3`, composing with the hat map `TauCeti.soThreeEquiv` identifies the dual of the Lie
algebra of `SO(3)` with `ℝ³` (`TauCeti.specialOrthogonalThreeDualEquiv`), and the coadjoint
stabilizer of the functional of `m ≠ 0` is the line of infinitesimal rotations about `m`. So the
coadjoint orbits `SO(3) ⧸ SO(3)_c` of nonzero functionals `c` are two-dimensional. In these
coordinates the coadjoint action of the Lie group `SO(3)` is the rotation of `ℝ³`,
`Ad*_g ν_m = ν_(g m)` (`TauCeti.coadjointRepresentation_specialOrthogonalThreeDualEquiv`), so the
coadjoint stabilizer of `ν_m` is the group of rotations fixing `m`, and since rotations act
transitively on the spheres about the origin, **the coadjoint orbit of `ν_m` is the sphere of
radius `√(m ⬝ᵥ m)`** (`TauCeti.range_coadjointRepresentation_specialOrthogonalThreeDualEquiv`).
These are the Lie group forms of the statements about the matrix representations in
`TauCeti.Algebra.Lie.Orthogonal.CoadjointOrbit`.

The hat map also gives the Lie algebra of `SO(3)` the dot product `B(û, v̂) = u ⬝ᵥ v`
(`TauCeti.specialOrthogonalThreeForm`). It is nondegenerate and invariant under the adjoint
action, which is the rotation `Ad_g û = (g u)^` of `ℝ³`
(`TauCeti.adjointRepresentation_specialOrthogonalThreeEquiv`), and its identification `B♭` of the
Lie algebra with its dual is `û ↦ ν_u`
(`TauCeti.specialOrthogonalThreeForm_specialOrthogonalThreeEquiv`). Through it momentum maps of
actions of `SO(3)` take values in the Lie algebra (`TauCeti.lieAlgebraMomentMap`).

As for the special unitary group, matrices carry the `ℓ²` operator norm: the statements are made
with `open scoped Matrix.Norms.L2Operator` and the local instance `Matrix.l2OpNormedAlgebraReal`.

## Main declarations

* `TauCeti.specialOrthogonalLieAlgebraEquiv`: the Lie algebra of `SO(n)` is isomorphic to `so(n)` as
  a Lie algebra, by the differential of the inclusion at the identity.
* `TauCeti.finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three`: the Lie algebra of `SO(3)` has
  dimension `3`.
* `TauCeti.specialOrthogonalThreeDualEquiv`: the dual of the Lie algebra of `SO(3)` is `ℝ³`, the
  vector `m` giving the functional `ν_m` that pairs `ξ` with `m ⬝ᵥ u` when `ξ` corresponds to `û`.
* `TauCeti.specialOrthogonalThreeEquiv`: the hat map `u ↦ û` from `ℝ³` onto the Lie algebra of
  `SO(3)`.
* `TauCeti.specialOrthogonalThreeForm`: the dot product `B(û, v̂) = u ⬝ᵥ v` on the Lie algebra of
  `SO(3)`, nondegenerate (`TauCeti.nondegenerate_specialOrthogonalThreeForm`) and invariant under
  the adjoint action (`TauCeti.isInvariantForm_specialOrthogonalThreeForm`).
* `TauCeti.lieAnnihilator_specialOrthogonalThreeDualEquiv_toSubmodule_eq`,
  `TauCeti.finrank_lieAnnihilator_specialOrthogonalThreeDualEquiv`,
  `TauCeti.lieAnnihilator_specialOrthogonalThreeDualEquiv_eq_top_iff`: the coadjoint stabilizer of
  `ν_m` in the Lie algebra of `SO(3)` is the line of infinitesimal rotations about `m` for
  `m ≠ 0`, and all of it only for `m = 0`.
* `TauCeti.finrank_quotientModelSpace_stabilizer_specialOrthogonalGroup`: the coadjoint orbit of a
  nonzero functional on the Lie algebra of `SO(3)` is two-dimensional.
* `TauCeti.specialOrthogonalLieAlgebraEquiv_adjointRepresentation`,
  `TauCeti.coadjointRepresentation_comp_specialOrthogonalLieAlgebraEquiv`: the adjoint action of
  `SO(n)` is conjugation, and its coadjoint action is the dual of conjugation.
* `TauCeti.coadjointRepresentation_specialOrthogonalThreeDualEquiv`,
  `TauCeti.mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff`: the
  coadjoint action of `SO(3)` is the rotation of `ℝ³`, and the stabilizer of `ν_m` fixes `m`.
* `TauCeti.specialOrthogonalThreeDualEquiv_mem_range_coadjointRepresentation_iff`,
  `TauCeti.range_coadjointRepresentation_specialOrthogonalThreeDualEquiv`: the coadjoint orbits of
  `SO(3)` are the spheres about the origin.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Springer GTM 222 (2015),
  Sections 3.3 and 3.4 (the Lie algebras of the matrix Lie groups `O(n)` and `SO(n)`).
* J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition, Texts
  in Applied Mathematics 17, Springer, 1999, Section 14.2 (the coadjoint orbits of `SO(3)`).
-/

public section

noncomputable section

open Manifold NormedSpace
open scoped ContDiff Manifold Matrix Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The differential at the identity of the inclusion of `SO(n)` into the matrices takes values
in the skew-symmetric matrices `so(n)`. -/
theorem mvfderiv_specialOrthogonalGroup_val_mem_so
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1 ξ ∈
      LieAlgebra.Orthogonal.so n ℝ := by
  -- The inclusion factors through the orthogonal group `unitary (Matrix n n ℝ)`, whose Lie algebra
  -- consists of skew-adjoint matrices.
  let ι := Submonoid.inclusion
    (Matrix.specialUnitaryGroup_le_unitaryGroup (n := n) (α := ℝ))
  have hcomp : (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) =
      (Subtype.val : unitary (Matrix n n ℝ) → Matrix n n ℝ) ∘ ι := rfl
  have hι : MDifferentiableAt (Matrix.specialUnitaryGroup.model n ℝ)
      (Unitary.model (Matrix n n ℝ)) ι 1 :=
    Matrix.specialUnitaryGroup.isSmoothEmbedding_inclusion_unitaryGroup.contMDiff
      |>.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (Unitary.model (Matrix n n ℝ)) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : unitary (Matrix n n ℝ) → Matrix n n ℝ) 1 :=
    Unitary.contMDiff_val.mdifferentiableAt (by simp)
  rw [hcomp, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mfderiv_comp_of_eq hval hι (map_one ι)]
  exact (Matrix.mem_so_iff_mem_skewAdjoint _).2
    (Unitary.tangentSpaceCastModel_mfderiv_val_mem_skewAdjoint _)

variable (n) in
/-- The differential at the identity of the inclusion `SO(n) → Matrix n n ℝ`, with values in
`so(n)`. -/
private def specialOrthogonalLieAlgebraMap :
    GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ) (Matrix.specialOrthogonalGroup n ℝ) →ₗ[ℝ]
      LieAlgebra.Orthogonal.so n ℝ :=
  LinearMap.codRestrict (LieAlgebra.Orthogonal.so n ℝ).toSubmodule
    (mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1).toLinearMap
    mvfderiv_specialOrthogonalGroup_val_mem_so

private theorem coe_specialOrthogonalLieAlgebraMap_apply
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalLieAlgebraMap n ξ : Matrix n n ℝ) =
      mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1 ξ := by
  rw [specialOrthogonalLieAlgebraMap, LinearMap.codRestrict_apply]
  rfl

private theorem injective_specialOrthogonalLieAlgebraMap :
    Function.Injective (specialOrthogonalLieAlgebraMap n) := by
  intro ξ η h
  have h' := congrArg (fun A : LieAlgebra.Orthogonal.so n ℝ ↦ (A : Matrix n n ℝ)) h
  -- `h'` says that the differentials of the inclusion at `1` agree on `ξ` and `η`.
  exact (Matrix.specialUnitaryGroup.isImmersion_val.isImmersionAt 1).mfderiv_injective (by simp) h'

private theorem surjective_specialOrthogonalLieAlgebraMap :
    Function.Surjective (specialOrthogonalLieAlgebraMap n) := by
  rintro ⟨A, hA⟩
  -- The exponential line of `A` is a smooth curve in `SO(n)` through `1` with velocity `A`.
  let γ : ℝ → Matrix.specialOrthogonalGroup n ℝ := fun t ↦
    ⟨exp (t • A), Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _
      ((LieAlgebra.Orthogonal.so n ℝ).smul_mem t hA)⟩
  have hγ0 : γ 0 = 1 := Subtype.ext (by simp [γ])
  have hγs : ContMDiff 𝓘(ℝ) (Matrix.specialUnitaryGroup.model n ℝ) ∞ γ :=
    Matrix.specialUnitaryGroup.contMDiff_iff.2 ((contDiff_exp_smul A).of_le le_top).contMDiff
  have hγ : MDifferentiableAt 𝓘(ℝ) (Matrix.specialUnitaryGroup.model n ℝ) γ 0 :=
    hγs.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1 :=
    Matrix.specialUnitaryGroup.contMDiff_val.mdifferentiableAt (by simp)
  have hd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, Matrix n n ℝ) (Subtype.val ∘ γ) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight A) := by
    have h := hasDerivAt_exp_smul_const A (0 : ℝ)
    rw [zero_smul, exp_zero, one_mul] at h
    exact h.hasFDerivAt.hasMFDerivAt
  -- The chain rule along `Subtype.val ∘ γ = fun t ↦ exp (t • A)`, evaluated on the unit vector.
  have h1 := DFunLike.congr_fun ((mfderiv_comp_of_eq hval hγ hγ0).symm.trans hd.mfderiv) (1 : ℝ)
  -- The differential of the inclusion is taken at `γ 0`, which is `1`; at `1` the map is its
  -- codomain restriction to `so(n)`.
  have h2 : ∀ e : Matrix.specialOrthogonalGroup n ℝ, e = 1 →
      ∀ v, mfderiv (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ) Subtype.val e v =
        (specialOrthogonalLieAlgebraMap n v : Matrix n n ℝ) := by
    rintro e rfl v
    rw [coe_specialOrthogonalLieAlgebraMap_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
      NormedSpace.fromTangentSpace_apply]
  refine ⟨mfderiv 𝓘(ℝ) (Matrix.specialUnitaryGroup.model n ℝ) γ 0 (1 : ℝ), Subtype.ext ?_⟩
  rw [← h2 _ hγ0]
  -- Both sides of `h1` evaluate by definition: `(L ∘ M) 1 = L (M 1)` and `(t ↦ t • A) 1 = 1 • A`.
  exact h1.trans (one_smul ℝ A)

private theorem bijective_specialOrthogonalLieAlgebraMap :
    Function.Bijective (specialOrthogonalLieAlgebraMap n) :=
  ⟨injective_specialOrthogonalLieAlgebraMap, surjective_specialOrthogonalLieAlgebraMap⟩

/-- The differential at the identity of the inclusion of `SO(n)` into the invertible matrices,
read in the matrices, is that of the inclusion into the matrices. -/
private theorem groupLieAlgebraMap_toUnitsSmoothHom
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    ((Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ).toMonoidHom.groupLieAlgebraMap
        (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ) ξ : Matrix n n ℝ) =
      (specialOrthogonalLieAlgebraMap n ξ : Matrix n n ℝ) := by
  have hφ : MDifferentiableAt (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ)
      (Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ) 1 :=
    (Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ).contMDiff_toFun.mdifferentiableAt (by simp)
  have hcomp : (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) =
      (Units.val : (Matrix n n ℝ)ˣ → Matrix n n ℝ) ∘
        Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ :=
    funext fun g ↦ (Matrix.specialUnitaryGroup.val_toUnitsSmoothHom_apply g).symm
  rw [coe_specialOrthogonalLieAlgebraMap_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply,
    hcomp,
    mfderiv_comp 1 ((Units.hasMFDerivAt_val (𝕜 := ℝ) _).mdifferentiableAt) hφ,
    (Units.hasMFDerivAt_val (𝕜 := ℝ) _).mfderiv, MonoidHom.groupLieAlgebraMap_apply]
  -- What is left is `id (dφ ξ) = dφ ξ`, both sides read in `Matrix n n ℝ`, which is the tangent
  -- space of the invertible matrices at `1` and their Lie algebra.
  rfl

/-- The differential at the identity of the inclusion `SO(n) → Matrix n n ℝ` preserves the Lie
bracket: it is the differential of the smooth homomorphism into the invertible matrices, whose Lie
algebra carries the commutator bracket. -/
private theorem specialOrthogonalLieAlgebraMap_lie
    (ξ η : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    specialOrthogonalLieAlgebraMap n ⁅ξ, η⁆ =
      ⁅specialOrthogonalLieAlgebraMap n ξ, specialOrthogonalLieAlgebraMap n η⁆ := by
  refine Subtype.ext ?_
  -- In the Lie algebra of the invertible matrices the bracket is the commutator.
  have h := Lie.groupLieAlgebra_units_ad_apply (R := Matrix n n ℝ)
    ((Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ).toMonoidHom.groupLieAlgebraMap
      (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ) ξ)
    ((Matrix.specialUnitaryGroup.toUnitsSmoothHom n ℝ).toMonoidHom.groupLieAlgebraMap
      (Matrix.specialUnitaryGroup.model n ℝ) 𝓘(ℝ, Matrix n n ℝ) η)
  rw [LieAlgebra.ad_apply, ← ContMDiffMonoidMorphism.groupLieAlgebraMap_lie,
    groupLieAlgebraMap_toUnitsSmoothHom, groupLieAlgebraMap_toUnitsSmoothHom,
    groupLieAlgebraMap_toUnitsSmoothHom] at h
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  exact h

variable (n) in
/-- **The Lie algebra of the special orthogonal group is `so(n)`.** The differential at the
identity of the inclusion of `SO(n) = Matrix.specialOrthogonalGroup n ℝ` into the matrices is an
isomorphism of Lie algebras from its Lie algebra onto the skew-symmetric matrices
`so(n) = LieAlgebra.Orthogonal.so n ℝ`, with the commutator bracket. -/
def specialOrthogonalLieAlgebraEquiv :
    GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ) (Matrix.specialOrthogonalGroup n ℝ) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so n ℝ :=
  LieEquiv.ofBijective
    { specialOrthogonalLieAlgebraMap n with map_lie' := specialOrthogonalLieAlgebraMap_lie _ _ }
    bijective_specialOrthogonalLieAlgebraMap

/-- The element of `so(n)` attached to `ξ` is the differential of the inclusion
`SO(n) → Matrix n n ℝ` at the identity, applied to `ξ`. -/
@[simp]
theorem coe_specialOrthogonalLieAlgebraEquiv_apply
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    (specialOrthogonalLieAlgebraEquiv n ξ : Matrix n n ℝ) =
      mvfderiv (Matrix.specialUnitaryGroup.model n ℝ)
        (Subtype.val : Matrix.specialOrthogonalGroup n ℝ → Matrix n n ℝ) 1 ξ := by
  rw [specialOrthogonalLieAlgebraEquiv, ← LieEquiv.coe_toLinearEquiv,
    LieEquiv.toLinearEquiv_ofBijective, LinearEquiv.ofBijective_apply,
    coe_specialOrthogonalLieAlgebraMap_apply]

/-! ### The adjoint and coadjoint actions of `SO(n)` -/

/-- **The adjoint action of the special orthogonal group is conjugation.** Under the isomorphism
`TauCeti.specialOrthogonalLieAlgebraEquiv` of the Lie algebra of `SO(n)` with `so(n)`, the adjoint
action `Ad_g` of the Lie group `SO(n)` becomes `A ↦ g A g⁻¹ = g A gᵀ`, the representation
`TauCeti.specialOrthogonalAdjointRepresentation`. -/
theorem specialOrthogonalLieAlgebraEquiv_adjointRepresentation
    (g : Matrix.specialOrthogonalGroup n ℝ)
    (ξ : GroupLieAlgebra (Matrix.specialUnitaryGroup.model n ℝ)
      (Matrix.specialOrthogonalGroup n ℝ)) :
    specialOrthogonalLieAlgebraEquiv n
        (Lie.adjointRepresentation ℝ (Matrix.specialUnitaryGroup.model n ℝ)
          (Matrix.specialOrthogonalGroup n ℝ) g ξ) =
      specialOrthogonalAdjointRepresentation n ℝ g (specialOrthogonalLieAlgebraEquiv n ξ) := by
  refine Subtype.ext ?_
  -- Read both sides through the inclusion `φ` of `SO(n)` into the invertible matrices: `dφ`
  -- intertwines the adjoint actions, and on the invertible matrices `Ad_g` is conjugation by `g`,
  -- with `g⁻¹ = gᵀ` since `g` is orthogonal.
  rw [coe_specialOrthogonalAdjointRepresentation_apply, coe_specialOrthogonalLieAlgebraEquiv_apply,
    coe_specialOrthogonalLieAlgebraEquiv_apply, ← coe_specialOrthogonalLieAlgebraMap_apply,
    ← coe_specialOrthogonalLieAlgebraMap_apply, ← groupLieAlgebraMap_toUnitsSmoothHom,
    ← groupLieAlgebraMap_toUnitsSmoothHom, Lie.adjointRepresentation_apply,
    MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap, ← Lie.tangentAd_apply]
  refine (Lie.tangentAd_units _ _).trans ?_
  rw [← map_inv, ContMDiffMonoidMorphism.coe_toMonoidHom,
    Matrix.specialUnitaryGroup.val_toUnitsSmoothHom_apply,
    Matrix.specialUnitaryGroup.val_toUnitsSmoothHom_apply, ← Matrix.star_eq_inv,
    Matrix.specialUnitaryGroup.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- **The coadjoint action of the special orthogonal group is the dual of conjugation.** Reading a
functional `ν` on `so(n)` on the Lie algebra of `SO(n)` through
`TauCeti.specialOrthogonalLieAlgebraEquiv`, the coadjoint action of the Lie group `SO(n)` becomes
the coadjoint representation `TauCeti.specialOrthogonalCoadjointRepresentation` of `SO(n)` on
`so(n)*`. -/
theorem coadjointRepresentation_comp_specialOrthogonalLieAlgebraEquiv
    (g : Matrix.specialOrthogonalGroup n ℝ) (ν : Module.Dual ℝ (LieAlgebra.Orthogonal.so n ℝ)) :
    Lie.coadjointRepresentation ℝ (Matrix.specialUnitaryGroup.model n ℝ)
        (Matrix.specialOrthogonalGroup n ℝ) g
        (ν ∘ₗ (specialOrthogonalLieAlgebraEquiv n).toLinearEquiv.toLinearMap) =
      specialOrthogonalCoadjointRepresentation n ℝ g ν ∘ₗ
        (specialOrthogonalLieAlgebraEquiv n).toLinearEquiv.toLinearMap := by
  ext ξ
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    Lie.coadjointRepresentation_apply, specialOrthogonalCoadjointRepresentation_apply_apply]
  rw [← Lie.adjointRepresentation_apply, specialOrthogonalLieAlgebraEquiv_adjointRepresentation]

/-! ### The dual of the Lie algebra of `SO(3)` -/

section Three

open Module

/-- The Lie algebra of the rotation group `SO(3)`. -/
local notation "𝔰𝔬₃" => GroupLieAlgebra (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
  (Matrix.specialOrthogonalGroup (Fin 3) ℝ)

/-- **The dual of the Lie algebra of `SO(3)` is `ℝ³`.** The vector `m` gives the functional
`ν_m : ξ ↦ m ⬝ᵥ u` on the Lie algebra of `SO(3)`, where `u ⨯₃ ·` is the infinitesimal rotation of
`ξ`, that is, `ξ` corresponds to the hat matrix `û` under `TauCeti.specialOrthogonalLieAlgebraEquiv`
and `TauCeti.soThreeEquiv`. It is `TauCeti.soThreeDualEquiv` read through the Lie algebra
isomorphism `TauCeti.specialOrthogonalLieAlgebraEquiv`. -/
def specialOrthogonalThreeDualEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] Module.Dual ℝ 𝔰𝔬₃ :=
  (soThreeDualEquiv ℝ).trans (specialOrthogonalLieAlgebraEquiv (Fin 3)).toLinearEquiv.dualMap

/-- The Lie algebra of `SO(3)` has dimension `3`. -/
theorem finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three : finrank ℝ 𝔰𝔬₃ = 3 :=
  (specialOrthogonalLieAlgebraEquiv (Fin 3)).toLinearEquiv.finrank_eq.trans finrank_so_three

/-- The functional `ν_m` pairs `ξ` with `m ⬝ᵥ u`, where `ξ` corresponds to `û`. -/
@[simp]
theorem specialOrthogonalThreeDualEquiv_apply (m : Fin 3 → ℝ) (ξ : 𝔰𝔬₃) :
    specialOrthogonalThreeDualEquiv m ξ =
      m ⬝ᵥ (soThreeEquiv ℝ).symm (specialOrthogonalLieAlgebraEquiv (Fin 3) ξ) := by
  rw [specialOrthogonalThreeDualEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    soThreeDualEquiv_apply, LieEquiv.coe_toLinearEquiv]

/-- The functional `ν_m` is the functional `m ⬝ᵥ ·` of `so(3)` (`TauCeti.soThreeDualEquiv`) read on
the Lie algebra of `SO(3)` through `TauCeti.specialOrthogonalLieAlgebraEquiv`. -/
theorem specialOrthogonalThreeDualEquiv_apply_eq_comp (m : Fin 3 → ℝ) :
    specialOrthogonalThreeDualEquiv m =
      soThreeDualEquiv ℝ m ∘ₗ
        (specialOrthogonalLieAlgebraEquiv (Fin 3)).toLinearEquiv.toLinearMap :=
  LinearMap.ext fun ξ ↦ by
    rw [specialOrthogonalThreeDualEquiv, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

/-- **The coadjoint stabilizer of `ν_m` in the Lie algebra of `SO(3)`** is the preimage of the
stabilizer of the functional `m ⬝ᵥ ·` of `so(3)`, the infinitesimal rotations about the axis `m`. -/
theorem lieAnnihilator_specialOrthogonalThreeDualEquiv (m : Fin 3 → ℝ) :
    lieAnnihilator ℝ 𝔰𝔬₃ (specialOrthogonalThreeDualEquiv m) =
      (lieAnnihilator ℝ (LieAlgebra.Orthogonal.so (Fin 3) ℝ) (soThreeDualEquiv ℝ m)).comap
        (specialOrthogonalLieAlgebraEquiv (Fin 3)).toLieHom :=
  Module.Dual.lieAnnihilator_eq_comap (specialOrthogonalLieAlgebraEquiv (Fin 3)).surjective rfl

/-- **The coadjoint stabilizer of `ν_m`, for `m ≠ 0`, is the line of infinitesimal rotations about
the axis `m`**: the preimage under `TauCeti.specialOrthogonalLieAlgebraEquiv` of the span of the
hat matrix `m̂`. -/
theorem lieAnnihilator_specialOrthogonalThreeDualEquiv_toSubmodule_eq {m : Fin 3 → ℝ}
    (hm : m ≠ 0) :
    (lieAnnihilator ℝ 𝔰𝔬₃ (specialOrthogonalThreeDualEquiv m)).toSubmodule =
      (ℝ ∙ soThreeEquiv ℝ m).comap
        ((specialOrthogonalLieAlgebraEquiv (Fin 3)).toLinearEquiv :
          𝔰𝔬₃ →ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ) := by
  ext ξ
  rw [LieSubalgebra.mem_toSubmodule, lieAnnihilator_specialOrthogonalThreeDualEquiv,
    LieSubalgebra.mem_comap, ← LieSubalgebra.mem_toSubmodule,
    lieAnnihilator_soThreeDualEquiv_toSubmodule_eq_span_soThreeEquiv hm, Submodule.mem_comap,
    LieEquiv.coe_toLieHom, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]

/-- **The coadjoint stabilizers of nonzero functionals on the Lie algebra of `SO(3)` are lines**:
for `m ≠ 0` the infinitesimal rotations fixing `ν_m` are those about the axis `m`. -/
theorem finrank_lieAnnihilator_specialOrthogonalThreeDualEquiv {m : Fin 3 → ℝ} (hm : m ≠ 0) :
    finrank ℝ (lieAnnihilator ℝ 𝔰𝔬₃ (specialOrthogonalThreeDualEquiv m)) = 1 := by
  -- A Lie subalgebra and its underlying submodule have the same carrier type.
  change finrank ℝ (lieAnnihilator ℝ 𝔰𝔬₃ (specialOrthogonalThreeDualEquiv m)).toSubmodule = 1
  rw [lieAnnihilator_specialOrthogonalThreeDualEquiv_toSubmodule_eq hm,
    Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    finrank_span_singleton ((soThreeEquiv ℝ).map_ne_zero_iff.mpr hm)]

/-- The only functional on the Lie algebra of `SO(3)` fixed by its whole coadjoint action is
zero. -/
theorem lieAnnihilator_specialOrthogonalThreeDualEquiv_eq_top_iff {m : Fin 3 → ℝ} :
    lieAnnihilator ℝ 𝔰𝔬₃ (specialOrthogonalThreeDualEquiv m) = ⊤ ↔ m = 0 := by
  rw [lieAnnihilator_specialOrthogonalThreeDualEquiv, ← lieAnnihilator_soThreeDualEquiv_eq_top_iff]
  refine ⟨fun h ↦ eq_top_iff.2 fun A _ ↦ ?_, fun h ↦ eq_top_iff.2 fun ξ _ ↦
    (LieSubalgebra.mem_comap _ _).2 (h ▸ LieSubalgebra.mem_top _)⟩
  obtain ⟨ξ, rfl⟩ := (specialOrthogonalLieAlgebraEquiv (Fin 3)).surjective A
  exact (LieSubalgebra.mem_comap _ _).1 (h ▸ LieSubalgebra.mem_top ξ)

/-- **The coadjoint orbits of nonzero functionals on the Lie algebra of `SO(3)` are
two-dimensional**: for `c ≠ 0` the homogeneous space `SO(3) ⧸ SO(3)_c` is modelled on a space of
dimension `dim 𝔰𝔬(3) - dim 𝔰𝔬(3)_c = 3 - 1 = 2`. -/
theorem finrank_quotientModelSpace_stabilizer_specialOrthogonalGroup {c : Module.Dual ℝ 𝔰𝔬₃}
    (hc : c ≠ 0) :
    finrank ℝ (Subgroup.QuotientModelSpace (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
      ((Lie.coadjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).stabilizer c)) = 2 := by
  have h := c.finrank_quotientModelSpace_add_finrank_lieAnnihilator
  -- Mathlib defines `GroupLieAlgebra I G` as an `abbrev` for the tangent space at `1`, so its
  -- dimension is that of the model space.
  have hT : finrank ℝ 𝔰𝔬₃ = _ :=
    finrank_tangentSpace (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
  obtain ⟨m, rfl⟩ := specialOrthogonalThreeDualEquiv.surjective c
  rw [finrank_lieAnnihilator_specialOrthogonalThreeDualEquiv
    (by rintro rfl; exact hc (map_zero _))] at h
  rw [finrank_groupLieAlgebra_specialOrthogonalGroup_fin_three] at hT
  omega

/-- **The coadjoint action of the Lie group `SO(3)` is the rotation of `ℝ³`**:
`Ad*_g ν_m = ν_(g m)`. -/
@[simp]
theorem coadjointRepresentation_specialOrthogonalThreeDualEquiv
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (m : Fin 3 → ℝ) :
    Lie.coadjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ) g (specialOrthogonalThreeDualEquiv m) =
      specialOrthogonalThreeDualEquiv ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m) := by
  rw [specialOrthogonalThreeDualEquiv_apply_eq_comp, specialOrthogonalThreeDualEquiv_apply_eq_comp,
    coadjointRepresentation_comp_specialOrthogonalLieAlgebraEquiv,
    specialOrthogonalCoadjointRepresentation_soThreeDualEquiv]

/-- **The coadjoint stabilizer of `ν_m` in the Lie group `SO(3)` is the group of rotations fixing
`m`.** -/
theorem mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff
    {g : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {m : Fin 3 → ℝ} :
    g ∈ (Lie.coadjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ)).stabilizer (specialOrthogonalThreeDualEquiv m) ↔
      (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = m := by
  rw [Representation.mem_stabilizer, coadjointRepresentation_specialOrthogonalThreeDualEquiv,
    specialOrthogonalThreeDualEquiv.injective.eq_iff]

/-- **The coadjoint orbits of the Lie group `SO(3)` are the spheres about the origin**: `ν_p` lies
in the coadjoint orbit of `ν_m` exactly when `p ⬝ᵥ p = m ⬝ᵥ m`. -/
theorem specialOrthogonalThreeDualEquiv_mem_range_coadjointRepresentation_iff
    {m p : Fin 3 → ℝ} :
    specialOrthogonalThreeDualEquiv p ∈ Set.range (fun g ↦
        Lie.coadjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
          (Matrix.specialOrthogonalGroup (Fin 3) ℝ) g (specialOrthogonalThreeDualEquiv m)) ↔
      p ⬝ᵥ p = m ⬝ᵥ m := by
  rw [← soThreeDualEquiv_mem_range_specialOrthogonalCoadjointRepresentation_iff]
  simp only [Set.mem_range, coadjointRepresentation_specialOrthogonalThreeDualEquiv,
    specialOrthogonalCoadjointRepresentation_soThreeDualEquiv,
    specialOrthogonalThreeDualEquiv.injective.eq_iff, (soThreeDualEquiv ℝ).injective.eq_iff]

/-- **The coadjoint orbit of the Lie group `SO(3)` through `ν_m` is the sphere of radius
`√(m ⬝ᵥ m)`**, read in the dual of the Lie algebra of `SO(3)` through
`TauCeti.specialOrthogonalThreeDualEquiv`. For `m = 0` it is the single point `0`. -/
theorem range_coadjointRepresentation_specialOrthogonalThreeDualEquiv (m : Fin 3 → ℝ) :
    Set.range (fun g ↦
        Lie.coadjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
          (Matrix.specialOrthogonalGroup (Fin 3) ℝ) g (specialOrthogonalThreeDualEquiv m)) =
      specialOrthogonalThreeDualEquiv '' {p | p ⬝ᵥ p = m ⬝ᵥ m} := by
  ext ν
  obtain ⟨p, rfl⟩ := specialOrthogonalThreeDualEquiv.surjective ν
  rw [specialOrthogonalThreeDualEquiv_mem_range_coadjointRepresentation_iff,
    specialOrthogonalThreeDualEquiv.injective.mem_set_image, Set.mem_ofPred_eq]

/-! ### The invariant dot product on the Lie algebra of `SO(3)` -/

/-- **The hat map onto the Lie algebra of `SO(3)`.** The vector `u ∈ ℝ³` gives the element `û` of
the Lie algebra of `SO(3)` whose infinitesimal rotation is `v ↦ u ⨯₃ v`: the hat matrix of `u`
(`TauCeti.soThreeEquiv`) read through `TauCeti.specialOrthogonalLieAlgebraEquiv`. -/
def specialOrthogonalThreeEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] 𝔰𝔬₃ :=
  (soThreeEquiv ℝ).trans (specialOrthogonalLieAlgebraEquiv (Fin 3)).toLinearEquiv.symm

/-- The element `û` of the Lie algebra of `SO(3)` has the hat matrix of `u` as its matrix. -/
@[simp]
theorem specialOrthogonalLieAlgebraEquiv_specialOrthogonalThreeEquiv (u : Fin 3 → ℝ) :
    specialOrthogonalLieAlgebraEquiv (Fin 3) (specialOrthogonalThreeEquiv u) =
      soThreeEquiv ℝ u := by
  rw [specialOrthogonalThreeEquiv, LinearEquiv.trans_apply, ← LieEquiv.coe_toLinearEquiv,
    LinearEquiv.apply_symm_apply]

/-- The vector of an element `ξ` of the Lie algebra of `SO(3)` is the vector of its matrix. -/
theorem specialOrthogonalThreeEquiv_symm_apply (ξ : 𝔰𝔬₃) :
    specialOrthogonalThreeEquiv.symm ξ =
      (soThreeEquiv ℝ).symm (specialOrthogonalLieAlgebraEquiv (Fin 3) ξ) := by
  rw [specialOrthogonalThreeEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LieEquiv.coe_toLinearEquiv]

/-- **The adjoint action of the Lie group `SO(3)` is the rotation of `ℝ³`**: `Ad_g û = (g u)^`. -/
theorem adjointRepresentation_specialOrthogonalThreeEquiv
    (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u : Fin 3 → ℝ) :
    Lie.adjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ) g (specialOrthogonalThreeEquiv u) =
      specialOrthogonalThreeEquiv ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) := by
  refine EquivLike.injective (specialOrthogonalLieAlgebraEquiv (Fin 3)) ?_
  rw [specialOrthogonalLieAlgebraEquiv_adjointRepresentation,
    specialOrthogonalLieAlgebraEquiv_specialOrthogonalThreeEquiv,
    specialOrthogonalLieAlgebraEquiv_specialOrthogonalThreeEquiv,
    specialOrthogonalAdjointRepresentation_soThreeEquiv]

/-- **The invariant dot product on the Lie algebra of `SO(3)`**, `B(û, v̂) = u ⬝ᵥ v`: the dot
product `TauCeti.soThreeForm` of `so(3)` read through `TauCeti.specialOrthogonalLieAlgebraEquiv`.
It identifies the Lie algebra of `SO(3)` with its dual by `B♭ : û ↦ ν_u`
(`TauCeti.specialOrthogonalThreeForm_specialOrthogonalThreeEquiv`). -/
def specialOrthogonalThreeForm : LinearMap.BilinForm ℝ 𝔰𝔬₃ :=
  LinearMap.BilinForm.congr (specialOrthogonalLieAlgebraEquiv (Fin 3)).toLinearEquiv.symm
    (soThreeForm ℝ)

/-- The invariant dot product of `ξ` and `η` is the dot product of their vectors under the hat
map. -/
theorem specialOrthogonalThreeForm_apply (ξ η : 𝔰𝔬₃) :
    specialOrthogonalThreeForm ξ η =
      specialOrthogonalThreeEquiv.symm ξ ⬝ᵥ specialOrthogonalThreeEquiv.symm η := by
  rw [specialOrthogonalThreeForm, LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm,
    LieEquiv.coe_toLinearEquiv, soThreeForm_apply, specialOrthogonalThreeEquiv_symm_apply,
    specialOrthogonalThreeEquiv_symm_apply]

/-- **The functional `ν_m` is the covector `B♭ m̂` of the invariant dot product**: `B(m̂, ·) = ν_m`.
So `TauCeti.specialOrthogonalThreeDualEquiv` is the identification `B♭` of the Lie algebra of
`SO(3)` with its dual, read through the hat map `TauCeti.specialOrthogonalThreeEquiv`. -/
@[simp]
theorem specialOrthogonalThreeForm_specialOrthogonalThreeEquiv (m : Fin 3 → ℝ) :
    specialOrthogonalThreeForm (specialOrthogonalThreeEquiv m) =
      specialOrthogonalThreeDualEquiv m := by
  refine LinearMap.ext fun ξ ↦ ?_
  rw [specialOrthogonalThreeForm_apply, LinearEquiv.symm_apply_apply,
    specialOrthogonalThreeDualEquiv_apply, specialOrthogonalThreeEquiv_symm_apply]

/-- **The dot product on the Lie algebra of `SO(3)` is invariant under the adjoint action**: the
isomorphism `TauCeti.specialOrthogonalLieAlgebraEquiv` with `so(3)` carries the adjoint action to
conjugation (`TauCeti.specialOrthogonalLieAlgebraEquiv_adjointRepresentation`), which preserves the
dot product of `so(3)`
(`TauCeti.isInvariantForm_specialOrthogonalAdjointRepresentation_soThreeForm`). -/
theorem isInvariantForm_specialOrthogonalThreeForm :
    Representation.IsInvariantForm
      (Lie.adjointRepresentation ℝ (Matrix.specialUnitaryGroup.model (Fin 3) ℝ)
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) specialOrthogonalThreeForm :=
  Representation.isInvariantForm_iff.2 fun g ξ η ↦ by
    rw [specialOrthogonalThreeForm, LinearMap.BilinForm.congr_apply,
      LinearMap.BilinForm.congr_apply, LinearEquiv.symm_symm, LieEquiv.coe_toLinearEquiv,
      specialOrthogonalLieAlgebraEquiv_adjointRepresentation,
      specialOrthogonalLieAlgebraEquiv_adjointRepresentation]
    exact isInvariantForm_specialOrthogonalAdjointRepresentation_soThreeForm.apply g _ _

/-- The dot product on the Lie algebra of `SO(3)` is nondegenerate. -/
theorem nondegenerate_specialOrthogonalThreeForm : specialOrthogonalThreeForm.Nondegenerate :=
  nondegenerate_soThreeForm.congr _

end Three

end TauCeti

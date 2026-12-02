/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.DoubleCover
public import TauCeti.Geometry.Symplectic.Coadjoint.Map
public import TauCeti.Geometry.Symplectic.Coadjoint.Sphere.Quotient

import TauCeti.Geometry.Manifold.Degree.Integral

/-!
# The coadjoint orbits of the Lie group `SU(2)` as spheres

The double cover `φ = TauCeti.SU2.toSO3 : SU(2) → SO(3)` is a surjective homomorphism of Lie
groups whose differential `dφ` at the identity is surjective
(`TauCeti.SU2.surjective_groupLieAlgebraMap_toSO3`). So for every functional `ν` on the Lie
algebra of `SO(3)` the map `[g] ↦ [φ g]` is a symplectomorphism from the coadjoint orbit
`SU(2) ⧸ SU(2)_(ν ∘ dφ)` onto `SO(3) ⧸ SO(3)_ν`, for the Kirillov–Kostant–Souriau forms
(`MonoidHom.coadjointOrbitDiffeomorph`). The coadjoint orbits of `SO(3)` are the spheres
(`TauCeti.coadjointOrbitSphereDiffeomorph`): for `r ≠ 0`, a point `x₀` of the unit sphere `S²` and
`ν = ν_(r x₀)` (`TauCeti.specialOrthogonalThreeDualEquiv`), the map `[k] ↦ k x₀` is a
symplectomorphism `(SO(3) ⧸ SO(3)_ν, ω_ν) ≃ (S², r σ)`.

This file composes the two. The map `[g] ↦ φ(g) x₀` is a diffeomorphism
`SU(2) ⧸ SU(2)_(ν ∘ dφ) ≃ S²` (`TauCeti.SU2.coadjointOrbitSphereDiffeomorph`), equivariant along
`φ`, carrying the orbit map `[g] ↦ Ad*_g (ν ∘ dφ)` to `x ↦ ν_(r x) ∘ dφ`, and pulling `r σ` back
to the KKS form of `ν ∘ dφ`. Hence the KKS area of the coadjoint orbit of `SU(2)` through
`ν ∘ dφ` is `4π r`
(`TauCeti.SU2.integralTopForm_coadjointOrbitForm_comp_groupLieAlgebraMap_toSO3`),
the same as for `SO(3)`, as for the matrix model of `𝔰𝔲(2)` in
`TauCeti.Geometry.Symplectic.Coadjoint.Sphere.SpecialUnitary`.

What changes is the isotropy. The coadjoint stabilizer of `ν_m ∘ dφ` in `SU(2)` is the preimage
of the group of rotations fixing `m`
(`TauCeti.SU2.mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff`), so it contains the kernel
`{±1}` of the double cover. For `ν_(c e₃)` with `c ≠ 0` it is the diagonal maximal torus
`{diag(z, z⁻¹)}` of `SU(2)`
(`TauCeti.SU2.stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two`), which double covers the
circle of rotations about `e₃`. Its generator `-iσ₃/2` has period `4π`, while the rotations about
`e₃` have period `2π` (`TauCeti.lieExp_smul_suTwoEquiv_single_two_eq_one_iff`,
`TauCeti.toSO3_eq_one_iff_of_coe_eq_lieExp`): the sphere is `SU(2) ⧸ T` and `SO(3) ⧸ SO(2)` at
once.

As for the special unitary groups, matrices carry the `ℓ²` operator norm: the statements are made
with `open scoped Matrix.Norms.L2Operator` and the local instance `Matrix.l2OpNormedAlgebraReal`.

## Main definitions

* `TauCeti.SU2.coadjointOrbitSphereDiffeomorph`: the diffeomorphism `[g] ↦ φ(g) x₀` from the
  coadjoint orbit of `ν_(r x₀) ∘ dφ` in `SU(2)` onto `S²`.

## Main results

* `TauCeti.SU2.coadjointOrbitSphereDiffeomorph_mk`,
  `TauCeti.SU2.coadjointOrbitSphereDiffeomorph_symm_smul`,
  `TauCeti.SU2.coadjointOrbitSphereDiffeomorph_smul`: its values, its inverse and its
  equivariance along the double cover.
* `TauCeti.SU2.comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph`: it
  carries the orbit map to `x ↦ ν_(r x) ∘ dφ`.
* `TauCeti.SU2.mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm`: it pulls `r σ`
  back to the KKS form.
* `TauCeti.SU2.integralTopForm_coadjointOrbitForm_comp_groupLieAlgebraMap_toSO3`: the KKS area of
  the coadjoint orbit is `4π r`.
* `TauCeti.SU2.mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff`,
  `TauCeti.SU2.stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two`: the coadjoint
  stabilizers, and the maximal torus as the stabilizer of `ν_(c e₃) ∘ dφ`.

## References

* A. A. Kirillov, *Lectures on the Orbit Method*, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, *Introduction to Mechanics and Symmetry*, second edition, Springer,
  1999, Sections 9.2 and 14.2 (`SU(2)`, `SO(3)` and their coadjoint orbits).
-/

public section

noncomputable section

open Function Metric Matrix WithLp TauCeti.Lie
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace TauCeti.SU2

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  Matrix.l2OpNormedAlgebraReal finrank_euclideanSpace_fin_succ_fact

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ³`. -/
local notation "S²" => sphere (0 : ℝ³) 1

/-- The model space of `SU(2)`. -/
local notation "I₂" => Matrix.specialUnitaryGroup.model (Fin 2) ℂ

/-- The model space of `SO(3)`. -/
local notation "I₃" => Matrix.specialUnitaryGroup.model (Fin 3) ℝ

/-- The differential of the double cover at the identity, as a linear map. -/
local notation "dφ" => ContinuousLinearMap.toLinearMap (MonoidHom.groupLieAlgebraMap toSO3 I₂ I₃)

/-- The coadjoint stabilizers in `SU(2)`. -/
local notation "Stab" => Representation.stabilizer (Lie.coadjointRepresentation ℝ I₂ SU2)

/-! ### Coadjoint stabilizers -/

/-- **The coadjoint stabilizer of `ν_m ∘ dφ` in `SU(2)` is the preimage of the rotations fixing
`m`.** -/
theorem mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff {m : Fin 3 → ℝ} {g : SU2} :
    g ∈ Stab ((specialOrthogonalThreeDualEquiv m).comp dφ) ↔
      (toSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ m = m := by
  rw [toSO3.stabilizer_coadjointRepresentation_comp_groupLieAlgebraMap
      surjective_groupLieAlgebraMap_toSO3, Subgroup.mem_comap,
    mem_stabilizer_coadjointRepresentation_specialOrthogonalThreeDualEquiv_iff]

/-- **The coadjoint stabilizer of `ν_(c e₃) ∘ dφ` in `SU(2)` is the diagonal maximal torus**, for
`c ≠ 0`. It contains the kernel `{±1}` of the double cover and double covers the circle of
rotations about `e₃`. -/
theorem stabilizer_comp_groupLieAlgebraMap_toSO3_smul_single_two {c : ℝ} (hc : c ≠ 0) :
    Stab ((specialOrthogonalThreeDualEquiv (c • Pi.single 2 1)).comp dφ) = torus := by
  ext g
  rw [mem_stabilizer_comp_groupLieAlgebraMap_toSO3_iff, mulVec_smul,
    smul_right_injective _ hc |>.eq_iff, toSO3_mulVec_single_two_eq_self_iff]

/-! ### The coadjoint orbit as the sphere -/

variable {r : ℝ} (hr : r ≠ 0) (x₀ : S²)

/-- **The coadjoint orbit of `ν_(r x₀) ∘ dφ` in `SU(2)` as the sphere**: the diffeomorphism
`[g] ↦ φ(g) x₀` from `SU(2) ⧸ SU(2)_(ν ∘ dφ)` onto `S²`, for `ν = ν_(r x₀)` and `r ≠ 0`. It is the
diffeomorphism `[g] ↦ [φ g]` onto the coadjoint orbit `SO(3) ⧸ SO(3)_ν`
(`MonoidHom.coadjointOrbitDiffeomorph`) followed by the diffeomorphism `[k] ↦ k x₀` onto `S²`
(`TauCeti.coadjointOrbitSphereDiffeomorph`). -/
def coadjointOrbitSphereDiffeomorph :
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I₂
        (Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ))) (𝓡 2)
      (SU2 ⧸ Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) S² ∞ :=
  (toSO3.coadjointOrbitDiffeomorph surjective_groupLieAlgebraMap_toSO3
      (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))
      (QuotientGroup.mk_surjective.comp toSO3_surjective)).trans
    (_root_.TauCeti.coadjointOrbitSphereDiffeomorph hr x₀)

/-- The diffeomorphism is the composite of the diffeomorphism onto the coadjoint orbit of `SO(3)`
with the diffeomorphism of that orbit onto `S²`. -/
private theorem coe_coadjointOrbitSphereDiffeomorph :
    ⇑(coadjointOrbitSphereDiffeomorph hr x₀) =
      _root_.TauCeti.coadjointOrbitSphereDiffeomorph hr x₀ ∘
        toSO3.coadjointOrbitDiffeomorph surjective_groupLieAlgebraMap_toSO3
          (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))
          (QuotientGroup.mk_surjective.comp toSO3_surjective) :=
  Diffeomorph.coe_trans _ _

/-- The diffeomorphism sends the coset of `g` to the rotated point `φ(g) • x₀`. -/
@[simp]
theorem coadjointOrbitSphereDiffeomorph_mk (g : SU2) :
    coadjointOrbitSphereDiffeomorph hr x₀ g = toSO3 g • x₀ := by
  rw [coe_coadjointOrbitSphereDiffeomorph, Function.comp_apply,
    MonoidHom.coadjointOrbitDiffeomorph_mk, _root_.TauCeti.coadjointOrbitSphereDiffeomorph_mk]

/-- The inverse of the diffeomorphism sends the rotated point `φ(g) • x₀` to the coset of `g`. -/
@[simp]
theorem coadjointOrbitSphereDiffeomorph_symm_smul (g : SU2) :
    (coadjointOrbitSphereDiffeomorph hr x₀).symm (toSO3 g • x₀) = g := by
  rw [← coadjointOrbitSphereDiffeomorph_mk hr x₀ g, Diffeomorph.symm_apply_apply]

/-- The diffeomorphism is equivariant along the double cover: it sends `g • y` to `φ(g) • Φ y`. -/
@[simp]
theorem coadjointOrbitSphereDiffeomorph_smul (g : SU2)
    (y : SU2 ⧸ Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) :
    coadjointOrbitSphereDiffeomorph hr x₀ (g • y) =
      toSO3 g • coadjointOrbitSphereDiffeomorph hr x₀ y := by
  induction y using QuotientGroup.induction_on with | H h =>
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, coadjointOrbitSphereDiffeomorph_mk,
    coadjointOrbitSphereDiffeomorph_mk, map_mul, mul_smul]

/-- **The diffeomorphism intertwines the orbit maps.** The point `y` of the coadjoint orbit is the
functional `ν_(r x) ∘ dφ` of its image `x` in `S²`: the orbit map `[g] ↦ Ad*_g (ν ∘ dφ)` becomes
the parametrization `x ↦ ν_(r x) ∘ dφ` of the coadjoint sphere of radius `|r|`. -/
theorem comp_specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph
    (y : SU2 ⧸ Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)) :
    (specialOrthogonalThreeDualEquiv
        (r • ofLp (coadjointOrbitSphereDiffeomorph hr x₀ y : ℝ³))).comp dφ =
      (Lie.coadjointRepresentation ℝ I₂ SU2).orbitMap
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ) y := by
  rw [← MonoidHom.orbitMap_coadjointOrbitDiffeomorph_comp_groupLieAlgebraMap _
      surjective_groupLieAlgebraMap_toSO3 _ (QuotientGroup.mk_surjective.comp toSO3_surjective),
    ← specialOrthogonalThreeDualEquiv_smul_coadjointOrbitSphereDiffeomorph hr x₀]
  rfl

/-- **The coadjoint orbit of `SU(2)` through `ν_(r x₀) ∘ dφ` is the sphere with `r σ`.** The
diffeomorphism `[g] ↦ φ(g) x₀` pulls the multiple `r σ` of the area form of `S²` back to the
Kirillov–Kostant–Souriau form of `ν_(r x₀) ∘ dφ`: it is a symplectomorphism
`(SU(2) ⧸ SU(2)_(ν ∘ dφ), ω_(ν ∘ dφ)) ≃ (S², r σ)`. -/
theorem mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm :
    SmoothForm.mpullback (coadjointOrbitSphereDiffeomorph hr x₀)
        (coadjointOrbitSphereDiffeomorph hr x₀).contMDiff (r • sphereAreaForm) =
      Module.Dual.coadjointOrbitForm
        ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ) := by
  let Ψ := toSO3.coadjointOrbitDiffeomorph surjective_groupLieAlgebraMap_toSO3
    (specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³)))
    (QuotientGroup.mk_surjective.comp toSO3_surjective)
  let Φ := _root_.TauCeti.coadjointOrbitSphereDiffeomorph hr x₀
  rw [SmoothForm.mpullback_congr _ (Φ.contMDiff.comp Ψ.contMDiff)
      (coe_coadjointOrbitSphereDiffeomorph hr x₀),
    ← SmoothForm.mpullback_mpullback _ _ Ψ.contMDiff Φ.contMDiff,
    _root_.TauCeti.mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm,
    MonoidHom.mpullback_coadjointOrbitDiffeomorph_coadjointOrbitForm]

/-- **The Kirillov–Kostant–Souriau area of a coadjoint orbit of `SU(2)` is `4π r`.** Orient the
coadjoint orbit `SU(2) ⧸ SU(2)_(ν ∘ dφ)` of `ν = ν_(r x₀)` by an orientation `o` for which the
diffeomorphism `[g] ↦ φ(g) x₀` onto `S²`, with its outward-normal orientation, preserves
orientation. Then the KKS form of `ν ∘ dφ` integrates to `4π r` over the orbit, the area of the
corresponding coadjoint orbit of `SO(3)`
(`TauCeti.integralTopForm_coadjointOrbitForm_specialOrthogonalThreeDualEquiv_smul`). -/
theorem integralTopForm_coadjointOrbitForm_comp_groupLieAlgebraMap_toSO3
    (o : Manifold.Orientation 𝓘(ℝ, Subgroup.QuotientModelSpace I₂
      (Stab ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ))) _ (Fin 2))
    (ho : ∀ y, Manifold.Orientation.IsOrientationPreservingAt o
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
      (coadjointOrbitSphereDiffeomorph hr x₀) y) :
    integralTopForm o
        (Module.Dual.coadjointOrbitForm
          ((specialOrthogonalThreeDualEquiv (r • ofLp (x₀ : ℝ³))).comp dφ)).val =
      4 * Real.pi * r := by
  have hc : IsCompact (_root_.tsupport (α := EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→L[ℝ] ℝ)
      (r • sphereAreaForm).val) :=
    isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)
  -- Change variables along the orientation-preserving diffeomorphism onto `S²`.
  rw [← mpullback_coadjointOrbitSphereDiffeomorph_smul_sphereAreaForm hr x₀,
    SmoothForm.coe_mpullback, (coadjointOrbitSphereDiffeomorph hr x₀).integralTopForm_mpullback
      o _ (by simp) ho ((r • sphereAreaForm).isSmoothForm.integrableTopForm hc
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis),
    integralTopForm_smul_sphereAreaForm]

end TauCeti.SU2
